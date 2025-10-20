import ccxt
import numpy as np
from datetime import datetime
import streamlit as st
import pytz
import time
import base64
import hashlib
from concurrent.futures import ThreadPoolExecutor, as_completed
from collections import defaultdict, deque
import logging
import queue
import html
import threading
import websocket
import json
import hmac

# ========== 基础配置 ==========
logging.basicConfig(level=logging.INFO, format='%(asctime)s - %(levelname)s - %(message)s')

API_KEY = "62c645c73ecfe30d2b89225130945a2d"
API_SECRET = "75a413b06b76dd67cf66a362ccc412fc247cf95fb15d6003dc6ac726ee842308"
beijing_tz = pytz.timezone('Asia/Shanghai')

TIMEFRAMES = {
    '5m': {'interval': 300, 'max_bars': 1000, 'cache_ttl': 60},
    '30m': {'interval': 1800, 'max_bars': 1000, 'cache_ttl': 300},
    '4h': {'interval': 14400, 'max_bars': 1000, 'cache_ttl': 1800},
}

# 默认阈值配置 - 多头和空头
THRESHOLD_DEFAULTS_LONG = {
    '5m': 6.86,
    '30m': 13.14,
    '4h': 21.35
}

THRESHOLD_DEFAULTS_SHORT = {
    '5m': 6.86,
    '30m': 13.14,
    '4h': 21.35
}

# 价格偏离阈值默认配置
PRICE_DEVIATION_DEFAULTS = {
    '5m': 6.86,
    '30m': 13.14,
    '4h': 21.35
}

# 突破K线配置默认值
BREAKOUT_DEFAULTS = {
    'lookback_window': 31,  # 统计窗口
    'price_multiple': 3.0,  # 价格倍数
    'volume_multiple': 3.0,  # 成交量倍数
    'recent_bars': 3  # 最新K线窗口
}

STRATEGIES = {
    'ma34_peak_long': 'MA34有效波峰 ≤ MA170最低值 (多头)',
    'ma34_peak_short': 'MA34有效波谷 ≥ MA170最高值 (空头)'
}

CONFIG = {
    'fetch_limit': 1000,
    'max_workers': 8,
    'play_sound': True,
    'top_n_symbols': 300,
    'peak_window': 315,  # 最新K线窗口数
    'peak_lr': 9,  # 波峰前后K线数量
    'thresholds_long': THRESHOLD_DEFAULTS_LONG.copy(),  # 多头阈值配置
    'thresholds_short': THRESHOLD_DEFAULTS_SHORT.copy(),  # 空头阈值配置
    'price_deviation_thresholds': PRICE_DEVIATION_DEFAULTS.copy(),  # 价格偏离阈值配置
    'symbols_refresh_interval': 300,  # 监控标的刷新间隔改为15分钟（900秒）
    'breakout_config': BREAKOUT_DEFAULTS.copy(),  # 突破K线配置
    'ws_enabled': True,
    'polling_intervals': {
        '5m': 30,
        '30m': 120,
        '4h': 300
    }
}


# Session 初始化（优化：使用单次初始化）
def init_session_state():
    defaults = {
        'valid_signals': defaultdict(list),
        'shown_signals': defaultdict(set),
        'detection_round': 0,
        'failed_symbols': set(),
        'symbols_to_monitor': [],
        'latest_signals_ticker': deque(maxlen=68),
        'ticker_seen': set(),
        'right_panel_placeholder': None,
        'right_panel_css_injected': False,
        'result_containers': {},
        'api_fail_logs': deque(maxlen=50),
        'last_symbols_refresh': 0,
        'api_log_initialized': False,
        'ws_connected': False,
        'ws_client': None,
        'last_processed': defaultdict(lambda: defaultdict(float)),
        'ws_reconnect_count': 0,
        'ws_max_reconnect': 10,
        'ws_last_ping_time': 0,
        'ws_last_pong_time': 0,
        'ws_ping_count': 0,
        'ws_pong_count': 0,
        'ws_connection_status': "未连接"
    }
    for key, value in defaults.items():
        if key not in st.session_state:
            st.session_state[key] = value


# 使用队列进行增量计算（无变化）
class IncrementalMA:
    def __init__(self, period):
        self.period = period
        self.values = deque(maxlen=period)
        self.current_sum = 0.0
        self.current_ma = 0.0

    def update(self, new_value):
        if len(self.values) == self.period:
            old_value = self.values[0]
            self.current_sum -= old_value
        self.values.append(new_value)
        self.current_sum += new_value
        self.current_ma = self.current_sum / len(self.values)
        return self.current_ma

    def get(self):
        return self.current_ma


# 全局缓存（优化：使用session_state管理部分缓存以持久化）
ohlcv_cache = {}
incremental_ma_cache = {}


# ========== 工具函数 ==========
def escape_html(text):
    if text is None:
        return ""
    return html.escape(str(text))


def generate_signal_id(symbol, timeframe, sig_type, sig_time):
    ts = int(sig_time.timestamp())
    unique_str = f"{symbol}|{timeframe}|{ts}|{sig_type}"
    return hashlib.md5(unique_str.encode()).hexdigest()


def simplify_symbol(symbol):
    return symbol.split('/')[0].lower()


def generate_symbol_link(symbol):
    base_symbol = simplify_symbol(symbol)
    return f"https://www.aicoin.com/chart/gate_{base_symbol}swapusdt"


def add_api_fail_log(api_type, symbol, error_msg):
    """添加API调用失败日志"""
    log_entry = {
        'timestamp': datetime.now(beijing_tz),
        'api_type': api_type,
        'symbol': symbol,
        'error': error_msg
    }
    st.session_state.api_fail_logs.append(log_entry)


# ========== 音频处理（无变化） ==========
def get_audio_base64(file_path="D:\\pycharm_study\\y1314.wav"):
    try:
        with open(file_path, "rb") as audio_file:
            return base64.b64encode(audio_file.read()).decode('utf-8')
    except Exception:
        return None


def play_alert_sound():
    audio_base64 = get_audio_base64()
    if audio_base64:
        autoplay_script = f'''
        <audio autoplay>
        <source src="data:audio/wav;base64,{audio_base64}" type="audio/wav">
        </audio>
        <script>
        document.querySelector('audio') && document.querySelector('audio').play().catch(error => {{
            console.log('自动播放受阻: ', error);
        }});
        </script>
        '''
        st.components.v1.html(autoplay_script, height=0)


# ========== 交易对 & OHLCV（优化：使用st.cache_resource for exchange） ==========
@st.cache_resource
def create_exchange(api_key, api_secret):
    return ccxt.gateio({'apiKey': api_key, 'secret': api_secret, 'enableRateLimit': True, 'timeout': 30000})


@st.cache_data(ttl=900)  # 15分钟刷新
def get_valid_symbols(api_key, api_secret, top_n=300):
    exchange = create_exchange(api_key, api_secret)
    try:
        markets = exchange.load_markets(True)
        tickers = exchange.fetch_tickers(params={'type': 'swap'})
        volume_data = []
        for symbol, ticker in tickers.items():
            market = markets.get(symbol)
            if not market:
                continue
            if market.get('type') == 'swap' and market.get('active') and ticker.get(
                    'quoteVolume') is not None and market.get('quote') == 'USDT':
                volume_data.append({'symbol': symbol, 'volume': ticker['quoteVolume']})
        volume_data.sort(key=lambda x: x['volume'], reverse=True)
        top = [x['symbol'] for x in volume_data[:top_n]]
        final = []
        for s in top:
            try:
                exchange.fetch_ohlcv(s, '5m', limit=2)
                final.append(s)
            except Exception as e:
                add_api_fail_log('symbol_validation', s, str(e))
                continue
        return final
    except Exception as e:
        add_api_fail_log('get_valid_symbols', 'ALL', str(e))
        return []


def get_cached_ohlcv(exchange, symbol, timeframe, failed_symbols):
    if symbol in failed_symbols:
        return None
    now = time.time()
    cache_key = (symbol, timeframe)
    cfg = TIMEFRAMES[timeframe]
    if cache_key in ohlcv_cache:
        data, ts = ohlcv_cache[cache_key]
        if now - ts < cfg['cache_ttl']:
            return data
        else:
            del ohlcv_cache[cache_key]
    for attempt in range(3):
        try:
            data = exchange.fetch_ohlcv(symbol, timeframe, limit=600)
            if data and len(data) >= CONFIG['peak_window']:
                ohlcv_cache[cache_key] = (data, now)
                return data
            else:
                return None
        except Exception as e:
            time.sleep(1 + attempt)
            if attempt == 2:
                add_api_fail_log('fetch_ohlcv', f"{symbol}_{timeframe}", str(e))
    failed_symbols.add(symbol)
    return None


# ========== MA计算（优化：统一处理增量和全量） ==========
def process_data_all(ohlcvs, symbol=None, timeframe=None):
    if not ohlcvs or len(ohlcvs) < CONFIG['peak_window']:
        return None
    try:
        timestamps = np.array([x[0] for x in ohlcvs], dtype=np.int64)
        closes = np.array([float(x[4]) for x in ohlcvs], dtype=np.float64)
        opens = np.array([float(x[1]) for x in ohlcvs], dtype=np.float64)
        volumes = np.array([float(x[5]) for x in ohlcvs], dtype=np.float64)

        # 初始化或更新增量MA
        if symbol and timeframe:
            cache_key = (symbol, timeframe)
            if cache_key not in incremental_ma_cache:
                incremental_ma_cache[cache_key] = {
                    'ma34': IncrementalMA(34),
                    'ma170': IncrementalMA(170)
                }
            ma_data = incremental_ma_cache[cache_key]

            # 如果增量MA没有足够历史数据，使用全量计算填充（优化：只填充一次）
            if len(ma_data['ma34'].values) < 34:
                ma34_full = np.convolve(closes, np.ones(34) / 34, mode='valid')
                ma170_full = np.convolve(closes, np.ones(170) / 170, mode='valid')
                min_len = min(len(ma34_full), len(ma170_full), len(closes))
                for i in range(min_len):
                    ma_data['ma34'].update(closes[i])
                    if i >= 169:
                        ma_data['ma170'].update(closes[i])

            # 更新最新值
            ma_data['ma34'].update(closes[-1])
            ma_data['ma170'].update(closes[-1])

            # 为信号检测创建完整数组（使用全量计算作为后备）
            ma34_full = np.convolve(closes, np.ones(34) / 34, mode='valid')
            ma170_full = np.convolve(closes, np.ones(170) / 170, mode='valid')
            min_len = min(len(ma34_full), len(ma170_full), len(closes))
            ma34 = ma34_full[-min_len:]
            ma170 = ma170_full[-min_len:]
            closes_trim = closes[-min_len:]
            timestamps_trim = timestamps[-min_len:]
            opens_trim = opens[-min_len:]
            volumes_trim = volumes[-min_len:]

            return {
                'timestamps': timestamps_trim,
                'closes': closes_trim,
                'opens': opens_trim,
                'volumes': volumes_trim,
                'ma34': ma34,
                'ma170': ma170
            }

        # 后备：全量计算
        ma34 = np.convolve(closes, np.ones(34) / 34, mode='valid')
        ma170 = np.convolve(closes, np.ones(170) / 170, mode='valid')

        min_len = min(len(ma34), len(ma170), len(closes))
        ma34 = ma34[-min_len:]
        ma170 = ma170[-min_len:]
        closes_trim = closes[-min_len:]
        timestamps_trim = timestamps[-min_len:]
        opens_trim = opens[-min_len:]
        volumes_trim = volumes[-min_len:]

        return {
            'timestamps': timestamps_trim,
            'closes': closes_trim,
            'opens': opens_trim,
            'volumes': volumes_trim,
            'ma34': ma34,
            'ma170': ma170
        }
    except ValueError:
        return None


# ========== 波峰波谷检测（使用循环以确保正确性） ==========
def find_ma34_valid_peaks(ma34, left_right=9):
    peaks = []
    for i in range(left_right, len(ma34) - left_right):
        if ma34[i] == max(ma34[i - left_right:i + left_right + 1]):
            peaks.append((i, ma34[i]))
    return peaks


def find_ma34_valid_troughs(ma34, left_right=9):
    troughs = []
    for i in range(left_right, len(ma34) - left_right):
        if ma34[i] == min(ma34[i - left_right:i + left_right + 1]):
            troughs.append((i, ma34[i]))
    return troughs


# ========== 突破K线检测 ==========
def detect_breakout_kline(data, direction):
    """
    检测突破K线
    条件：
    1. 涨跌幅是最近N根K线平均涨跌幅的X倍以上
    2. 成交量是最近N根K线平均成交量的Y倍以上
    3. 发生在最新的Z根K线以内
    """
    if data is None or len(data['closes']) < CONFIG['breakout_config']['lookback_window'] + CONFIG['breakout_config'][
        'recent_bars']:
        return False

    lookback = CONFIG['breakout_config']['lookback_window']
    price_multiple = CONFIG['breakout_config']['price_multiple']
    volume_multiple = CONFIG['breakout_config']['volume_multiple']
    recent_bars = CONFIG['breakout_config']['recent_bars']

    closes = data['closes']
    opens = data['opens']
    volumes = data['volumes']

    # 计算每根K线的涨跌幅（绝对值）
    price_changes = []
    for i in range(len(closes)):
        if opens[i] > 0:
            change_pct = abs((closes[i] - opens[i]) / opens[i]) * 100
            price_changes.append(change_pct)
        else:
            price_changes.append(0)

    # 检查最新的recent_bars根K线
    for i in range(-recent_bars, 0):
        current_idx = len(closes) + i  # 转换为正索引

        if current_idx < lookback:
            continue

        # 计算前lookback根K线的平均涨跌幅和平均成交量
        lookback_start = current_idx - lookback
        avg_price_change = np.mean(price_changes[lookback_start:current_idx])
        avg_volume = np.mean(volumes[lookback_start:current_idx])

        current_price_change = price_changes[current_idx]
        current_volume = volumes[current_idx]

        # 检查突破条件
        price_breakout = current_price_change >= avg_price_change * price_multiple
        volume_breakout = current_volume >= avg_volume * volume_multiple

        # 方向确认
        if direction == 'long':
            direction_confirm = closes[current_idx] > opens[current_idx]  # 阳线
        else:  # short
            direction_confirm = closes[current_idx] < opens[current_idx]  # 阴线

        if price_breakout and volume_breakout and direction_confirm:
            return True

    return False


# ========== 信号检测（优化：提取公共逻辑） ==========
def detect_ma34_signals(data, symbol, timeframe, direction):
    if data is None or len(data['closes']) < CONFIG['peak_window']:
        return []

    ma34 = data['ma34']
    ma170 = data['ma170']
    timestamps = data['timestamps']
    closes = data['closes']

    # 最新窗口
    window_start = len(ma34) - CONFIG['peak_window']
    ma34_win = ma34[window_start:]
    ma170_win = ma170[window_start:]
    ts_win = timestamps[window_start:]

    if direction == 'long':
        extremes = find_ma34_valid_peaks(ma34_win, left_right=CONFIG['peak_lr'])
        if not extremes:
            return []
        min_extreme_val = min([p[1] for p in extremes])
        min_extreme_idx = [p[0] for p in extremes if p[1] == min_extreme_val][0]
        min_extreme_time = datetime.fromtimestamp(int(ts_win[min_extreme_idx]) / 1000, tz=beijing_tz)
        min_ma170 = min(ma170_win)
        percent_change = ((min_ma170 - min_extreme_val) / min_extreme_val) * 100 if min_extreme_val > 0 else 0
        threshold = CONFIG['thresholds_long'].get(timeframe, THRESHOLD_DEFAULTS_LONG[timeframe])
        signal_type = 'MA34有效波峰 ≤ MA170最低值 (多头)'
        ma34_extreme_key = 'ma34_min_peak'
        ma170_key = 'ma170_min'
        price_condition = closes[-1] >= min_extreme_val
        percent_key = 'increase_percent'
    else:  # short
        extremes = find_ma34_valid_troughs(ma34_win, left_right=CONFIG['peak_lr'])
        if not extremes:
            return []
        max_extreme_val = max([p[1] for p in extremes])
        max_extreme_idx = [p[0] for p in extremes if p[1] == max_extreme_val][0]
        max_extreme_time = datetime.fromtimestamp(int(ts_win[max_extreme_idx]) / 1000, tz=beijing_tz)
        max_ma170 = max(ma170_win)
        percent_change = ((max_extreme_val - max_ma170) / max_ma170) * 100 if max_ma170 > 0 else 0
        threshold = CONFIG['thresholds_short'].get(timeframe, THRESHOLD_DEFAULTS_SHORT[timeframe])
        signal_type = 'MA34有效波谷 ≥ MA170最高值 (空头)'
        ma34_extreme_key = 'ma34_max_trough'
        ma170_key = 'ma170_max'
        price_condition = closes[-1] <= max_extreme_val
        percent_key = 'decrease_percent'

    # 价格偏离
    price_deviation_threshold = CONFIG['price_deviation_thresholds'].get(timeframe, PRICE_DEVIATION_DEFAULTS[timeframe])
    current_price = closes[-1]
    if direction == 'long':
        price_deviation_percent = ((
                                               current_price - min_extreme_val) / min_extreme_val) * 100 if min_extreme_val > 0 else 0
    else:
        price_deviation_percent = ((
                                               max_extreme_val - current_price) / max_extreme_val) * 100 if max_extreme_val > 0 else 0
    price_deviation_ok = price_deviation_percent <= price_deviation_threshold

    # 突破K线条件
    breakout_condition = detect_breakout_kline(data, direction)

    # 核心条件
    core_condition = (
                         min_extreme_val <= min_ma170 if direction == 'long' else max_extreme_val >= max_ma170) and percent_change <= threshold

    if core_condition and price_condition and price_deviation_ok and breakout_condition:
        signal = {
            'symbol': symbol,
            'timeframe': timeframe,
            'signal_type': signal_type,
            'cross_time': min_extreme_time if direction == 'long' else max_extreme_time,
            'cross_index': min_extreme_idx if direction == 'long' else max_extreme_idx,
            'current_price': float(current_price),
            ma34_extreme_key: float(min_extreme_val if direction == 'long' else max_extreme_val),
            ma170_key: float(min_ma170 if direction == 'long' else max_ma170),
            percent_key: float(percent_change),
            'price_deviation_percent': float(price_deviation_percent),
            'detect_time': datetime.now(beijing_tz),
            'direction': direction,
            'breakout_condition': True
        }
        return [signal]
    return []


def detect_ma34_peak_long_signals(data, symbol, timeframe):
    return detect_ma34_signals(data, symbol, timeframe, 'long')


def detect_ma34_peak_short_signals(data, symbol, timeframe):
    return detect_ma34_signals(data, symbol, timeframe, 'short')


# ========== 渲染（优化：提取公共渲染逻辑） ==========
def render_ma34_signal(tf, signal):
    direction = signal['direction']
    is_long = direction == 'long'
    direction_color = "#D4AF37" if is_long else "#8B0000"
    background_gradient = "linear-gradient(145deg, #f8f0e0, #f5e7c8)" if is_long else "linear-gradient(145deg, #f8e0e0, #f5c8c8)"
    border_color = direction_color
    text_color = "#8B4513" if is_long else "#8B0000"
    emoji = "📈📈📈📈" if is_long else "📉📉📉📉"
    dir_text = "多头" if is_long else "空头"

    cross_time = signal['cross_time']
    current_price = signal['current_price']
    ma34_extreme = signal['ma34_min_peak' if is_long else 'ma34_max_trough']
    ma170_extreme = signal['ma170_min' if is_long else 'ma170_max']
    percent_change = signal['increase_percent' if is_long else 'decrease_percent']
    price_deviation_percent = signal['price_deviation_percent']
    percent_label = "涨幅" if is_long else "跌幅"

    symbol_simple = simplify_symbol(signal['symbol'])
    symbol_link = generate_symbol_link(signal['symbol'])

    content = (
        f"<div style='margin-bottom: 8px; padding: 8px; border-radius: 6px; "
        f"background: {background_gradient}; box-shadow: 0 1px 4px rgba(0,0,0,0.1); "
        f"border: 1px solid {border_color};'>"
        f"<div style='display: flex; justify-content: space-between; align-items: center; margin-bottom: 4px;'>"
        f"<a href='{symbol_link}' target='_blank' style='text-decoration: none; color: {text_color}; font-weight: bold; font-size: 13px;'>"
        f"{emoji}{symbol_simple} [{tf.upper()}]</a>"
        f"<span style='background-color: {direction_color}; color: white; padding: 2px 6px; border-radius: 3px; font-size: 10px;'>"
        f"{dir_text}</span>"
        f"</div>"
        f"<div style='display: grid; grid-template-columns: repeat(2, 1fr); gap: 4px; font-size: 12px;'>"
        f"<div><span style='color: {text_color};'>MA34{'峰' if is_long else '谷'}:</span> <span style='font-weight: bold;'>{ma34_extreme:.9f}</span></div>"
        f"<div><span style='color: {text_color};'>MA170{'低' if is_long else '高'}:</span> <span style='font-weight: bold;'>{ma170_extreme:.9f}</span></div>"
        f"<div><span style='color: {text_color};'>现价:</span> <span style='font-weight: bold;'>{current_price:.9f}</span></div>"
        f"<div><span style='color: {text_color};'>{percent_label}:</span> <span style='font-weight: bold; color: {direction_color};'>{percent_change:.2f}%</span></div>"
        f"<div><span style='color: {text_color};'>偏离:</span> <span style='font-weight: bold; color: {direction_color};'>{price_deviation_percent:.2f}%</span></div>"
        f"<div><span style='color: {text_color};'>时间:</span> <span style='font-weight: bold;'>{cross_time.strftime('%m-%d %H:%M')}</span></div>"
        f"<div><span style='color: {text_color};'>检测:</span> <span style='font-weight: bold;'>{signal['detect_time'].strftime('%m-%d %H:%M')}</span></div>"
        f"<div style='grid-column: span 2; text-align: center; margin-top: 4px;'>"
        f"<span style='background-color: #4CAF50; color: white; padding: 2px 6px; border-radius: 3px; font-size: 10px;'>突破K线确认</span>"
        f"</div>"
        f"</div>"
        f"</div>"
    )
    st.markdown(content, unsafe_allow_html=True)


def update_tab_content(tf, strategy):
    if (tf, strategy) not in st.session_state.result_containers:
        return

    container = st.session_state.result_containers[(tf, strategy)]['container']
    placeholder = st.session_state.result_containers[(tf, strategy)]['placeholder']
    with container:
        with placeholder.container():
            signals = st.session_state.valid_signals[(tf, strategy)][-868:][::-1]
            if not signals:
                st.markdown("<div style='text-align: center; padding: 20px; color: #8B4513;'>暂无信号</div>",
                            unsafe_allow_html=True)
                return
            for s in signals:
                render_ma34_signal(tf, s)


# ========== 右侧固定展示栏（优化：减少重复HTML生成） ==========
def _enqueue_latest(signal, tf, strategy, symbol, signal_id):
    if signal_id in st.session_state.ticker_seen:
        return
    st.session_state.ticker_seen.add(signal_id)

    entry = {
        'id': signal_id,
        'symbol': symbol,
        'timeframe': tf,
        'strategy': strategy,
        'detect_dt': signal.get('detect_time'),
        'current_price': signal.get('current_price'),
        'signal_type': signal.get('signal_type'),
        'cross_time': signal.get('cross_time'),
        'direction': signal.get('direction')
    }

    if signal['direction'] == 'long':
        entry['ma34_min_peak'] = signal.get('ma34_min_peak')
        entry['ma170_min'] = signal.get('ma170_min')
        entry['increase_percent'] = signal.get('increase_percent')
        entry['price_deviation_percent'] = signal.get('price_deviation_percent')
    else:
        entry['ma34_max_trough'] = signal.get('ma34_max_trough')
        entry['ma170_max'] = signal.get('ma170_max')
        entry['decrease_percent'] = signal.get('decrease_percent')
        entry['price_deviation_percent'] = signal.get('price_deviation_percent')

    st.session_state.latest_signals_ticker.appendleft(entry)


def render_right_sidebar():
    if not st.session_state.right_panel_css_injected:
        st.markdown("""
            <style>
            #latest-fixed-panel {
                position: fixed;
                top: 80px;
                right: 12px;
                width: 386px;
                max-height: calc(100vh - 100px);
                overflow-y: auto;
                z-index: 1001;
                background: rgba(248, 240, 224, 0.95);
                border-radius: 8px;
                padding: 12px;
                box-shadow: 0 4px 12px rgba(0,0,0,0.15);
                border: 1px solid #D4AF37;
                font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
            }
            #latest-fixed-panel h3 {
                color: #8B4513;
                margin-top: 0;
                padding-bottom: 8px;
                border-bottom: 1px solid #D4AF37;
                font-weight: 600;
                text-align: center;
                font-size: 16px;
            }
            #latest-fixed-panel .item {
                font-size: 12px;
                padding: 8px;
                margin: 6px 0;
                background: white;
                border-radius: 6px;
                box-shadow: 0 1px 3px rgba(0,0,0,0.05);
                transition: all 0.2s;
            }
            #latest-fixed-panel .item.long {
                border-left: 3px solid #D4AF37;
                background: linear-gradient(to right, rgba(212, 175, 55, 0.1), rgba(212, 175, 55, 0.05));
            }
            #latest-fixed-panel .item.short {
                border-left: 3px solid #8B0000;
                background: linear-gradient(to right, rgba(139, 0, 0, 0.1), rgba(139, 0, 0, 0.05));
            }
            #latest-fixed-panel .item:hover {
                transform: translateY(-1px);
                box-shadow: 0 2px 6px rgba(0,0,0,0.1);
            }
            #latest-fixed-panel .symbol {
                font-weight: bold;
                margin-bottom: 3px;
                font-size: 13px;
            }
            #latest-fixed-panel .symbol.long {
                color: #8B4513;
            }
            #latest-fixed-panel .symbol.short {
                color: #8B0000;
            }
            #latest-fixed-panel .timeframe {
                background: #f5e7c8;
                color: #8B4513;
                padding: 1px 4px;
                border-radius: 3px;
                font-size: 10px;
                display: inline-block;
                margin-right: 4px;
            }
            #latest-fixed-panel .increase {
                color: #D4AF37;
                font-weight: bold;
            }
            #latest-fixed-panel .decrease {
                color: #8B0000;
                font-weight: bold;
            }
            #latest-fixed-panel .deviation {
                color: #6A0DAD;
                font-weight: bold;
            }
            #latest-fixed-panel .time {
                color: #8B4513;
                font-size: 10px;
                margin-top: 3px;
            }
            #latest-fixed-panel a {
                text-decoration: none;
            }
            #latest-fixed-panel a:hover {
                text-decoration: underline;
            }
            #latest-fixed-panel .direction-tag {
                padding: 1px 6px;
                border-radius: 3px;
                font-size: 10px;
                font-weight: bold;
                margin-left: 4px;
            }
            #latest-fixed-panel .direction-tag.long {
                background-color: #D4AF37;
                color: white;
            }
            #latest-fixed-panel .direction-tag.short {
                background-color: #8B0000;
                color: white;
            }
            /* Custom scrollbar style */
            #latest-fixed-panel::-webkit-scrollbar {
                width: 8px;
            }
            #latest-fixed-panel::-webkit-scrollbar-track {
                background: #f5e7c8;
                border-radius: 4px;
            }
            #latest-fixed-panel::-webkit-scrollbar-thumb {
                background: #D4AF37;
                border-radius: 4px;
            }
            #latest-fixed-panel::-webkit-scrollbar-thumb:hover {
                background: #C5A028;
            }
            </style>
            """, unsafe_allow_html=True)
        st.session_state.right_panel_css_injected = True

    items = list(st.session_state.latest_signals_ticker)
    if not items:
        html_panel = "<div id='latest-fixed-panel'><h3>最新信号</h3><div style='color:#8B4513; text-align:center; padding:20px;'>暂无信号</div></div>"
    else:
        lines = []
        for s in items:
            dt_str = escape_html(s['detect_dt'].strftime('%m-%d %H:%M'))
            symbol_link = escape_html(generate_symbol_link(s['symbol']))
            symbol_simple = escape_html(simplify_symbol(s['symbol']))
            direction_class = s['direction']
            direction_text = escape_html("多头" if s['direction'] == 'long' else "空头")
            emoji = escape_html("↗↗↗" if s['direction'] == 'long' else "↘↘↘")

            if s['direction'] == 'long':
                line = (
                    f"<div class='item long'>"
                    f"<div class='symbol long'>"
                    f"<a href='{symbol_link}' target='_blank' style='color: #8B4513;'>{emoji} {symbol_simple}</a> "
                    f"<span class='timeframe'>{escape_html(s['timeframe'].upper())}</span>"
                    f"<span class='direction-tag long'>{direction_text}</span></div>"
                    f"<div>MA34峰: <span style='color:#D4AF37;'>{s['ma34_min_peak']:.9f}</span> | MA170低: <span style='color:#D4AF37;'>{s['ma170_min']:.9f}</span></div>"
                    f"<div>涨幅: <span class='increase'>{s['increase_percent']:.2f}%</span> | 偏离: <span class='deviation'>{s['price_deviation_percent']:.2f}%</span></div>"
                    f"<div>现价: <span style='color:#D4AF37;'>{s['current_price']:.9f}</span></div>"
                    f"<div class='time'>检测时间: {dt_str}</div>"
                    f"</div>"
                )
            else:
                line = (
                    f"<div class='item short'>"
                    f"<div class='symbol short'>"
                    f"<a href='{symbol_link}' target='_blank' style='color: #8B0000;'>{emoji} {symbol_simple}</a> "
                    f"<span class='timeframe'>{escape_html(s['timeframe'].upper())}</span>"
                    f"<span class='direction-tag short'>{direction_text}</span></div>"
                    f"<div>MA34谷: <span style='color:#8B0000;'>{s['ma34_max_trough']:.9f}</span> | MA170高: <span style='color:#8B0000;'>{s['ma170_max']:.9f}</span></div>"
                    f"<div>跌幅: <span class='decrease'>{s['decrease_percent']:.2f}%</span> | 偏离: <span class='deviation'>{s['price_deviation_percent']:.2f}%</span></div>"
                    f"<div>现价: <span style='color:#8B0000;'>{s['current_price']:.9f}</span></div>"
                    f"<div class='time'>检测时间: {dt_str}</div>"
                    f"</div>"
                )
            lines.append(line)

        html_panel = "<div id='latest-fixed-panel'><h3>最新信号</h3>" + "".join(lines) + "</div>"

    if st.session_state.right_panel_placeholder is None:
        st.session_state.right_panel_placeholder = st.empty()

    # 修复：先清空 placeholder，再渲染新内容，避免追加导致 DOM 无效
    st.session_state.right_panel_placeholder.empty()
    st.session_state.right_panel_placeholder.markdown(html_panel, unsafe_allow_html=True)


# ========== API调用日志窗口（无变化） ==========
def render_api_logs():
    """渲染API调用失败日志窗口"""
    if not st.session_state.api_log_initialized:
        st.sidebar.markdown("---")
        st.sidebar.subheader("API调用失败日志")
        st.session_state.api_log_placeholder = st.sidebar.empty()
        st.session_state.api_log_initialized = True

    if not st.session_state.api_fail_logs:
        with st.session_state.api_log_placeholder.container():
            st.caption("暂无API调用失败记录")
        return

    log_content = ""
    for log in reversed(list(st.session_state.api_fail_logs)):
        timestamp_str = log['timestamp'].strftime('%m-%d %H:%M')
        log_content += f"**{timestamp_str}** - {log['api_type']} - {log['symbol']}: `{log['error']}`  \n"

    with st.session_state.api_log_placeholder.container():
        st.markdown(log_content, unsafe_allow_html=True)


# ========== 连接状态检查窗口（简化emoji） ==========
def render_connection_status():
    st.sidebar.subheader('WebSocket连接状态')

    status_emoji = "🟢" if st.session_state.ws_connected else "🔴"
    status_text = "已连接" if st.session_state.ws_connected else "未连接"
    st.sidebar.markdown(f"**连接状态:** {status_emoji} {status_text}")

    if st.session_state.ws_last_ping_time > 0:
        last_ping = datetime.fromtimestamp(st.session_state.ws_last_ping_time).strftime('%H:%M:%S')
        st.sidebar.markdown(f"**最后Ping:** {last_ping}")

    if st.session_state.ws_last_pong_time > 0:
        last_pong = datetime.fromtimestamp(st.session_state.ws_last_pong_time).strftime('%H:%M:%S')
        st.sidebar.markdown(f"**最后Pong:** {last_pong}")

    st.sidebar.markdown(f"**Ping计数:** {st.session_state.ws_ping_count}")
    st.sidebar.markdown(f"**Pong计数:** {st.session_state.ws_pong_count}")

    if st.session_state.ws_reconnect_count > 0:
        st.sidebar.markdown(
            f"**重连次数:** {st.session_state.ws_reconnect_count}/{st.session_state.ws_max_reconnect}")

    if st.sidebar.button('测试连接', key="test_connection"):
        if st.session_state.ws_client and st.session_state.ws_connected:
            try:
                test_ping_msg = {
                    "time": int(time.time()),
                    "channel": "futures.ping",
                    "event": "subscribe"
                }
                st.session_state.ws_client.ws.send(json.dumps(test_ping_msg))
                st.sidebar.success("已发送测试Ping")
            except Exception as e:
                st.sidebar.error(f"发送测试Ping失败: {e}")
        else:
            st.sidebar.warning("WebSocket未连接")


# ========== WebSocket 客户端（优化：简化更新队列处理） ==========
class GateIOWebSocketClient:
    def __init__(self, api_key, api_secret, symbols, timeframes, on_message_callback):
        self.ws_url = "wss://fx-ws.gateio.ws/v4/ws/usdt"
        self.api_key = api_key
        self.api_secret = api_secret
        self.symbols = symbols
        self.timeframes = timeframes
        self.on_message_callback = on_message_callback
        self.ws = None
        self.connected = False
        self.reconnect_count = 0
        self.max_reconnect = 10
        self.stop_event = threading.Event()
        self.ping_interval = 30
        self.last_ping_time = 0
        self.update_queue = queue.Queue()

    def get_sign(self, channel, event, timestamp):
        s = f'channel={channel}&event={event}&time={timestamp}'
        sign = hmac.new(
            self.api_secret.encode('utf-8'),
            s.encode('utf-8'),
            hashlib.sha512
        ).hexdigest()
        return {'method': 'api_key', 'KEY': self.api_key, 'SIGN': sign}

    def _update_session_state(self, msg_type, **kwargs):
        self.update_queue.put({'type': msg_type, **kwargs})

    def on_open(self, ws):
        self.connected = True
        self._update_session_state('connected', status='已连接', reconnect_count=self.reconnect_count)
        logging.info("WebSocket连接已建立")

        self.stop_event.clear()
        ping_thread = threading.Thread(target=self._send_ping_loop)
        ping_thread.daemon = True
        ping_thread.start()

        for symbol in self.symbols:
            for timeframe in self.timeframes:
                formatted_symbol = symbol.replace('/', '_')
                subscription_msg = {
                    "time": int(time.time()),
                    "channel": "futures.candlesticks",
                    "event": "subscribe",
                    "payload": [formatted_symbol, timeframe]
                }
                try:
                    self.ws.send(json.dumps(subscription_msg))
                    logging.info(f"已订阅 {symbol} {timeframe} K线数据")
                except Exception as e:
                    logging.error(f"订阅失败: {e}")

    def _send_ping_loop(self):
        while not self.stop_event.is_set() and self.connected:
            try:
                current_time = time.time()
                if current_time - self.last_ping_time >= self.ping_interval:
                    ping_msg = {
                        "time": int(current_time),
                        "channel": "futures.ping",
                        "event": "subscribe"
                    }
                    self.ws.send(json.dumps(ping_msg))
                    self.last_ping_time = current_time
                    self._update_session_state('ping', time=current_time)
                    logging.debug("发送ping消息")
            except Exception as e:
                logging.error(f"发送ping消息失败: {e}")
            time.sleep(5)

    def on_message(self, ws, message):
        try:
            data = json.loads(message)
            logging.debug(f"收到WebSocket消息: {data}")

            if data.get('channel') == 'futures.ping' and data.get('event') == 'subscribe':
                logging.debug("收到ping订阅响应")
                return

            if data.get('channel') == 'futures.pong':
                self._update_session_state('pong', time=time.time())
                logging.debug("收到pong响应")
                return

            self.on_message_callback(data)
        except Exception as e:
            logging.error(f"处理WebSocket消息时出错: {e}")

    def on_error(self, ws, error):
        logging.error(f"WebSocket错误: {error}")
        self.connected = False
        self._update_session_state('error', status=f"错误: {error}")

    def on_close(self, ws, close_status_code, close_msg):
        logging.info(f"WebSocket连接已关闭, 代码: {close_status_code}, 消息: {close_msg}")
        self.connected = False
        self._update_session_state('disconnected', status="已断开")
        self.stop_event.set()

        if self.reconnect_count < self.max_reconnect:
            self.reconnect_count += 1
            self._update_session_state('reconnect', count=self.reconnect_count)
            logging.info(f"尝试重新连接 ({self.reconnect_count}/{self.max_reconnect})")
            time.sleep(2)
            self.connect()

    def connect(self):
        try:
            self.ws = websocket.WebSocketApp(
                self.ws_url,
                on_open=self.on_open,
                on_message=self.on_message,
                on_error=self.on_error,
                on_close=self.on_close
            )

            self.ws_thread = threading.Thread(target=self.ws.run_forever)
            self.ws_thread.daemon = True
            self.ws_thread.start()
            logging.info("WebSocket连接线程已启动")
        except Exception as e:
            logging.error(f"WebSocket连接失败: {e}")
            self.connected = False
            self._update_session_state('error', status=f"连接失败: {e}")

    def disconnect(self):
        self.stop_event.set()
        if self.ws:
            self.ws.close()
            logging.info("WebSocket连接已关闭")


# WebSocket消息处理函数（无变化）
def handle_ws_message(data):
    try:
        if data.get('event') == 'subscribe' and data.get('channel') == 'futures.candlesticks':
            result = data.get('result', {})
            if result.get('status') == 'success':
                logging.info(f"订阅成功: {data}")
            return

        if data.get('event') == 'update' and data.get('channel') == 'futures.candlesticks':
            result = data.get('result', {})
            if not result:
                return

            timeframe = result.get('n', '5m')
            symbol_name = result.get('s', '').replace('_', '/') + ':USDT'

            if symbol_name not in st.session_state.symbols_to_monitor:
                return

            kline = result.get('k', {})
            if not kline:
                return

            timestamp = int(kline['t']) * 1000
            open_price = float(kline['o'])
            high_price = float(kline['h'])
            low_price = float(kline['l'])
            close_price = float(kline['c'])
            volume = float(kline['v'])

            cache_key = (symbol_name, timeframe)
            current_time = time.time()

            if cache_key in ohlcv_cache:
                ohlc_data, cache_time = ohlcv_cache[cache_key]

                last_kline = ohlc_data[-1] if ohlc_data else None
                if last_kline and last_kline[0] == timestamp:
                    ohlc_data[-1] = [timestamp, open_price, high_price, low_price, close_price, volume]
                else:
                    ohlc_data.append([timestamp, open_price, high_price, low_price, close_price, volume])
                    if len(ohlc_data) > TIMEFRAMES[timeframe]['max_bars']:
                        ohlc_data.pop(0)

                ohlcv_cache[cache_key] = (ohlc_data, current_time)

                update_incremental_ma(symbol_name, timeframe, close_price)

                process_symbol_immediately(symbol_name, timeframe)

    except Exception as e:
        logging.error(f"处理WebSocket消息时出错: {e}")


def process_ws_updates(ws_client):
    if not ws_client:
        return
    try:
        while not ws_client.update_queue.empty():
            msg = ws_client.update_queue.get_nowait()
            msg_type = msg['type']
            if msg_type == 'ping':
                st.session_state.ws_ping_count += 1
                st.session_state.ws_last_ping_time = msg['time']
            elif msg_type == 'pong':
                st.session_state.ws_pong_count += 1
                st.session_state.ws_last_pong_time = msg['time']
            elif msg_type == 'connected':
                st.session_state.ws_connected = True
                st.session_state.ws_connection_status = msg['status']
                st.session_state.ws_reconnect_count = msg['reconnect_count']
            elif msg_type == 'disconnected':
                st.session_state.ws_connected = False
                st.session_state.ws_connection_status = msg['status']
            elif msg_type == 'error':
                st.session_state.ws_connected = False
                st.session_state.ws_connection_status = msg['status']
            elif msg_type == 'reconnect':
                st.session_state.ws_reconnect_count = msg['count']
    except Exception as e:
        logging.error(f"处理WebSocket更新时出错: {e}")


# 增量更新MA值（无变化）
def update_incremental_ma(symbol, timeframe, price):
    cache_key = (symbol, timeframe)

    if cache_key not in incremental_ma_cache:
        incremental_ma_cache[cache_key] = {
            'ma34': IncrementalMA(34),
            'ma170': IncrementalMA(170)
        }

    ma_data = incremental_ma_cache[cache_key]
    ma34 = ma_data['ma34'].update(price)
    ma170 = ma_data['ma170'].update(price)

    return ma34, ma170


# 立即处理交易对信号（优化：合并long/short处理）
def process_symbol_immediately(symbol, timeframe):
    if symbol not in st.session_state.symbols_to_monitor:
        return

    current_time = time.time()
    last_processed = st.session_state.last_processed[symbol][timeframe]
    min_interval = max(2, CONFIG['polling_intervals'][timeframe] / 5)

    if current_time - last_processed < min_interval:
        return

    st.session_state.last_processed[symbol][timeframe] = current_time

    try:
        exchange = create_exchange(API_KEY, API_SECRET)
        ohlcvs = get_cached_ohlcv(exchange, symbol, timeframe, st.session_state.failed_symbols)
        if ohlcvs is None:
            return

        data = process_data_all(ohlcvs, symbol, timeframe)

        # 检测多头信号
        long_signals = detect_ma34_peak_long_signals(data, symbol, timeframe)
        for sig in long_signals:
            tf = sig['timeframe']
            signal_id = generate_signal_id(sig['symbol'], tf, sig['signal_type'], sig['cross_time'])
            strategy = 'ma34_peak_long'
            if signal_id not in st.session_state.shown_signals[(tf, strategy)]:
                st.session_state.valid_signals[(tf, strategy)].append(sig)
                st.session_state.shown_signals[(tf, strategy)].add(signal_id)
                update_tab_content(tf, strategy)
                _enqueue_latest(sig, tf, strategy, symbol, signal_id)
                render_right_sidebar()

                if CONFIG.get('play_sound', True):
                    threading.Thread(target=play_alert_sound).start()

        # 检测空头信号
        short_signals = detect_ma34_peak_short_signals(data, symbol, timeframe)
        for sig in short_signals:
            tf = sig['timeframe']
            signal_id = generate_signal_id(sig['symbol'], tf, sig['signal_type'], sig['cross_time'])
            strategy = 'ma34_peak_short'
            if signal_id not in st.session_state.shown_signals[(tf, strategy)]:
                st.session_state.valid_signals[(tf, strategy)].append(sig)
                st.session_state.shown_signals[(tf, strategy)].add(signal_id)
                update_tab_content(tf, strategy)
                _enqueue_latest(sig, tf, strategy, symbol, signal_id)
                render_right_sidebar()

                if CONFIG.get('play_sound', True):
                    threading.Thread(target=play_alert_sound).start()

    except Exception as e:
        logging.error(f"处理交易对 {symbol} 时出错: {e}")


# ========== 监控（优化：使用cached exchange，减少重复） ==========
def process_symbol_timeframe(exchange, symbol, timeframe, failed_symbols):
    out_signals = []
    try:
        ohlcvs = get_cached_ohlcv(exchange, symbol, timeframe, failed_symbols)
        if ohlcvs is None:
            return symbol, out_signals
        data = process_data_all(ohlcvs, symbol, timeframe)

        long_signals = detect_ma34_peak_long_signals(data, symbol, timeframe)
        out_signals.extend(long_signals)

        short_signals = detect_ma34_peak_short_signals(data, symbol, timeframe)
        out_signals.extend(short_signals)

        return symbol, out_signals
    except Exception as e:
        add_api_fail_log('process_symbol', f"{symbol}_{timeframe}", str(e))
        return symbol, out_signals


def build_tabs():
    if 'result_containers' not in st.session_state:
        st.session_state.result_containers = {}

    labels = []
    keys = []
    for tf in TIMEFRAMES:
        labels.append(f"{tf.upper()}·多头")
        keys.append((tf, 'ma34_peak_long'))
        labels.append(f"{tf.upper()}·空头")
        keys.append((tf, 'ma34_peak_short'))
    tabs = st.tabs(labels)
    for i, k in enumerate(keys):
        with tabs[i]:
            container = st.container()
            placeholder = st.empty()
            st.session_state.result_containers[k] = {'container': container, 'placeholder': placeholder}


def monitor_symbols(api_key, api_secret):
    exchange = create_exchange(api_key, api_secret)
    build_tabs()

    ws_client = None
    if CONFIG.get('ws_enabled', True) and st.session_state.symbols_to_monitor:
        try:
            ws_client = GateIOWebSocketClient(
                api_key,
                api_secret,
                st.session_state.symbols_to_monitor,
                list(TIMEFRAMES.keys()),
                handle_ws_message
            )
            st.session_state.ws_client = ws_client
            ws_client.connect()
            time.sleep(2)
        except Exception as e:
            logging.error(f"WebSocket客户端初始化失败: {e}")
            st.session_state.ws_connected = False

    progress_bar = st.sidebar.progress(0)
    status_text = st.sidebar.empty()
    stats = st.sidebar.empty()
    max_workers = CONFIG.get('max_workers', 8)

    with ThreadPoolExecutor(max_workers=max_workers) as executor:
        while True:
            process_ws_updates(ws_client)

            start_time = time.time()
            st.session_state.detection_round += 1

            current_time = time.time()
            if current_time - st.session_state.last_symbols_refresh > CONFIG['symbols_refresh_interval']:
                with st.spinner('刷新监控标的列表中...'):
                    new_symbols = get_valid_symbols(api_key, api_secret, CONFIG['top_n_symbols'])
                    if new_symbols:
                        st.session_state.symbols_to_monitor = new_symbols
                        st.session_state.last_symbols_refresh = current_time
                        st.sidebar.success(f"已刷新监控标的列表 ({len(new_symbols)}个交易对)")

            new_signals = defaultdict(int)
            symbols = [s for s in st.session_state.symbols_to_monitor if s not in st.session_state.failed_symbols]
            if not symbols:
                time.sleep(30)
                continue

            if CONFIG.get('ws_enabled', True) and not st.session_state.ws_connected:
                if ws_client and ws_client.reconnect_count < ws_client.max_reconnect:
                    logging.info("尝试重新连接WebSocket")
                    try:
                        ws_client.connect()
                        time.sleep(3)
                    except Exception as e:
                        logging.error(f"WebSocket重连失败: {e}")

            sleep_time = 5 if st.session_state.ws_connected else 45

            failed_copy = st.session_state.failed_symbols.copy()
            futures = []

            for s in symbols:
                for tf in TIMEFRAMES:
                    elapsed = time.time() - st.session_state.last_processed[s][tf]
                    if elapsed < CONFIG['polling_intervals'][tf]:
                        continue

                    futures.append(executor.submit(process_symbol_timeframe, exchange, s, tf, failed_copy))
                    st.session_state.last_processed[s][tf] = time.time()

            for i, fut in enumerate(as_completed(futures)):
                progress = (i + 1) / max(1, len(futures))
                progress_bar.progress(progress)
                status_text.text(f"检测进度: {progress * 100:.1f}%")
                symbol, signals = fut.result()
                play_sound = False
                for sig in signals:
                    tf = sig['timeframe']
                    strategy = 'ma34_peak_long' if sig['direction'] == 'long' else 'ma34_peak_short'
                    signal_id = generate_signal_id(sig['symbol'], tf, sig['signal_type'], sig['cross_time'])
                    if signal_id not in st.session_state.shown_signals[(tf, strategy)]:
                        st.session_state.valid_signals[(tf, strategy)].append(sig)
                        st.session_state.shown_signals[(tf, strategy)].add(signal_id)
                        new_signals[(tf, strategy)] += 1
                        play_sound = True
                        update_tab_content(tf, strategy)
                        _enqueue_latest(sig, tf, strategy, symbol, signal_id)
                        render_right_sidebar()
                if play_sound and CONFIG.get('play_sound', True):
                    play_alert_sound()

            render_api_logs()

            status_emoji = "🟢" if st.session_state.ws_connected else "🔴"
            status_text_ws = "已连接" if st.session_state.ws_connected else "未连接"
            ws_status = f"{status_emoji} {status_text_ws}"
            reconnect_info = f"重连: {st.session_state.ws_reconnect_count}/{st.session_state.ws_max_reconnect}" if ws_client else "未初始化"

            stats.markdown(
                f"轮次: {st.session_state.detection_round} | 新信号: {dict(new_signals)} | "
                f"失败: {len(st.session_state.failed_symbols)} | WS: {ws_status} | {reconnect_info}")

            elapsed = time.time() - start_time
            sleep_time = max(sleep_time - elapsed, 1)
            time.sleep(sleep_time)


# ========== 入口（优化：提取配置UI） ==========
def render_config_ui():
    st.sidebar.header('运行参数')
    st.sidebar.subheader('监控设置')
    CONFIG['max_workers'] = st.sidebar.number_input('并发线程数', 1, 12, 4, 1)
    CONFIG['play_sound'] = st.sidebar.checkbox('新信号播放声音', True)
    CONFIG['top_n_symbols'] = st.sidebar.selectbox('按交易额获取交易对数量', [50, 100, 150, 200, 300, 500],
                                                   index=4)
    CONFIG['ws_enabled'] = st.sidebar.checkbox('启用WebSocket实时数据', True)

    st.sidebar.subheader('策略参数')
    CONFIG['peak_window'] = st.sidebar.number_input('最新K线窗口数', min_value=50, max_value=1000, value=315,
                                                    step=5)
    CONFIG['peak_lr'] = st.sidebar.number_input('MA34波峰/波谷前后K线数', min_value=3, max_value=30, value=13,
                                                step=1)

    st.sidebar.subheader('突破K线参数设置')
    CONFIG['breakout_config']['lookback_window'] = st.sidebar.number_input(
        '统计窗口（K线数量）',
        min_value=10,
        max_value=100,
        value=BREAKOUT_DEFAULTS['lookback_window'],
        step=1,
        help="用于计算平均涨跌幅和成交量的K线数量"
    )

    CONFIG['breakout_config']['price_multiple'] = st.sidebar.number_input(
        '价格倍数阈值',
        min_value=1.0,
        max_value=10.0,
        value=BREAKOUT_DEFAULTS['price_multiple'],
        step=0.1,
        format="%.1f",
        help="突破K线涨跌幅相对于平均涨跌幅的倍数"
    )

    CONFIG['breakout_config']['volume_multiple'] = st.sidebar.number_input(
        '成交量倍数阈值',
        min_value=1.0,
        max_value=10.0,
        value=BREAKOUT_DEFAULTS['volume_multiple'],
        step=0.1,
        format="%.1f",
        help="突破K线成交量相对于平均成交量的倍数"
    )

    CONFIG['breakout_config']['recent_bars'] = st.sidebar.number_input(
        '最新K线窗口',
        min_value=1,
        max_value=10,
        value=BREAKOUT_DEFAULTS['recent_bars'],
        step=1,
        help="突破K线必须发生在最新的多少根K线内"
    )

    st.sidebar.subheader('多头涨幅阈值设置 (%)MA170最小值/MA34最小波峰')
    for tf in TIMEFRAMES:
        default_val = THRESHOLD_DEFAULTS_LONG[tf]
        CONFIG['thresholds_long'][tf] = st.sidebar.number_input(
            f'{tf.upper()}多头阈值',
            min_value=0.01,
            max_value=50.0,
            value=default_val,
            step=0.01,
            format="%.2f",
            key=f"long_{tf}"
        )

    st.sidebar.subheader('空头跌幅阈值设置 (%)MA34最大波谷/MA170波峰')
    for tf in TIMEFRAMES:
        default_val = THRESHOLD_DEFAULTS_SHORT[tf]
        CONFIG['thresholds_short'][tf] = st.sidebar.number_input(
            f'{tf.upper()}空头阈值',
            min_value=0.01,
            max_value=50.0,
            value=default_val,
            step=0.01,
            format="%.2f",
            key=f"short_{tf}"
        )

    st.sidebar.subheader('价格偏离阈值设置 (%)最新价/ma34极值')
    for tf in TIMEFRAMES:
        default_val = PRICE_DEVIATION_DEFAULTS[tf]
        CONFIG['price_deviation_thresholds'][tf] = st.sidebar.number_input(
            f'{tf.upper()}价格偏离阈值',
            min_value=0.01,
            max_value=50.0,
            value=default_val,
            step=0.01,
            format="%.2f",
            key=f"price_dev_{tf}"
        )

    st.sidebar.subheader('轮询间隔设置 (秒)')
    for tf in TIMEFRAMES:
        default_interval = CONFIG['polling_intervals'][tf]
        CONFIG['polling_intervals'][tf] = st.sidebar.number_input(
            f'{tf.upper()}轮询间隔',
            min_value=5,
            max_value=600,
            value=default_interval,
            step=5
        )

    render_connection_status()

    st.sidebar.subheader('API & 控制')
    api_key = st.sidebar.text_input('Gate.io API Key', value=API_KEY)
    api_secret = st.sidebar.text_input('Gate.io API Secret', value=API_SECRET, type='password')
    start_btn = st.sidebar.button('开始监控', key="start_monitor")

    return api_key, api_secret, start_btn


def main():
    # 应用全局样式（无变化）
    st.markdown("""
        <style>
        /* 主标题样式 */
        .title {
            color: #8B4513;
            font-weight: 700;
            font-size: 28px;
            margin-bottom: 20px;
            text-align: center;
            background: linear-gradient(to right, #D4AF37, #8B4513);
            -webkit-background-clip: text;
            -webkit-text-fill-color: transparent;
            padding: 10px 0;
            border-bottom: 2px solid #D4AF37;
        }

        /* 整体背景 */
        body {
            background-color: #f8f0e0;
            color: #5D4037;
            font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
        }

        /* 调整主内容区域宽度，为右侧栏留出空间 */
        .main .block-container {
            padding-right: 350px;
        }

        /* 标签页容器横向滚动 */
        .stTabs > div {
            overflow-x: auto;
            white-space: nowrap;
        }

        /* 隐藏水平滚动条（可选） */
        .stTabs > div::-webkit-scrollbar {
            display: none;
        }

        /* 侧边栏样式 */
        .sidebar .sidebar-content {
            background-color: #f5e7c8;
            padding: 20px 15px;
            border-right: 1px solid #D4AF37;
        }

        .stSidebar .sidebar-content h1, 
        .stSidebar .sidebar-content h2, 
        .stSidebar .sidebar-content h3, 
        .stSidebar .sidebar-content h4 {
            color: #8B4513 !important;
        }

        .stSidebar .sidebar-content .stNumberInput label,
        .stSidebar .sidebar-content .stSelectbox label,
        .stSidebar .sidebar-content .stTextInput label,
        .stSidebar .sidebar-content .stCheckbox label {
            color: #8B4513 !important;
        }

        /* 输入框和按钮样式 */
        .stTextInput>div>div>input, .stNumberInput>div>div>input {
            background-color: #f8f0e0;
            color: #8B4513;
            border: 1px solid #D4AF37;
            border-radius: 4px;
            padding: 8px 12px;
        }

        .stButton>button {
            background-color: #D4AF37;
            color: #5D4037;
            border-radius: 4px;
            padding: 8px 16px;
            font-weight: 500;
            border: none;
            transition: all 0.3s;
            width: 100%;
        }

        .stButton>button:hover {
            background-color: #C5A028;
            transform: translateY(-2px);
            box-shadow: 0 4px 8px rgba(212, 175, 55, 0.4);
        }

        /* 标签页样式 */
        .stTabs [role="tab"] {
            background-color: #f5e7c8;
            color: #8B4513;
            border-radius: 8px 8px 0 0;
            padding: 8px 9px;
            font-weight: 500;
            transition: all 0.3s;
            border: 1px solid #D4AF37;
            margin: 0 0px;
            font-size: 14px;
        }

        .stTabs [role="tab"][aria-selected="true"] {
            background-color: #D4AF37;
            color: #5D4037;
            font-weight: 600;
        }

        .stTabs [role="tab"]:hover {
            background-color: #f0d8a8;
        }

        /* 进度条样式 */
        .stProgress>div>div>div {
            background-color: #D4AF37;
        }

        /* 文本样式 */
        .stMarkdown, .stText, .stCaption {
            color: #8B4513;
        }

        /* 容器样式 */
        .stContainer {
            background-color: #f5e7c8;
            border-radius: 8px;
            padding: 15px;
            border: 1px solid #D4AF37;
        }

        /* 滚动条样式 */
        ::-webkit-scrollbar {
            width: 8px;
        }

        ::-webkit-scrollbar-track {
            background: #f5e7c8;
        }

        ::-webkit-scrollbar-thumb {
            background: #D4AF37;
            border-radius: 4px;
        }

        ::-webkit-scrollbar-thumb:hover {
            background: #C5A028;
        }

        /* 表格样式 */
        .stDataFrame {
            background-color: #f8f0e0;
            border: 1px solid #D4AF37;
        }
        </style>
        """, unsafe_allow_html=True)

    st.markdown('<h1 class="title">区块链金融量化监控系统</h1>', unsafe_allow_html=True)
    st.caption("专业量化策略监控 | 多头与空头双向信号检测", unsafe_allow_html=True)

    init_session_state()
    api_key, api_secret, start_btn = render_config_ui()

    if start_btn:
        if not api_key or not api_secret:
            st.sidebar.error('请填写 API Key/Secret')
            return
        with st.spinner('正在加载交易对数据...'):
            st.session_state.symbols_to_monitor = get_valid_symbols(api_key, api_secret, CONFIG['top_n_symbols'])
            st.session_state.last_symbols_refresh = time.time()

            for symbol in st.session_state.symbols_to_monitor:
                for tf in TIMEFRAMES:
                    st.session_state.last_processed[symbol][tf] = 0

            st.sidebar.subheader(f"监控标的 ({len(st.session_state.symbols_to_monitor)}个)")
            symbols_container = st.sidebar.container(height=300)
            symbols_container.write(
                ", ".join([simplify_symbol(s) for s in st.session_state.symbols_to_monitor]))
        monitor_symbols(api_key, api_secret)
    else:
        st.info('配置完成后点击侧栏的【开始监控】按钮以启动检测。')


if __name__ == '__main__':
    main()