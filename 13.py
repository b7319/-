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
    '1m': {'interval': 60, 'max_bars': 1000, 'cache_ttl': 10},
    '5m': {'interval': 300, 'max_bars': 1000, 'cache_ttl': 60},
    '30m': {'interval': 1800, 'max_bars': 1000, 'cache_ttl': 300},
}

# 添加默认阈值配置MA34最大波谷/MA170波峰 - 多头和空头
THRESHOLD_DEFAULTS_LONG = {
    '1m': 0.31,
    '5m': 6.86,
    '30m': 13.14,
}

THRESHOLD_DEFAULTS_SHORT = {
    '1m': 0.31,
    '5m': 6.86,
    '30m': 13.14,
}

# 添加价格偏离阈值默认配置
PRICE_DEVIATION_DEFAULTS = {
    '1m': 0.31,
    '5m': 6.86,
    '30m': 13.14,
}

# 添加回踩阈值配置
NEW_CONDITION_THRESHOLD_DEFAULTS = {
    '1m': 0.31,
    '5m': 6.31,
    '30m': 13.14,
}

# 添加回踩时间窗口默认值
NEW_CONDITION_WINDOW_DEFAULTS = 13

# 添加回踩波峰波谷检测窗口默认值
NEW_CONDITION_PEAK_LR_DEFAULTS = 3

# 突破信号参数默认值
BREAKOUT_AMPLITUDE_MULTIPLIER_DEFAULT = 3.0
BREAKOUT_VOLUME_MULTIPLIER_DEFAULT = 3.0
BREAKOUT_RECENT_KLINE_COUNT_DEFAULT = 31
BREAKOUT_TIME_WINDOW_DEFAULT = 3

# MACD参数默认值
MACD_FAST_DEFAULT = 12
MACD_SLOW_DEFAULT = 26
MACD_SIGNAL_DEFAULT = 9

STRATEGIES = {
    'ma34_peak_long': 'MA34有效波峰 ≤ MA170最低值 (多头)',
    'ma34_peak_short': 'MA34有效波谷 ≥ MA170最高值 (空头)'
}

CONFIG = {
    'fetch_limit': 1000,
    'max_workers': 8,
    'play_sound': True,
    'top_n_symbols': 150,
    'peak_window': 168,  # 最新K线窗口数
    'peak_lr': 13,  # 波峰前后K线数量
    'peak_lr_recent': NEW_CONDITION_PEAK_LR_DEFAULTS,  # 回踩波峰波谷检测窗口
    'thresholds_long': THRESHOLD_DEFAULTS_LONG.copy(),  # 多头阈值配置
    'thresholds_short': THRESHOLD_DEFAULTS_SHORT.copy(),  # 空头阈值配置
    'price_deviation_thresholds': PRICE_DEVIATION_DEFAULTS.copy(),  # 价格偏离阈值配置
    'symbols_refresh_interval': 900,  # 监控标的刷新间隔改为15分钟（900秒）
    'new_condition_thresholds': NEW_CONDITION_THRESHOLD_DEFAULTS.copy(),  # 回踩阈值配置
    'new_condition_window': NEW_CONDITION_WINDOW_DEFAULTS,  # 回踩时间窗口
    'ws_enabled': True,
    'breakout_amplitude_multiplier': BREAKOUT_AMPLITUDE_MULTIPLIER_DEFAULT,  # 突破K线涨跌幅倍数
    'breakout_volume_multiplier': BREAKOUT_VOLUME_MULTIPLIER_DEFAULT,  # 突破K线成交量倍数
    'breakout_recent_kline_count': BREAKOUT_RECENT_KLINE_COUNT_DEFAULT,  # 突破检测参考K线数量
    'breakout_time_window': BREAKOUT_TIME_WINDOW_DEFAULT,  # 突破检测时间窗口
    'polling_intervals': {
        '1m': 15,
        '5m': 30,
        '30m': 120,
    },
    'macd_fast': MACD_FAST_DEFAULT,  # MACD快线周期
    'macd_slow': MACD_SLOW_DEFAULT,  # MACD慢线周期
    'macd_signal': MACD_SIGNAL_DEFAULT,  # MACD信号线周期
}

# Session 初始化
if 'valid_signals' not in st.session_state:
    st.session_state.valid_signals = defaultdict(list)
if 'shown_signals' not in st.session_state:
    st.session_state.shown_signals = defaultdict(set)
if 'detection_round' not in st.session_state:
    st.session_state.detection_round = 0
if 'failed_symbols' not in st.session_state:
    st.session_state.failed_symbols = set()
if 'symbols_to_monitor' not in st.session_state:
    st.session_state.symbols_to_monitor = []
if 'latest_signals_ticker' not in st.session_state:
    st.session_state.latest_signals_ticker = deque(maxlen=68)
if 'ticker_seen' not in st.session_state:
    st.session_state.ticker_seen = set()
if 'right_panel_placeholder' not in st.session_state:
    st.session_state.right_panel_placeholder = None
if 'right_panel_css_injected' not in st.session_state:
    st.session_state.right_panel_css_injected = False
if 'result_containers' not in st.session_state:
    st.session_state.result_containers = {}
if 'api_fail_logs' not in st.session_state:  # API调用失败日志
    st.session_state.api_fail_logs = deque(maxlen=50)
if 'last_symbols_refresh' not in st.session_state:  # 上次刷新标的的时间
    st.session_state.last_symbols_refresh = 0
if 'api_log_initialized' not in st.session_state:  # 新增：API日志是否已初始化
    st.session_state.api_log_initialized = False
if 'ws_connected' not in st.session_state:
    st.session_state.ws_connected = False
if 'ws_client' not in st.session_state:
    st.session_state.ws_client = None
if 'last_processed' not in st.session_state:
    st.session_state.last_processed = defaultdict(lambda: defaultdict(float))
if 'ws_reconnect_count' not in st.session_state:
    st.session_state.ws_reconnect_count = 0
if 'ws_max_reconnect' not in st.session_state:
    st.session_state.ws_max_reconnect = 10
if 'ws_last_ping_time' not in st.session_state:
    st.session_state.ws_last_ping_time = 0
if 'ws_last_pong_time' not in st.session_state:
    st.session_state.ws_last_pong_time = 0
if 'ws_ping_count' not in st.session_state:
    st.session_state.ws_ping_count = 0
if 'ws_pong_count' not in st.session_state:
    st.session_state.ws_pong_count = 0
if 'ws_connection_status' not in st.session_state:
    st.session_state.ws_connection_status = "未连接"
if 'all_signals_db' not in st.session_state:  # 所有信号的数据库
    st.session_state.all_signals_db = []
if 'breakout_signals' not in st.session_state:  # 突破信号
    st.session_state.breakout_signals = []
if 'shown_breakout_signals' not in st.session_state:  # 已显示的突破信号
    st.session_state.shown_breakout_signals = set()
if 'breakout_panel_placeholder' not in st.session_state:  # 突破信号面板占位符
    st.session_state.breakout_panel_placeholder = None
if 'breakout_panel_css_injected' not in st.session_state:  # 突破信号面板CSS是否已注入
    st.session_state.breakout_panel_css_injected = False


# 使用队列进行增量计算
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


# 全局缓存
ohlcv_cache = {}
incremental_ma_cache = {}


# ========== WebSocket 客户端 ==========
class GateIOWebSocketClient:
    def __init__(self, api_key, api_secret, symbols, timeframes, on_message_callback):
        # 使用主网URL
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
        self.ping_interval = 30  # 30秒发送一次ping
        self.last_ping_time = 0

    def get_sign(self, channel, event, timestamp):
        s = f'channel={channel}&event={event}&time={timestamp}'
        sign = hmac.new(
            self.api_secret.encode('utf-8'),
            s.encode('utf-8'),
            hashlib.sha512
        ).hexdigest()
        return {'method': 'api_key', 'KEY': self.api_key, 'SIGN': sign}

    def on_open(self, ws):
        self.connected = True
        st.session_state.ws_connected = True
        st.session_state.ws_connection_status = "已连接"
        st.session_state.ws_reconnect_count = 0
        logging.info("WebSocket连接已建立")

        # 启动ping线程
        self.stop_event.clear()
        ping_thread = threading.Thread(target=self._send_ping_loop)
        ping_thread.daemon = True
        ping_thread.start()

        # 订阅K线频道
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
                    # 发送ping消息
                    ping_msg = {
                        "time": int(current_time),
                        "channel": "futures.ping",
                        "event": "subscribe"
                    }
                    self.ws.send(json.dumps(ping_msg))
                    self.last_ping_time = current_time
                    st.session_state.ws_last_ping_time = current_time
                    st.session_state.ws_ping_count += 1
                    logging.debug("发送ping消息")
            except Exception as e:
                logging.error(f"发送ping消息失败: {e}")
            time.sleep(5)  # 每5秒检查一次

    def on_message(self, ws, message):
        try:
            data = json.loads(message)
            logging.debug(f"收到WebSocket消息: {data}")

            # 处理ping响应
            if data.get('channel') == 'futures.ping' and data.get('event') == 'subscribe':
                logging.debug("收到ping订阅响应")
                return

            # 处理pong响应
            if data.get('channel') == 'futures.pong':
                st.session_state.ws_last_pong_time = time.time()
                st.session_state.ws_pong_count += 1
                logging.debug("收到pong响应")
                return

            self.on_message_callback(data)
        except Exception as e:
            logging.error(f"处理WebSocket消息时出错: {e}")

    def on_error(self, ws, error):
        logging.error(f"WebSocket错误: {error}")
        self.connected = False
        st.session_state.ws_connected = False
        st.session_state.ws_connection_status = f"错误: {error}"

    def on_close(self, ws, close_status_code, close_msg):
        logging.info(f"WebSocket连接已关闭, 代码: {close_status_code}, 消息: {close_msg}")
        self.connected = False
        st.session_state.ws_connected = False
        st.session_state.ws_connection_status = "已断开"
        self.stop_event.set()

        # 尝试重连
        if self.reconnect_count < self.max_reconnect:
            self.reconnect_count += 1
            st.session_state.ws_reconnect_count = self.reconnect_count
            logging.info(f"尝试重新连接 ({self.reconnect_count}/{self.max_reconnect})")
            time.sleep(2)
            self.connect()

    def connect(self):
        try:
            # 创建新的WebSocket连接
            self.ws = websocket.WebSocketApp(
                self.ws_url,
                on_open=self.on_open,
                on_message=self.on_message,
                on_error=self.on_error,
                on_close=self.on_close
            )

            # 在后台线程中运行WebSocket
            self.ws_thread = threading.Thread(target=self.ws.run_forever)
            self.ws_thread.daemon = True
            self.ws_thread.start()
            logging.info("WebSocket连接线程已启动")
        except Exception as e:
            logging.error(f"WebSocket连接失败: {e}")
            self.connected = False
            st.session_state.ws_connected = False
            st.session_state.ws_connection_status = f"连接失败: {e}"

    def disconnect(self):
        self.stop_event.set()
        if self.ws:
            self.ws.close()
            logging.info("WebSocket连接已关闭")


# WebSocket消息处理函数
def handle_ws_message(data):
    try:
        # 检查是否是订阅成功的响应
        if data.get('event') == 'subscribe' and data.get('channel') == 'futures.candlesticks':
            result = data.get('result', {})
            if result.get('status') == 'success':
                logging.info(f"订阅成功: {data}")
            return

        # 检查是否是K线更新
        if data.get('event') == 'update' and data.get('channel') == 'futures.candlesticks':
            result = data.get('result', {})
            if not result:
                return

            # 解析K线数据
            timeframe = result.get('n', '1m')
            symbol_name = result.get('s', '').replace('_', '/') + ':USDT'

            # 检查是否是我们监控的交易对
            if symbol_name not in st.session_state.symbols_to_monitor:
                return

            # 转换K线数据格式
            kline = result.get('k', {})
            if not kline:
                return

            # 时间戳 (秒转换为毫秒)
            timestamp = int(kline['t']) * 1000
            open_price = float(kline['o'])
            high_price = float(kline['h'])
            low_price = float(kline['l'])
            close_price = float(kline['c'])
            volume = float(kline['v'])

            # 更新缓存
            cache_key = (symbol_name, timeframe)
            current_time = time.time()

            if cache_key in ohlcv_cache:
                # 更新现有数据
                ohlc_data, cache_time = ohlcv_cache[cache_key]

                # 检查是否是同一根K线
                last_kline = ohlc_data[-1] if ohlc_data else None
                if last_kline and last_kline[0] == timestamp:
                    # 更新当前K线
                    ohlc_data[-1] = [timestamp, open_price, high_price, low_price, close_price, volume]
                else:
                    # 添加新K线
                    ohlc_data.append([timestamp, open_price, high_price, low_price, close_price, volume])
                    # 保持数据长度
                    if len(ohlc_data) > TIMEFRAMES[timeframe]['max_bars']:
                        ohlc_data.pop(0)

                ohlcv_cache[cache_key] = (ohlc_data, current_time)

                # 更新增量MA计算
                update_incremental_ma(symbol_name, timeframe, close_price)

                # 立即处理这个交易对和时间框架的信号
                process_symbol_immediately(symbol_name, timeframe)

    except Exception as e:
        logging.error(f"处理WebSocket消息时出错: {e}")


# 增量更新MA值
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


# 立即处理交易对信号
def process_symbol_immediately(symbol, timeframe):
    # 检查是否在监控列表中
    if symbol not in st.session_state.symbols_to_monitor:
        return

    # 检查处理频率限制
    current_time = time.time()
    last_processed = st.session_state.last_processed[symbol][timeframe]
    min_interval = max(2, CONFIG['polling_intervals'][timeframe] / 5)

    if current_time - last_processed < min_interval:
        return

    st.session_state.last_processed[symbol][timeframe] = current_time

    # 处理信号
    try:
        exchange = ccxt.gateio({'apiKey': API_KEY, 'secret': API_SECRET, 'enableRateLimit': True})
        ohlcvs = get_cached_ohlcv(exchange, symbol, timeframe, st.session_state.failed_symbols)
        if ohlcvs is None:
            return

        data = process_data_all(ohlcvs, symbol, timeframe)

        # 检测多头信号
        long_signals = detect_ma34_peak_long_signals(data, symbol, timeframe)
        for sig in long_signals:
            tf = sig['timeframe']
            signal_id = generate_signal_id(sig['symbol'], tf, sig['signal_type'], sig['cross_time'])
            if signal_id not in st.session_state.shown_signals[(tf, 'ma34_peak_long')]:
                st.session_state.valid_signals[(tf, 'ma34_peak_long')].append(sig)
                st.session_state.shown_signals[(tf, 'ma34_peak_long')].add(signal_id)
                update_tab_content(tf, 'ma34_peak_long')
                _enqueue_latest(sig, tf, 'ma34_peak_long', symbol, signal_id)
                render_right_sidebar()

                # 将信号添加到数据库（1m级别的不添加）
                if tf != '1m':
                    add_signal_to_db(sig)

                if CONFIG.get('play_sound', True):
                    threading.Thread(target=play_alert_sound).start()

        # 检测空头信号
        short_signals = detect_ma34_peak_short_signals(data, symbol, timeframe)
        for sig in short_signals:
            tf = sig['timeframe']
            signal_id = generate_signal_id(sig['symbol'], tf, sig['signal_type'], sig['cross_time'])
            if signal_id not in st.session_state.shown_signals[(tf, 'ma34_peak_short')]:
                st.session_state.valid_signals[(tf, 'ma34_peak_short')].append(sig)
                st.session_state.shown_signals[(tf, 'ma34_peak_short')].add(signal_id)
                update_tab_content(tf, 'ma34_peak_short')
                _enqueue_latest(sig, tf, 'ma34_peak_short', symbol, signal_id)
                render_right_sidebar()

                # 将信号添加到数据库（1m级别的不添加）
                if tf != '1m':
                    add_signal_to_db(sig)

                if CONFIG.get('play_sound', True):
                    threading.Thread(target=play_alert_sound).start()

    except Exception as e:
        logging.error(f"处理交易对 {symbol} 时出错: {e}")


# ========== 突破信号检测 ==========
def add_signal_to_db(signal):
    """将信号添加到数据库（1m级别的不添加）"""
    # 如果是1m级别的信号，不添加到数据库
    if signal['timeframe'] == '1m':
        return

    signal_id = generate_signal_id(signal['symbol'], signal['timeframe'], signal['signal_type'], signal['cross_time'])

    # 检查是否已存在
    for existing_signal in st.session_state.all_signals_db:
        existing_id = generate_signal_id(
            existing_signal['symbol'],
            existing_signal['timeframe'],
            existing_signal['signal_type'],
            existing_signal['cross_time']
        )
        if existing_id == signal_id:
            return

    # 添加突破检测标记
    signal['breakout_detected'] = False
    signal['breakout_time'] = None
    signal['breakout_amplitude'] = 0.0
    signal['breakout_volume'] = 0.0

    st.session_state.all_signals_db.append(signal)
    logging.info(f"已将信号添加到数据库: {signal['symbol']} {signal['timeframe']} {signal['direction']}")


def detect_breakout_signals():
    """检测突破信号"""
    if not st.session_state.all_signals_db:
        return

    exchange = ccxt.gateio({'apiKey': API_KEY, 'secret': API_SECRET, 'enableRateLimit': True})
    new_breakout_signals = []

    for signal in st.session_state.all_signals_db:
        # 如果已经检测到突破，跳过
        if signal.get('breakout_detected', False):
            continue

        symbol = signal['symbol']
        timeframe = signal['timeframe']

        try:
            # 获取K线数据
            ohlcvs = get_cached_ohlcv(exchange, symbol, timeframe, st.session_state.failed_symbols)
            if ohlcvs is None or len(ohlcvs) < CONFIG['breakout_recent_kline_count'] + CONFIG['breakout_time_window']:
                continue

            # 计算最近K线的平均涨跌幅和平均成交量
            recent_kline_count = CONFIG['breakout_recent_kline_count']
            recent_klines = ohlcvs[
                            -(recent_kline_count + CONFIG['breakout_time_window']):-CONFIG['breakout_time_window']]

            if len(recent_klines) < recent_kline_count:
                continue

            # 计算平均涨跌幅（K线实体部分绝对值）
            total_amplitude = 0.0
            total_volume = 0.0

            for kline in recent_klines:
                open_price = kline[1]
                close_price = kline[4]
                amplitude = abs(close_price - open_price)
                total_amplitude += amplitude
                total_volume += kline[5]  # 成交量

            avg_amplitude = total_amplitude / recent_kline_count
            avg_volume = total_volume / recent_kline_count

            # 检查最新的几根K线是否有突破
            breakout_klines = ohlcvs[-CONFIG['breakout_time_window']:]

            for i, kline in enumerate(breakout_klines):
                open_price = kline[1]
                close_price = kline[4]
                volume = kline[5]

                # 计算当前K线的涨跌幅
                current_amplitude = abs(close_price - open_price)

                # 检查突破条件 - 增加阴阳K线限制
                is_bullish_kline = close_price > open_price  # 阳线
                is_bearish_kline = close_price < open_price  # 阴线

                # 多头突破需要阳线，空头突破需要阴线
                if (current_amplitude >= avg_amplitude * CONFIG['breakout_amplitude_multiplier'] and
                        volume >= avg_volume * CONFIG['breakout_volume_multiplier']):

                    # 检查阴阳K线条件
                    if signal['direction'] == 'long' and not is_bullish_kline:
                        continue  # 多头突破需要阳线
                    if signal['direction'] == 'short' and not is_bearish_kline:
                        continue  # 空头突破需要阴线

                    # 新增限制条件：多头突破K收盘价>=MA34最小波峰值，空头突破K收盘价<=MA34最大波谷值
                    if signal['direction'] == 'long' and close_price < signal.get('ma34_min_peak', 0):
                        continue  # 多头突破K收盘价必须>=MA34最小波峰值
                    if signal['direction'] == 'short' and close_price > signal.get('ma34_max_trough', float('inf')):
                        continue  # 空头突破K收盘价必须<=MA34最大波谷值

                    # 标记信号为已突破
                    signal['breakout_detected'] = True
                    signal['breakout_time'] = datetime.fromtimestamp(kline[0] / 1000, tz=beijing_tz)
                    signal['breakout_amplitude'] = current_amplitude
                    signal['breakout_volume'] = volume
                    signal['breakout_kline_index'] = i

                    # 创建突破信号
                    breakout_signal = signal.copy()
                    breakout_signal['breakout_detection_time'] = datetime.now(beijing_tz)
                    breakout_signal['avg_amplitude'] = avg_amplitude
                    breakout_signal['avg_volume'] = avg_volume
                    breakout_signal['amplitude_multiplier'] = current_amplitude / avg_amplitude
                    breakout_signal['volume_multiplier'] = volume / avg_volume

                    new_breakout_signals.append(breakout_signal)
                    logging.info(f"检测到突破信号: {symbol} {timeframe} {signal['direction']}")
                    break

        except Exception as e:
            logging.error(f"检测突破信号时出错 {symbol} {timeframe}: {e}")
            continue

    # 处理新的突破信号
    for breakout_signal in new_breakout_signals:
        signal_id = generate_breakout_signal_id(breakout_signal)

        if signal_id not in st.session_state.shown_breakout_signals:
            # 添加到突破信号列表
            st.session_state.breakout_signals.append(breakout_signal)
            st.session_state.shown_breakout_signals.add(signal_id)
            render_breakout_panel()

            if CONFIG.get('play_sound', True):
                threading.Thread(target=play_alert_sound).start()


def generate_breakout_signal_id(signal):
    """生成突破信号唯一ID"""
    breakout_time = signal.get('breakout_time', signal['cross_time'])
    ts = int(breakout_time.timestamp())
    unique_str = f"{signal['symbol']}|{signal['timeframe']}|{ts}|breakout|{signal['direction']}"
    return hashlib.md5(unique_str.encode()).hexdigest()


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
    # 确保api_fail_logs存在
    if 'api_fail_logs' not in st.session_state:
        st.session_state.api_fail_logs = deque(maxlen=50)

    log_entry = {
        'timestamp': datetime.now(beijing_tz),
        'api_type': api_type,
        'symbol': symbol,
        'error': error_msg
    }
    st.session_state.api_fail_logs.append(log_entry)


# ========== MACD计算函数 ==========
def calculate_macd(prices, fast_period=12, slow_period=26, signal_period=9):
    """
    计算MACD指标
    """
    if len(prices) < slow_period + signal_period - 1:  # 修改：加强长度检查，确保足够计算DEA
        return None, None, None

    # 计算EMA
    def ema(data, period):
        if len(data) < period:
            return None
        ema_values = []
        multiplier = 2 / (period + 1)
        # 第一个EMA是简单移动平均
        ema_values.append(np.mean(data[:period]))
        # 计算后续的EMA
        for i in range(period, len(data)):
            ema_value = (data[i] - ema_values[-1]) * multiplier + ema_values[-1]
            ema_values.append(ema_value)
        return ema_values

    fast_ema = ema(prices, fast_period)
    slow_ema = ema(prices, slow_period)

    if fast_ema is None or slow_ema is None:
        return None, None, None

    # 确保长度一致
    min_len = min(len(fast_ema), len(slow_ema))
    fast_ema = fast_ema[-min_len:]
    slow_ema = slow_ema[-min_len:]

    # 计算DIF (MACD线)
    dif = [fast_ema[i] - slow_ema[i] for i in range(min_len)]

    # 计算DEA (信号线)
    dea = ema(dif, signal_period)

    if dea is None:
        return None, None, None

    # 确保长度一致
    min_len2 = min(len(dif), len(dea))
    dif = dif[-min_len2:]
    dea = dea[-min_len2:]

    # 计算MACD柱状图
    histogram = [dif[i] - dea[i] for i in range(min_len2)]

    return dif, dea, histogram


def detect_macd_golden_cross(dif, dea, recent_window=13):
    """
    检测MACD金叉
    返回金叉的位置和对应的收盘价索引（相对于DIF/DEA序列）
    """
    if dif is None or dea is None or len(dif) < 2 or len(dea) < 2:
        return []

    # 只检查最近窗口内的数据
    start_idx = max(0, len(dif) - recent_window)
    golden_crosses = []

    for i in range(start_idx + 1, len(dif)):
        # 金叉条件：DIF上穿DEA
        if dif[i - 1] <= dea[i - 1] and dif[i] > dea[i]:
            golden_crosses.append(i)

    return golden_crosses


def detect_macd_dead_cross(dif, dea, recent_window=13):
    """
    检测MACD死叉
    返回死叉的位置和对应的收盘价索引（相对于DIF/DEA序列）
    """
    if dif is None or dea is None or len(dif) < 2 or len(dea) < 2:
        return []

    # 只检查最近窗口内的数据
    start_idx = max(0, len(dif) - recent_window)
    dead_crosses = []

    for i in range(start_idx + 1, len(dif)):
        # 死叉条件：DIF下穿DEA
        if dif[i - 1] >= dea[i - 1] and dif[i] < dea[i]:
            dead_crosses.append(i)

    return dead_crosses


# ========== 音频处理 ==========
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


# ========== 交易对 & OHLCV ==========
@st.cache_data(ttl=900)  # 改为15分钟刷新
def get_valid_symbols(api_key, api_secret, top_n=300):
    try:
        exchange = ccxt.gateio({'apiKey': api_key, 'secret': api_secret, 'enableRateLimit': True})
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
                exchange.fetch_ohlcv(s, '1m', limit=2)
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
            if attempt == 2:  # 最后一次尝试也失败
                add_api_fail_log('fetch_ohlcv', f"{symbol}_{timeframe}", str(e))
    failed_symbols.add(symbol)
    return None


# ========== 新逻辑：MA34 波峰/波谷 ==========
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


def detect_ma34_peak_long_signals(data, symbol, timeframe):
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

    peaks = find_ma34_valid_peaks(ma34_win, left_right=CONFIG['peak_lr'])
    if not peaks:
        return []

    min_peak_val = min([p[1] for p in peaks])
    min_peak_idx = [p[0] for p in peaks if p[1] == min_peak_val][0]
    min_peak_time = datetime.fromtimestamp(int(ts_win[min_peak_idx]) / 1000, tz=beijing_tz)
    min_ma170 = min(ma170_win)

    # 计算涨幅百分比
    increase_percent = ((min_ma170 - min_peak_val) / min_peak_val) * 100 if min_peak_val > 0 else 0

    # 获取当前时间框架的阈值
    threshold = CONFIG['thresholds_long'].get(timeframe, THRESHOLD_DEFAULTS_LONG[timeframe])

    # 获取价格偏离阈值
    price_deviation_threshold = CONFIG['price_deviation_thresholds'].get(timeframe, PRICE_DEVIATION_DEFAULTS[timeframe])

    # 计算价格偏离百分比
    current_price = closes[-1]
    price_deviation_percent = ((current_price - min_peak_val) / min_peak_val) * 100 if min_peak_val > 0 else 0

    # 修改：使用MACD金叉作为回踩条件
    new_condition_met = False
    macd_golden_cross_price = None
    macd_golden_cross_time = None

    # 计算MACD
    dif, dea, histogram = calculate_macd(
        closes,
        CONFIG['macd_fast'],
        CONFIG['macd_slow'],
        CONFIG['macd_signal']
    )

    if dif is not None and dea is not None:
        # 计算MACD序列相对于原始closes的偏移量
        offset = CONFIG['macd_slow'] + CONFIG['macd_signal'] - 2  # 例如26+9-2=33

        # 检测MACD金叉（返回相对于DIF的相对索引）
        golden_crosses = detect_macd_golden_cross(dif, dea, CONFIG['new_condition_window'])

        for cross_idx in golden_crosses:
            original_idx = offset + cross_idx
            if original_idx >= len(closes):  # 防止越界
                continue

            # 获取金叉对应的收盘价和时间戳（使用原始索引）
            cross_close_price = closes[original_idx]
            cross_timestamp = timestamps[original_idx]
            cross_time = datetime.fromtimestamp(int(cross_timestamp) / 1000, tz=beijing_tz)

            # 检查条件：金叉对应K线收盘价 >= MA34最小波峰
            if cross_close_price >= min_peak_val:
                # 计算回踩涨幅百分比
                trough_increase_percent = ((cross_close_price - min_peak_val) / min_peak_val) * 100 if min_peak_val > 0 else 0

                # 获取回踩阈值
                new_condition_threshold = CONFIG['new_condition_thresholds'].get(timeframe,
                                                                                 NEW_CONDITION_THRESHOLD_DEFAULTS[
                                                                                     timeframe])

                # 检查是否满足回踩条件
                if trough_increase_percent <= new_condition_threshold:
                    new_condition_met = True
                    macd_golden_cross_price = cross_close_price
                    macd_golden_cross_time = cross_time
                    break

    # 检查是否满足所有阈值条件，并增加最新价格>=min_peak_ma34的条件
    if (min_peak_val <= min_ma170 and
            increase_percent <= threshold and
            current_price >= min_peak_val and  # 新增条件：最新价格>=min_peak_ma34
            price_deviation_percent <= price_deviation_threshold and  # 新增价格偏离阈值条件
            new_condition_met):  # 新增条件检查
        signal = {
            'symbol': symbol,
            'timeframe': timeframe,
            'signal_type': 'MA34有效波峰 ≤ MA170最低值 (多头)',
            'cross_time': min_peak_time,
            'cross_index': min_peak_idx,
            'current_price': float(current_price),
            'ma34_min_peak': float(min_peak_val),
            'ma170_min': float(min_ma170),
            'increase_percent': float(increase_percent),
            'detect_time': datetime.now(beijing_tz),
            'direction': 'long',
            'macd_golden_cross_price': float(macd_golden_cross_price) if macd_golden_cross_price else None,
            'macd_golden_cross_time': macd_golden_cross_time  # 新增：MACD金叉时间
        }
        return [signal]
    return []


def detect_ma34_peak_short_signals(data, symbol, timeframe):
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

    troughs = find_ma34_valid_troughs(ma34_win, left_right=CONFIG['peak_lr'])
    if not troughs:
        return []

    max_trough_val = max([p[1] for p in troughs])
    max_trough_idx = [p[0] for p in troughs if p[1] == max_trough_val][0]
    max_trough_time = datetime.fromtimestamp(int(ts_win[max_trough_idx]) / 1000, tz=beijing_tz)
    max_ma170 = max(ma170_win)

    # 计算跌幅百分比
    decrease_percent = ((max_trough_val - max_ma170) / max_ma170) * 100 if max_ma170 > 0 else 0

    # 获取当前时间框架的阈值
    threshold = CONFIG['thresholds_short'].get(timeframe, THRESHOLD_DEFAULTS_SHORT[timeframe])

    # 获取价格偏离阈值
    price_deviation_threshold = CONFIG['price_deviation_thresholds'].get(timeframe,
                                                                         PRICE_DEVIATION_DEFAULTS[timeframe])

    # 计算价格偏离百分比
    current_price = closes[-1]
    price_deviation_percent = ((max_trough_val - current_price) / max_trough_val) * 100 if max_trough_val > 0 else 0

    # 修改：使用MACD死叉作为回踩条件
    new_condition_met = False
    macd_dead_cross_price = None
    macd_dead_cross_time = None

    # 计算MACD
    dif, dea, histogram = calculate_macd(
        closes,
        CONFIG['macd_fast'],
        CONFIG['macd_slow'],
        CONFIG['macd_signal']
    )

    if dif is not None and dea is not None:
        # 计算MACD序列相对于原始closes的偏移量
        offset = CONFIG['macd_slow'] + CONFIG['macd_signal'] - 2  # 例如26+9-2=33

        # 检测MACD死叉（返回相对于DIF的相对索引）
        dead_crosses = detect_macd_dead_cross(dif, dea, CONFIG['new_condition_window'])

        for cross_idx in dead_crosses:
            original_idx = offset + cross_idx
            if original_idx >= len(closes):  # 防止越界
                continue

            # 获取死叉对应的收盘价和时间戳（使用原始索引）
            cross_close_price = closes[original_idx]
            cross_timestamp = timestamps[original_idx]
            cross_time = datetime.fromtimestamp(int(cross_timestamp) / 1000, tz=beijing_tz)

            # 检查条件：死叉对应K线收盘价 <= MA34最大波谷
            if cross_close_price <= max_trough_val:
                # 计算回踩涨幅百分比
                peak_increase_percent = ((max_trough_val - cross_close_price) / cross_close_price) * 100 if cross_close_price > 0 else 0

                # 获取回踩阈值
                new_condition_threshold = CONFIG['new_condition_thresholds'].get(timeframe,
                                                                                 NEW_CONDITION_THRESHOLD_DEFAULTS[
                                                                                     timeframe])
                # 检查是否满足回踩条件
                if peak_increase_percent <= new_condition_threshold:
                    new_condition_met = True
                    macd_dead_cross_price = cross_close_price
                    macd_dead_cross_time = cross_time
                    break

    # 检查是否满足所有阈值条件，并增加最新价格<=max_trough_ma34的条件
    if (max_trough_val >= max_ma170 and
            decrease_percent <= threshold and
            current_price <= max_trough_val and  # 新增条件：最新价格<=max_trough_ma34
            price_deviation_percent <= price_deviation_threshold and  # 新增价格偏离阈值条件
            new_condition_met):  # 新增条件检查
        signal = {
            'symbol': symbol,
            'timeframe': timeframe,
            'signal_type': 'MA34有效波谷 ≥ MA170最高值 (空头)',
            'cross_time': max_trough_time,
            'cross_index': max_trough_idx,
            'current_price': float(current_price),
            'ma34_max_trough': float(max_trough_val),
            'ma170_max': float(max_ma170),
            'decrease_percent': float(decrease_percent),
            'detect_time': datetime.now(beijing_tz),
            'direction': 'short',
            'macd_dead_cross_price': float(macd_dead_cross_price) if macd_dead_cross_price else None,
            'macd_dead_cross_time': macd_dead_cross_time  # 新增：MACD死叉时间
        }
        return [signal]
    return []


def process_data_all(ohlcvs, symbol=None, timeframe=None):
    if not ohlcvs or len(ohlcvs) < CONFIG['peak_window']:
        return None
    try:
        timestamps = np.array([x[0] for x in ohlcvs], dtype=np.int64)
        closes = np.array([float(x[4]) for x in ohlcvs], dtype=np.float64)

        # 尝试使用增量计算结果
        if symbol and timeframe:
            cache_key = (symbol, timeframe)
            if cache_key in incremental_ma_cache:
                ma_data = incremental_ma_cache[cache_key]
                ma34_val = ma_data['ma34'].get()
                ma170_val = ma_data['ma170'].get()

                # 创建完整长度的数组（前面用NaN填充）
                ma34 = np.full(len(closes), np.nan)
                ma170 = np.full(len(closes), np.nan)

                # 只有最后的值是有效的
                if not np.isnan(ma34_val):
                    ma34[-1] = ma34_val
                if not np.isnan(ma170_val):
                    ma170[-1] = ma170_val

                return {
                    'timestamps': timestamps,
                    'closes': closes,
                    'ma34': ma34,
                    'ma170': ma170
                }

        # 后备：全量计算
        ma34 = np.convolve(closes, np.ones(34) / 34, mode='valid')
        ma170 = np.convolve(closes, np.ones(170) / 170, mode='valid')

        min_len = min(len(ma34), len(ma170))
        ma34 = ma34[-min_len:]
        ma170 = ma170[-min_len:]
        closes = closes[-min_len:]
        timestamps = timestamps[-min_len:]

        return {
            'timestamps': timestamps,
            'closes': closes,
            'ma34': ma34,
            'ma170': ma170
        }
    except ValueError:
        return None


# ========== 渲染 ==========
def render_ma34_signal(tf, signal):
    if signal['direction'] == 'long':
        direction_color = "#D4AF37"  # 金色
        background_gradient = "linear-gradient(145deg, #f8f0e0, #f5e7c8)"
        border_color = "#D4AF37"
        text_color = "#8B4513"

        cross_time = signal['cross_time']
        current_price = signal['current_price']
        min_peak_val = signal['ma34_min_peak']
        min_ma170 = signal['ma170_min']
        increase_percent = signal['increase_percent']
        macd_golden_cross_price = signal.get('macd_golden_cross_price')
        macd_golden_cross_time = signal.get('macd_golden_cross_time')

        symbol_simple = simplify_symbol(signal['symbol'])
        symbol_link = generate_symbol_link(signal['symbol'])

        content = (
            f"<div style='margin-bottom: 8px; padding: 8px; border-radius: 6px; "
            f"background: {background_gradient}; box-shadow: 0 1px 4px rgba(0,0,0,0.1); "
            f"border: 1px solid {border_color};'>"
            f"<div style='display: flex; justify-content: space-between; align-items: center; margin-bottom: 4px;'>"
            f"<a href='{symbol_link}' target='_blank' style='text-decoration: none; color: {text_color}; font-weight: bold; font-size: 13px;'>"
            f"📈{symbol_simple} [{tf.upper()}]</a>"
            f"<span style='background-color: {direction_color}; color: white; padding: 2px 6px; border-radius: 3px; font-size: 10px;'>"
            f"多头</span>"
            f"</div>"
            f"<div style='display: grid; grid-template-columns: repeat(2, 1fr); gap: 4px; font-size: 12px;'>"
            f"<div><span style='color: {text_color};'>MA34峰:</span> <span style='font-weight: bold;'>{min_peak_val:.9f}</span></div>"
            f"<div><span style='color: {text_color};'>MA170低:</span> <span style='font-weight: bold;'>{min_ma170:.9f}</span></div>"
            f"<div><span style='color: {text_color};'>现价:</span> <span style='font-weight: bold;'>{current_price:.9f}</span></div>"
            f"<div><span style='color: {text_color};'>涨幅:</span> <span style='font-weight: bold; color: {direction_color};'>{increase_percent:.2f}%</span></div>"
        )

        if macd_golden_cross_price and macd_golden_cross_time:
            content += f"<div><span style='color: {text_color};'>MACD金叉价:</span> <span style='font-weight: bold; color: {direction_color};'>{macd_golden_cross_price:.9f}</span></div>"
            content += f"<div><span style='color: {text_color};'>MACD金叉时间:</span> <span style='font-weight: bold; color: {direction_color};'>{macd_golden_cross_time.strftime('%m-%d %H:%M')}</span></div>"

        content += (
            f"<div><span style='color: {text_color};'>时间:</span> <span style='font-weight: bold;'>{cross_time.strftime('%m-%d %H:%M')}</span></div>"
            f"<div><span style='color: {text_color};'>检测:</span> <span style='font-weight: bold;'>{signal['detect_time'].strftime('%m-%d %H:%M')}</span></div>"
            f"</div>"
            f"</div>"
        )
    else:  # short signal
        direction_color = "#8B0000"  # 暗红色
        background_gradient = "linear-gradient(145deg, #f8e0e0, #f5c8c8)"
        border_color = "#8B0000"
        text_color = "#8B0000"

        cross_time = signal['cross_time']
        current_price = signal['current_price']
        max_trough_val = signal['ma34_max_trough']
        max_ma170 = signal['ma170_max']
        decrease_percent = signal['decrease_percent']
        macd_dead_cross_price = signal.get('macd_dead_cross_price')
        macd_dead_cross_time = signal.get('macd_dead_cross_time')

        symbol_simple = simplify_symbol(signal['symbol'])
        symbol_link = generate_symbol_link(signal['symbol'])

        content = (
            f"<div style='margin-bottom: 8px; padding: 8px; border-radius: 6px; "
            f"background: {background_gradient}; box-shadow: 0 1px 4px rgba(0,0,0,0.1); "
            f"border: 1px solid {border_color};'>"
            f"<div style='display: flex; justify-content: space-between; align-items: center; margin-bottom: 4px;'>"
            f"<a href='{symbol_link}' target='_blank' style='text-decoration: none; color: {text_color}; font-weight: bold; font-size: 13px;'>"
            f"📉 {symbol_simple} [{tf.upper()}]</a>"
            f"<span style='background-color: {direction_color}; color: white; padding: 2px 6px; border-radius: 3px; font-size: 10px;'>"
            f"空头</span>"
            f"</div>"
            f"<div style='display: grid; grid-template-columns: repeat(2, 1fr); gap: 4px; font-size: 12px;'>"
            f"<div><span style='color: {text_color};'>MA34谷:</span> <span style='font-weight: bold;'>{max_trough_val:.9f}</span></div>"
            f"<div><span style='color: {text_color};'>MA170高:</span> <span style='font-weight: bold;'>{max_ma170:.9f}</span></div>"
            f"<div><span style='color: {text_color};'>现价:</span> <span style='font-weight: bold;'>{current_price:.9f}</span></div>"
            f"<div><span style='color: {text_color};'>跌幅:</span> <span style='font-weight: bold; color: {direction_color};'>{decrease_percent:.2f}%</span></div>"
        )

        if macd_dead_cross_price and macd_dead_cross_time:
            content += f"<div><span style='color: {text_color};'>MACD死叉价:</span> <span style='font-weight: bold; color: {direction_color};'>{macd_dead_cross_price:.9f}</span></div>"
            content += f"<div><span style='color: {text_color};'>MACD死叉时间:</span> <span style='font-weight: bold; color: {direction_color};'>{macd_dead_cross_time.strftime('%m-%d %H:%M')}</span></div>"

        content += (
            f"<div><span style='color: {text_color};'>时间:</span> <span style='font-weight: bold;'>{cross_time.strftime('%m-%d %H:%M')}</span></div>"
            f"<div><span style='color: {text_color};'>检测:</span> <span style='font-weight: bold;'>{signal['detect_time'].strftime('%m-%d %H:%M')}</span></div>"
            f"</div>"
            f"</div>"
        )
    st.markdown(content, unsafe_allow_html=True)


# ========== 右侧固定展示栏 ==========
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
        entry['macd_golden_cross_price'] = signal.get('macd_golden_cross_price')
        entry['macd_golden_cross_time'] = signal.get('macd_golden_cross_time')
    else:
        entry['ma34_max_trough'] = signal.get('ma34_max_trough')
        entry['ma170_max'] = signal.get('ma170_max')
        entry['decrease_percent'] = signal.get('decrease_percent')
        entry['macd_dead_cross_price'] = signal.get('macd_dead_cross_price')
        entry['macd_dead_cross_time'] = signal.get('macd_dead_cross_time')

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
            /* 自定义滚动条样式 */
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
        if st.session_state.right_panel_placeholder is None:
            st.session_state.right_panel_placeholder = st.empty()
        st.session_state.right_panel_placeholder.markdown(html_panel, unsafe_allow_html=True)
        return

    lines = []
    for s in items:
        dt_str = s['detect_dt'].strftime('%m-%d %H:%M')
        symbol_link = generate_symbol_link(s['symbol'])
        symbol_simple = simplify_symbol(s['symbol'])
        direction_class = s['direction']
        direction_text = "多头" if s['direction'] == 'long' else "空头"

        if s['direction'] == 'long':
            line = (
                f"<div class='item long'>"
                f"<div class='symbol long'>"
                f"<a href='{symbol_link}' target='_blank' style='color: #8B4513;'>📈 {symbol_simple}</a> "
                f"<span class='timeframe'>{s['timeframe'].upper()}</span>"
                f"<span class='direction-tag long'>{direction_text}</span></div>"
                f"<div>MA34峰: <span style='color:#D4AF37;'>{s['ma34_min_peak']:.9f}</span> | MA170低: <span style='color:#D4AF37;'>{s['ma170_min']:.9f}</span></div>"
                f"<div>涨幅: <span class='increase'>{s['increase_percent']:.2f}%</span></div>"
            )

            if s.get('macd_golden_cross_price') and s.get('macd_golden_cross_time'):
                golden_cross_time_str = s['macd_golden_cross_time'].strftime('%m-%d %H:%M')
                line += f"<div>MACD金叉价: <span style='color:#D4AF37;'>{s['macd_golden_cross_price']:.9f}</span></div>"
                line += f"<div>MACD金叉时间: <span style='color:#D4AF37;'>{golden_cross_time_str}</span></div>"

            line += (
                f"<div>现价: <span style='color:#D4AF37;'>{s['current_price']:.9f}</span></div>"
                f"<div class='time'>检测时间: {dt_str}</div>"
                f"</div>"
            )
        else:
            line = (
                f"<div class='item short'>"
                f"<div class='symbol short'>"
                f"<a href='{symbol_link}' target='_blank' style='color: #8B0000;'>📉 {symbol_simple}</a> "
                f"<span class='timeframe'>{s['timeframe'].upper()}</span>"
                f"<span class='direction-tag short'>{direction_text}</span></div>"
                f"<div>MA34谷: <span style='color:#8B0000;'>{s['ma34_max_trough']:.9f}</span> | MA170高: <span style='color:#8B0000;'>{s['ma170_max']:.9f}</span></div>"
                f"<div>跌幅: <span class='decrease'>{s['decrease_percent']:.2f}%</span></div>"
            )

            if s.get('macd_dead_cross_price') and s.get('macd_dead_cross_time'):
                dead_cross_time_str = s['macd_dead_cross_time'].strftime('%m-%d %H:%M')
                line += f"<div>MACD死叉价: <span style='color:#8B0000;'>{s['macd_dead_cross_price']:.9f}</span></div>"
                line += f"<div>MACD死叉时间: <span style='color:#8B0000;'>{dead_cross_time_str}</span></div>"

            line += (
                f"<div>现价: <span style='color:#8B0000;'>{s['current_price']:.9f}</span></div>"
                f"<div class='time'>检测时间: {dt_str}</div>"
                f"</div>"
            )
        lines.append(line)

    html_panel = "<div id='latest-fixed-panel'><h3>最新信号</h3>" + "".join(lines) + "</div>"
    if st.session_state.right_panel_placeholder is None:
        st.session_state.right_panel_placeholder = st.empty()
    st.session_state.right_panel_placeholder.markdown(html_panel, unsafe_allow_html=True)


# ========== 突破信号悬浮窗口 ==========
def render_breakout_panel():
    """渲染突破信号悬浮窗口"""
    if not st.session_state.breakout_panel_css_injected:
        st.markdown("""
            <style>
            #breakout-fixed-panel {
                position: fixed;
                top: 80px;
                left: 12px;
                width: 386px;
                max-height: calc(100vh - 100px);
                overflow-y: auto;
                z-index: 1000;
                background: rgba(255, 248, 225, 0.95);
                border-radius: 8px;
                padding: 12px;
                box-shadow: 0 4px 12px rgba(0,0,0,0.15);
                border: 1px solid #D4AF37;
                font-family: 'Segoe UI', Tahoma, Geneva, Verdana, sans-serif;
            }
            #breakout-fixed-panel h3 {
                color: #8B4513;
                margin-top: 0;
                padding-bottom: 8px;
                border-bottom: 1px solid #D4AF37;
                font-weight: 600;
                text-align: center;
                font-size: 16px;
            }
            #breakout-fixed-panel .item {
                font-size: 12px;
                padding: 8px;
                margin: 6px 0;
                background: white;
                border-radius: 6px;
                box-shadow: 0 1px 3px rgba(0,0,0,0.05);
                transition: all 0.2s;
            }
            #breakout-fixed-panel .item.long {
                border-left: 3px solid #D4AF37;
                background: linear-gradient(to right, rgba(212, 175, 55, 0.1), rgba(212, 175, 55, 0.05));
            }
            #breakout-fixed-panel .item.short {
                border-left: 3px solid #8B0000;
                background: linear-gradient(to right, rgba(139, 0, 0, 0.1), rgba(139, 0, 0, 0.05));
            }
            #breakout-fixed-panel .item:hover {
                transform: translateY(-1px);
                box-shadow: 0 2px 6px rgba(0,0,0,0.1);
            }
            #breakout-fixed-panel .symbol {
                font-weight: bold;
                margin-bottom: 3px;
                font-size: 13px;
            }
            #breakout-fixed-panel .symbol.long {
                color: #8B4513;
            }
            #breakout-fixed-panel .symbol.short {
                color: #8B0000;
            }
            #breakout-fixed-panel .timeframe {
                background: #f5e7c8;
                color: #8B4513;
                padding: 1px 4px;
                border-radius: 3px;
                font-size: 10px;
                display: inline-block;
                margin-right: 4px;
            }
            #breakout-fixed-panel .amplitude {
                color: #D4AF37;
                font-weight: bold;
            }
            #breakout-fixed-panel .volume {
                color: #6A0DAD;
                font-weight: bold;
            }
            #breakout-fixed-panel .time {
                color: #8B4513;
                font-size: 10px;
                margin-top: 3px;
            }
            #breakout-fixed-panel a {
                text-decoration: none;
            }
            #breakout-fixed-panel a:hover {
                text-decoration: underline;
            }
            #breakout-fixed-panel .direction-tag {
                padding: 1px 6px;
                border-radius: 3px;
                font-size: 10px;
                font-weight: bold;
                margin-left: 4px;
            }
            #breakout-fixed-panel .direction-tag.long {
                background-color: #D4AF37;
                color: white;
            }
            #breakout-fixed-panel .direction-tag.short {
                background-color: #8B0000;
                color: white;
            }
            /* 自定义滚动条样式 */
            #breakout-fixed-panel::-webkit-scrollbar {
                width: 8px;
            }
            #breakout-fixed-panel::-webkit-scrollbar-track {
                background: #f5e7c8;
                border-radius: 4px;
            }
            #breakout-fixed-panel::-webkit-scrollbar-thumb {
                background: #D4AF37;
                border-radius: 4px;
            }
            #breakout-fixed-panel::-webkit-scrollbar-thumb:hover {
                background: #C5A028;
            }
            </style>
            """, unsafe_allow_html=True)
        st.session_state.breakout_panel_css_injected = True

    signals = sorted(st.session_state.breakout_signals,
                     key=lambda x: x.get('breakout_time', x['cross_time']),
                     reverse=True)

    if not signals:
        html_panel = "<div id='breakout-fixed-panel'><h3>突破信号</h3><div style='color:#8B4513; text-align:center; padding:20px;'>暂无突破信号</div></div>"
        if st.session_state.breakout_panel_placeholder is None:
            st.session_state.breakout_panel_placeholder = st.empty()
        st.session_state.breakout_panel_placeholder.markdown(html_panel, unsafe_allow_html=True)
        return

    lines = []
    for signal in signals:
        # 突破信息
        breakout_time = signal.get('breakout_time', signal['cross_time'])
        amplitude_multiplier = signal.get('amplitude_multiplier', 0)
        volume_multiplier = signal.get('volume_multiplier', 0)
        breakout_amplitude = signal.get('breakout_amplitude', 0)
        avg_amplitude = signal.get('avg_amplitude', 0)

        symbol_simple = simplify_symbol(signal['symbol'])
        symbol_link = generate_symbol_link(signal['symbol'])
        direction_class = signal['direction']
        direction_text = "多头突破" if signal['direction'] == 'long' else "空头突破"
        detect_time = signal['detect_time'].strftime('%m-%d %H:%M')
        breakout_time_str = breakout_time.strftime('%m-%d %H:%M')

        if signal['direction'] == 'long':
            line = (
                f"<div class='item long'>"
                f"<div class='symbol long'>"
                f"<a href='{symbol_link}' target='_blank' style='color: #8B4513;'>🚀 {symbol_simple}</a> "
                f"<span class='timeframe'>{signal['timeframe'].upper()}</span>"
                f"<span class='direction-tag long'>{direction_text}</span></div>"
                f"<div>突破时间: <span style='font-weight:bold;'>{breakout_time_str}</span></div>"
                f"<div>涨跌幅倍数: <span class='amplitude'>{amplitude_multiplier:.2f}x</span> | 成交量倍数: <span class='volume'>{volume_multiplier:.2f}x</span></div>"
                f"<div>突破幅度: <span style='font-weight:bold;'>{breakout_amplitude:.9f}</span></div>"
                f"<div>平均幅度: <span style='font-weight:bold;'>{avg_amplitude:.9f}</span></div>"
                f"<div class='time'>检测时间: {detect_time}</div>"
                f"</div>"
            )
        else:
            line = (
                f"<div class='item short'>"
                f"<div class='symbol short'>"
                f"<a href='{symbol_link}' target='_blank' style='color: #8B0000;'>🚀 {symbol_simple}</a> "
                f"<span class='timeframe'>{signal['timeframe'].upper()}</span>"
                f"<span class='direction-tag short'>{direction_text}</span></div>"
                f"<div>突破时间: <span style='font-weight:bold;'>{breakout_time_str}</span></div>"
                f"<div>涨跌幅倍数: <span class='amplitude'>{amplitude_multiplier:.2f}x</span> | 成交量倍数: <span class='volume'>{volume_multiplier:.2f}x</span></div>"
                f"<div>突破幅度: <span style='font-weight:bold;'>{breakout_amplitude:.9f}</span></div>"
                f"<div>平均幅度: <span style='font-weight:bold;'>{avg_amplitude:.9f}</span></div>"
                f"<div class='time'>检测时间: {detect_time}</div>"
                f"</div>"
            )
        lines.append(line)

    html_panel = "<div id='breakout-fixed-panel'><h3>突破信号</h3>" + "".join(lines) + "</div>"
    if st.session_state.breakout_panel_placeholder is None:
        st.session_state.breakout_panel_placeholder = st.empty()
    st.session_state.breakout_panel_placeholder.markdown(html_panel, unsafe_allow_html=True)


# ========== API调用日志窗口 ==========
def render_api_logs():
    """渲染API调用失败日志窗口"""
    # 确保api_fail_logs存在
    if 'api_fail_logs' not in st.session_state:
        st.session_state.api_fail_logs = deque(maxlen=50)

    # 初始化API日志区域（仅一次）
    if not st.session_state.api_log_initialized:
        st.sidebar.markdown("---")
        st.sidebar.subheader("API调用失败日志")
        st.session_state.api_log_placeholder = st.sidebar.empty()
        st.session_state.api_log_initialized = True

    # 更新日志内容
    if not st.session_state.api_fail_logs:
        with st.session_state.api_log_placeholder.container():
            st.caption("暂无API调用失败记录")
        return

    # 创建日志内容
    log_content = ""
    for log in reversed(list(st.session_state.api_fail_logs)):
        timestamp_str = log['timestamp'].strftime('%m-%d %H:%M')
        log_content += f"**{timestamp_str}** - {log['api_type']} - {log['symbol']}: `{log['error']}`  \n"

    # 更新日志占位符
    with st.session_state.api_log_placeholder.container():
        st.markdown(log_content, unsafe_allow_html=True)


# ========== 连接状态检查窗口 ==========
def render_connection_status():
    st.sidebar.subheader('WebSocket连接状态')

    # 连接状态
    status_color = "🟢🟢🟢🟢🟢🟢🟢🟢🟢" if st.session_state.ws_connected else "🔴🔴🔴🔴"
    st.sidebar.markdown(f"**连接状态:** {status_color} {st.session_state.ws_connection_status}")

    # 最后ping/pong时间
    if st.session_state.ws_last_ping_time > 0:
        last_ping = datetime.fromtimestamp(st.session_state.ws_last_ping_time).strftime('%H:%M:%S')
        st.sidebar.markdown(f"**最后Ping:** {last_ping}")

    if st.session_state.ws_last_pong_time > 0:
        last_pong = datetime.fromtimestamp(st.session_state.ws_last_pong_time).strftime('%H:%M:%S')
        st.sidebar.markdown(f"**最后Pong:** {last_pong}")

    # ping/pong计数
    st.sidebar.markdown(f"**Ping计数:** {st.session_state.ws_ping_count}")
    st.sidebar.markdown(f"**Pong计数:** {st.session_state.ws_pong_count}")

    # 重连信息
    if st.session_state.ws_reconnect_count > 0:
        st.sidebar.markdown(
            f"**重连次数:** {st.session_state.ws_reconnect_count}/{st.session_state.ws_max_reconnect}")

    # 手动测试连接按钮
    if st.sidebar.button('测试连接', key="test_connection"):
        if st.session_state.ws_client and st.session_state.ws_connected:
            try:
                # 发送测试ping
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


# ========== 监控 ==========
def process_symbol_timeframe(exchange, symbol, timeframe, failed_symbols):
    out_signals = []
    try:
        ohlcvs = get_cached_ohlcv(exchange, symbol, timeframe, failed_symbols)
        if ohlcvs is None:
            return symbol, out_signals
        data = process_data_all(ohlcvs, symbol, timeframe)

        # 检测多头信号
        long_signals = detect_ma34_peak_long_signals(data, symbol, timeframe)
        for s in long_signals:
            out_signals.append(s)

        # 检测空头信号
        short_signals = detect_ma34_peak_short_signals(data, symbol, timeframe)
        for s in short_signals:
            out_signals.append(s)

        return symbol, out_signals
    except Exception as e:
        add_api_fail_log('process_symbol', f"{symbol}_{timeframe}", str(e))
        return symbol, out_signals


def build_tabs():
    # 确保 result_containers 存在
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


def monitor_symbols(api_key, api_secret):
    exchange = ccxt.gateio({'apiKey': api_key, 'secret': api_secret, 'enableRateLimit': True, 'timeout': 30000})
    build_tabs()

    # 初始化WebSocket客户端
    if CONFIG.get('ws_enabled', True) and st.session_state.symbols_to_monitor:
        try:
            st.session_state.ws_client = GateIOWebSocketClient(
                api_key,
                api_secret,
                st.session_state.symbols_to_monitor,
                list(TIMEFRAMES.keys()),
                handle_ws_message
            )
            st.session_state.ws_client.connect()
            # 等待连接建立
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
            start_time = time.time()
            st.session_state.detection_round += 1

            # 检查是否需要刷新监控标的列表（每15分钟）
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

            # 如果WebSocket未连接，尝试重新连接
            if CONFIG.get('ws_enabled', True) and not st.session_state.ws_connected:
                if (st.session_state.ws_client and
                        st.session_state.ws_client.reconnect_count < st.session_state.ws_client.max_reconnect):
                    logging.info("尝试重新连接WebSocket")
                    try:
                        st.session_state.ws_client.connect()
                        time.sleep(3)  # 等待连接建立
                    except Exception as e:
                        logging.error(f"WebSocket重连失败: {e}")

            # 如果WebSocket已连接，使用更短的轮询间隔
            if st.session_state.ws_connected:
                sleep_time = 5
            else:
                sleep_time = 13

            failed_copy = st.session_state.failed_symbols.copy()
            futures = []

            # 差异化轮询：不同时间框架使用不同频率
            for s in symbols:
                for tf in TIMEFRAMES:
                    # 检查是否应该处理这个时间框架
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

                        # 将信号添加到数据库（1m级别的不添加）
                        if tf != '1m':
                            add_signal_to_db(sig)

                if play_sound and CONFIG.get('play_sound', True):
                    play_alert_sound()

            # 检测突破信号
            detect_breakout_signals()

            # 渲染突破信号悬浮窗口
            render_breakout_panel()

            # 渲染API调用日志
            render_api_logs()

            # 更新状态显示
            ws_status = "🟢🟢🟢🟢🟢🟢🟢🟢🟢 已连接" if st.session_state.ws_connected else "🔴🔴🔴🔴 未连接"
            reconnect_info = f"重连: {st.session_state.ws_reconnect_count}/{st.session_state.ws_max_reconnect}" if st.session_state.ws_client else "未初始化"
            signals_in_db = len(st.session_state.all_signals_db)
            breakout_signals_count = len(st.session_state.breakout_signals)

            stats.markdown(
                f"轮次: {st.session_state.detection_round} | 新信号: {dict(new_signals)} | "
                f"失败: {len(st.session_state.failed_symbols)} | 信号库: {signals_in_db} | 突破: {breakout_signals_count} | WS: {ws_status} | {reconnect_info}")

            elapsed = time.time() - start_time
            sleep_time = max(sleep_time - elapsed, 1)
            time.sleep(sleep_time)


# ========== 入口 ==========
def main():
    # 应用全局样式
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

    /* 调整主内容区域宽度，为左右侧栏留出空间 */
    .main .block-container {
        padding-right: 400px;
        padding-left: 400px;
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

    st.markdown('<h1 class="title">华尔街金融量化监控系统</h1>', unsafe_allow_html=True)
    st.caption("专业量化策略监控 | 多头与空头双向信号检测 | 突破信号识别", unsafe_allow_html=True)

    st.sidebar.header('运行参数')
    st.sidebar.subheader('监控设置')
    CONFIG['max_workers'] = st.sidebar.number_input('并发线程数', 1, 12, 4, 1)
    CONFIG['play_sound'] = st.sidebar.checkbox('新信号播放声音', True)
    CONFIG['top_n_symbols'] = st.sidebar.selectbox('按交易额获取交易对数量', [50, 100, 300, 200, 150, 500],
                                                   index=4)
    CONFIG['ws_enabled'] = st.sidebar.checkbox('启用WebSocket实时数据', True)

    # 参数设置
    st.sidebar.subheader('策略参数')
    CONFIG['peak_window'] = st.sidebar.number_input('最新K线窗口数', min_value=50, max_value=1000, value=168,
                                                    step=5)
    CONFIG['peak_lr'] = st.sidebar.number_input('MA34波峰/波谷前后K线数', min_value=3, max_value=30, value=13,
                                                step=1)

    # 添加回踩波峰波谷检测窗口设置
    CONFIG['peak_lr_recent'] = st.sidebar.number_input(
        '回踩波峰波谷检测窗口',
        min_value=1,
        max_value=50,
        value=NEW_CONDITION_PEAK_LR_DEFAULTS,
        step=1,
        help="用于回踩检测的波峰波谷前后K线数量"
    )

    # 添加MACD参数设置
    st.sidebar.subheader('MACD参数设置')
    CONFIG['macd_fast'] = st.sidebar.number_input(
        'MACD快线周期',
        min_value=5,
        max_value=50,
        value=MACD_FAST_DEFAULT,
        step=1,
        help="MACD快线EMA周期"
    )

    CONFIG['macd_slow'] = st.sidebar.number_input(
        'MACD慢线周期',
        min_value=10,
        max_value=100,
        value=MACD_SLOW_DEFAULT,
        step=1,
        help="MACD慢线EMA周期"
    )

    CONFIG['macd_signal'] = st.sidebar.number_input(
        'MACD信号线周期',
        min_value=5,
        max_value=50,
        value=MACD_SIGNAL_DEFAULT,
        step=1,
        help="MACD信号线EMA周期"
    )

    # 添加回踩参数设置
    st.sidebar.subheader('回踩参数设置')
    CONFIG['new_condition_window'] = st.sidebar.number_input(
        '回踩时间窗口（K线数量）',
        min_value=5,
        max_value=50,
        value=NEW_CONDITION_WINDOW_DEFAULTS,
        step=1,
        help="在最新的多少根K线内检查MACD金叉/死叉"
    )

    st.sidebar.subheader('回踩阈值设置 (%)macd金叉/死叉收盘价与ma34极值')
    for tf in TIMEFRAMES:
        default_val = NEW_CONDITION_THRESHOLD_DEFAULTS[tf]
        CONFIG['new_condition_thresholds'][tf] = st.sidebar.number_input(
            f'{tf.upper()}回踩阈值',
            min_value=0.01,
            max_value=50.0,
            value=default_val,
            step=0.01,
            format="%.2f",
            key=f"new_cond_{tf}"
        )

    # 添加阈值设置 - 多头和空头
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

    # 添加价格偏离阈值设置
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

    # 添加突破信号参数设置
    st.sidebar.subheader('突破信号参数设置')
    CONFIG['breakout_amplitude_multiplier'] = st.sidebar.number_input(
        '突破K线涨跌幅倍数',
        min_value=1.0,
        max_value=10.0,
        value=BREAKOUT_AMPLITUDE_MULTIPLIER_DEFAULT,
        step=0.1,
        help="突破K线涨跌幅相对于平均涨跌幅的倍数"
    )

    CONFIG['breakout_volume_multiplier'] = st.sidebar.number_input(
        '突破K线成交量倍数',
        min_value=1.0,
        max_value=10.0,
        value=BREAKOUT_VOLUME_MULTIPLIER_DEFAULT,
        step=0.1,
        help="突破K线成交量相对于平均成交量的倍数"
    )

    CONFIG['breakout_recent_kline_count'] = st.sidebar.number_input(
        '参考K线数量',
        min_value=10,
        max_value=100,
        value=BREAKOUT_RECENT_KLINE_COUNT_DEFAULT,
        step=1,
        help="用于计算平均涨跌幅和成交量的K线数量"
    )

    CONFIG['breakout_time_window'] = st.sidebar.number_input(
        '突破检测时间窗口',
        min_value=1,
        max_value=10,
        value=BREAKOUT_TIME_WINDOW_DEFAULT,
        step=1,
        help="检查最新多少根K线是否有突破"
    )

    # 添加连接状态窗口
    render_connection_status()

    st.sidebar.subheader('API & 控制')
    api_key = st.sidebar.text_input('Gate.io API Key', value=API_KEY)
    api_secret = st.sidebar.text_input('Gate.io API Secret', value=API_SECRET, type='password')
    start_btn = st.sidebar.button('开始监控', key="start_monitor")

    if start_btn:
        if not api_key or not api_secret:
            st.sidebar.error('请填写 API Key/Secret')
            return
        with st.spinner('正在加载交易对数据...'):
            st.session_state.symbols_to_monitor = get_valid_symbols(api_key, api_secret,
                                                                    CONFIG['top_n_symbols'])
            st.session_state.last_symbols_refresh = time.time()  # 设置初始刷新时间

            # 初始化最后处理时间
            for symbol in st.session_state.symbols_to_monitor:
                for tf in TIMEFRAMES:
                    st.session_state.last_processed[symbol][tf] = 0

            # 展示监控标的
            st.sidebar.subheader(f"监控标的 ({len(st.session_state.symbols_to_monitor)}个)")
            symbols_container = st.sidebar.container(height=300)
            symbols_container.write(
                ", ".join([simplify_symbol(s) for s in st.session_state.symbols_to_monitor]))
        monitor_symbols(api_key, api_secret)
    else:
        st.info('配置完成后点击侧栏的【开始监控】按钮以启动检测。')


if __name__ == '__main__':
    main()