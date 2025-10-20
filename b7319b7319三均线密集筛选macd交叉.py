# binance_integrated_app.py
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
import threading
import os
import html
import traceback
import websocket
import json
import hmac
import urllib.parse

# ========== 基础配置 ==========
logging.basicConfig(level=logging.INFO, format='%(asctime)s - %(levelname)s - %(message)s')

# 币安API配置
API_KEY = "qhfC66SBLp7dBOlZe5B5sjdwhWMqnZhJD8kiJinvzcKdDPofBSUuzkKB4RdVAAay"
API_SECRET = "3OznHbgXopVRpUiS1sFku8yzHzhRPZauy4JxOm0BIkbGdP8uCRSNzBrZYpjfy4J8"

beijing_tz = pytz.timezone('Asia/Shanghai')

# 时间框架配置
TIMEFRAMES = {
    '1m': {'interval': '1m', 'max_bars': 1000, 'cache_ttl': 3},
    '5m': {'interval': '5m', 'max_bars': 1000, 'cache_ttl': 18},
    '30m': {'interval': '30m', 'max_bars': 1000, 'cache_ttl': 180},
}

# 使用更简洁的策略名称
STRATEGIES = {'cluster_long': '密多', 'cluster_short': '密空', 'filtered_long': '筛选多头',
              'filtered_short': '筛选空头'}

# 可由侧栏覆盖的运行配置
CONFIG = {
    'density_threshold_pct_by_tf': {'1m': 0.13, '5m': 0.31, '30m': 1.68},  # 每个时间级别的密集阈值
    'cluster_recent_bars': 168,  # 最近判定窗口（X）- 修改为168
    'cluster_check_window': 315,  # 检查窗口（Y）
    'fetch_limit': 1000,
    'max_workers': 3,
    'play_sound': True,
    'top_n_symbols': 300,  # 默认交易对数量
    'ws_enabled': True,
    'polling_intervals': {
        '1m': 15,
        '5m': 30,
        '30m': 60
    },
    # 新增筛选条件参数
    'ma34_turn_window': 13,  # MA34转折检测窗口
    'ma34_min_bars_before': 9,  # MA34转折前最小K线数
    'ma34_min_bars_after': 1,  # MA34转折后最小K线数
    'cross_lookback_window': 168,  # 金叉检测窗口
    'cross_unique_window': 513,  # 金叉唯一性检测窗口
    'filtered_long_density_threshold_pct_by_tf': {'1m': 1.68, '5m': 8.68, '30m': 18.68},  # 筛选多头密集度阈值
    'filtered_short_density_threshold_pct_by_tf': {'1m': 1.68, '5m': 8.68, '30m': 18.68},  # 筛选空头密集度阈值
    # 新增信号冷却窗口参数
    'signal_cooldown_bars': 9,  # 同一交易对信号冷却窗口（K线根数）
    # MACD参数
    'macd_fast': 12,
    'macd_slow': 26,
    'macd_signal': 9,
    # 买卖点跟踪参数
    'max_trade_points': 3,  # 最大买卖点数量
    'recent_bars_for_cross': 3,  # MACD交叉检测的最新K线数
    # 新增：筛选MACD交叉最新窗口参数
    'filtered_macd_cross_recent_bars': 3,  # MACD第一次交叉必须发生在最新的几根K线内
    # 新增：三均线密集MACD交叉最新窗口参数
    'cluster_macd_cross_recent_bars': 3,  # 三均线密集MACD交叉必须发生在最新的几根K线内
}

# Global for thread-safe access
best_turnaround_points = defaultdict(dict)
cluster_tracking = defaultdict(dict)  # 跟踪密集信号的买卖点

# Session 初始化
if 'valid_signals' not in st.session_state:
    st.session_state.valid_signals = defaultdict(list)
if 'shown_signals' not in st.session_state:
    st.session_state.shown_signals = defaultdict(set)
if 'detection_round' not in st.session_state:
    st.session_state.detection_round = 0
if 'last_signal_times' not in st.session_state:
    st.session_state.last_signal_times = {}
if 'result_containers' not in st.session_state:
    st.session_state.result_containers = {}
if 'failed_symbols' not in st.session_state:
    st.session_state.failed_symbols = set()
if 'signal_queue' not in st.session_state:
    st.session_state.signal_queue = queue.Queue()
if 'symbols_cache' not in st.session_state:
    st.session_state.symbols_cache = {'symbols': [], 'timestamp': 0}
if 'symbols_to_monitor' not in st.session_state:
    st.session_state.symbols_to_monitor = []
if 'play_audio' not in st.session_state:
    st.session_state.play_audio = False
if 'all_signals' not in st.session_state:
    st.session_state.all_signals = []

# 新增：右侧固定栏所需的会话状态
if 'latest_signals_ticker' not in st.session_state:
    st.session_state.latest_signals_ticker = deque(maxlen=68)
if 'ticker_seen' not in st.session_state:
    st.session_state.ticker_seen = set()
if 'right_panel_placeholder' not in st.session_state:
    st.session_state.right_panel_placeholder = None
if 'right_panel_css_injected' not in st.session_state:
    st.session_state.right_panel_css_injected = False

# WebSocket 相关状态
if 'ws_client' not in st.session_state:
    st.session_state.ws_client = None
if 'ws_log_placeholder' not in st.session_state:
    st.session_state.ws_log_placeholder = None

# 新增：last_processed 初始化
if 'last_processed' not in st.session_state:
    st.session_state.last_processed = defaultdict(lambda: defaultdict(float))

# 新增：信号冷却时间记录
if 'signal_cooldown_tracker' not in st.session_state:
    st.session_state.signal_cooldown_tracker = defaultdict(lambda: defaultdict(dict))

# 新增：密集信号跟踪状态
if 'cluster_tracking' not in st.session_state:
    st.session_state.cluster_tracking = defaultdict(dict)

ohlcv_cache = {}
cache_lock = threading.Lock()


# ========== 币安工具函数 ==========
def binance_generate_signature(params, secret):
    """生成币安API签名"""
    query_string = urllib.parse.urlencode(params)
    return hmac.new(secret.encode('utf-8'), query_string.encode('utf-8'), hashlib.sha256).hexdigest()


# ========== WebSocket 客户端 (币安) ==========
class BinanceWebSocketClient:
    def __init__(self, symbols, timeframes, on_message_callback):
        # 币安WebSocket端点
        self.ws_url = "wss://fstream.binance.com/ws"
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
        self.logs = deque(maxlen=100)
        self.signal_queue = queue.Queue()

    def on_open(self, ws):
        self.connected = True
        self.reconnect_count = 0
        log_msg = "币安WebSocket连接已建立"
        logging.info(log_msg)
        self.logs.append(f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - INFO - {log_msg}")

        # 订阅K线频道
        streams = []
        for symbol in self.symbols:
            symbol_lower = symbol.lower()  # raw 'BTCUSDT' -> 'btcusdt'
            for timeframe in self.timeframes:
                # 币安K线流格式: <symbol>@kline_<interval>
                stream = f"{symbol_lower}@kline_{timeframe}"
                streams.append(stream)

        # 币安支持一次性订阅多个流
        if streams:
            subscribe_msg = {
                "method": "SUBSCRIBE",
                "params": streams,
                "id": 1
            }
            try:
                self.ws.send(json.dumps(subscribe_msg))
                log_msg = f"已订阅 {len(streams)} 个币安K线数据流"
                logging.info(log_msg)
                self.logs.append(
                    f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - INFO - {log_msg}")
            except Exception as e:
                log_msg = f"订阅失败: {e}"
                logging.error(log_msg)
                self.logs.append(
                    f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - ERROR - {log_msg}")

    def _send_ping_loop(self):
        while not self.stop_event.is_set() and self.connected:
            try:
                current_time = time.time()
                if current_time - self.last_ping_time >= self.ping_interval:
                    # 发送ping消息 (币安WebSocket使用特殊格式的ping)
                    ping_msg = {"method": "PING", "id": int(time.time() * 1000)}
                    self.ws.send(json.dumps(ping_msg))
                    self.last_ping_time = current_time
                    logging.debug("发送ping消息")
            except Exception as e:
                logging.error(f"发送ping消息失败: {e}")
            time.sleep(5)

    def on_message(self, ws, message):
        try:
            data = json.loads(message)

            # 处理pong响应
            if 'result' in data and data['result'] is None:
                logging.debug("收到pong响应")
                return

            # 处理订阅响应
            if 'id' in data and data['id'] == 1 and 'result' in data:
                self.logs.append(
                    f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - INFO - 订阅成功: {len(data['result'])} streams")
                return

            self.on_message_callback(data)
        except Exception as e:
            log_msg = f"处理WebSocket消息时出错: {e}"
            logging.error(log_msg)
            self.logs.append(f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - ERROR - {log_msg}")

    def on_error(self, ws, error):
        log_msg = f"WebSocket错误: {error}"
        logging.error(log_msg)
        self.logs.append(f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - ERROR - {log_msg}")
        self.connected = False

    def on_close(self, ws, close_status_code, close_msg):
        log_msg = f"WebSocket连接已关闭, 代码: {close_status_code}, 消息: {close_msg}"
        logging.info(log_msg)
        self.logs.append(f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - INFO - {log_msg}")
        self.connected = False
        self.stop_event.set()

        # 尝试重连
        if self.reconnect_count < self.max_reconnect:
            self.reconnect_count += 1
            log_msg = f"尝试重新连接 ({self.reconnect_count}/{self.max_reconnect})"
            logging.info(log_msg)
            self.logs.append(f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - INFO - {log_msg}")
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

            # 启动ping线程
            self.ping_thread = threading.Thread(target=self._send_ping_loop)
            self.ping_thread.daemon = True
            self.ping_thread.start()

            log_msg = "币安WebSocket连接线程已启动"
            logging.info(log_msg)
            self.logs.append(f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - INFO - {log_msg}")
        except Exception as e:
            log_msg = f"WebSocket连接失败: {e}"
            logging.error(log_msg)
            self.logs.append(f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - ERROR - {log_msg}")
            self.connected = False

    def disconnect(self):
        self.stop_event.set()
        if self.ws:
            self.ws.close()
            logging.info("WebSocket连接已关闭")


# WebSocket消息处理函数 (币安)
def handle_ws_message(data):
    try:
        # 检查是否是K线数据
        if data.get('e') == 'kline':
            kline_data = data['k']
            symbol = kline_data['s']  # raw 'BTCUSDT'
            timeframe = kline_data['i']

            # 检查是否是我们监控的交易对 (raw symbol)
            if symbol not in data['self'].symbols:
                return

            # 转换K线数据格式
            timestamp = kline_data['t']
            open_price = float(kline_data['o'])
            high_price = float(kline_data['h'])
            low_price = float(kline_data['l'])
            close_price = float(kline_data['c'])
            volume = float(kline_data['v'])
            is_closed = kline_data['x']  # 是否收盘

            # 更新缓存
            cache_key = (symbol, timeframe)
            current_time = time.time()

            with cache_lock:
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
                else:
                    # 初始化缓存
                    ohlc_data = []
                    ohlc_data.append([timestamp, open_price, high_price, low_price, close_price, volume])
                    ohlcv_cache[cache_key] = (ohlc_data, current_time)

                # 如果K线已收盘，发送到队列处理
                if is_closed:
                    data['self'].signal_queue.put(('process_kline', symbol, timeframe))

    except Exception as e:
        log_msg = f"处理WebSocket消息时出错: {e}"
        logging.error(log_msg)
        data['self'].logs.append(f"{datetime.now(beijing_tz).strftime('%m-%d %H:%M')} - ERROR - {log_msg}")


# 新增：信号冷却检查函数
def is_signal_in_cooldown(symbol, timeframe, strategy, detect_time):
    """检查信号是否在冷却期内"""
    cooldown_bars = CONFIG.get('signal_cooldown_bars', 9)
    if cooldown_bars <= 0:
        return False

    # 获取该交易对-时间框架-策略的最后信号时间
    key = f"{symbol}_{timeframe}_{strategy}"
    last_time = st.session_state.signal_cooldown_tracker[symbol][timeframe].get(strategy)

    if last_time is None:
        # 没有记录，不在冷却期
        return False

    # 计算时间差（转换为K线数量）
    time_diff = detect_time.timestamp() - last_time.timestamp()

    # 根据时间框架计算单根K线的秒数
    timeframe_seconds = {
        '1m': 60,
        '5m': 300,
        '30m': 1800
    }.get(timeframe, 60)

    # 计算K线数量差
    bars_diff = time_diff / timeframe_seconds

    # 如果K线数量差小于冷却窗口，则在冷却期内
    if bars_diff < cooldown_bars:
        logging.debug(f"信号冷却中: {symbol} {timeframe} {strategy}, 距离上次信号 {bars_diff:.1f} 根K线")
        return True

    return False


# 新增：更新信号冷却时间
def update_signal_cooldown(symbol, timeframe, strategy, detect_time):
    """更新信号冷却时间记录"""
    st.session_state.signal_cooldown_tracker[symbol][timeframe][strategy] = detect_time


# 处理K线信号（从队列中调用，在主线程）
def process_kline_signal(symbol, timeframe):
    # 检查处理频率限制
    current_time = time.time()
    last_processed = st.session_state.last_processed[symbol][timeframe]
    min_interval = max(2, CONFIG['polling_intervals'][timeframe] / 5)

    if current_time - last_processed < min_interval:
        return

    st.session_state.last_processed[symbol][timeframe] = current_time

    # 处理信号
    try:
        exchange = ccxt.binance({
            'apiKey': API_KEY,
            'secret': API_SECRET,
            'enableRateLimit': True,
            'options': {
                'defaultType': 'future',  # 使用币安期货
            }
        })
        ohlcvs = get_cached_ohlcv(exchange, symbol, timeframe, st.session_state.failed_symbols)
        if ohlcvs is None:
            return

        data = process_data_all(ohlcvs)
        # 检测密集信号
        cluster_long_signals, cluster_short_signals = detect_cluster_signals_with_tracking(data, symbol, timeframe)
        # 检测筛选信号
        filtered_long_signals = detect_filtered_long_signals(data, symbol, timeframe)
        filtered_short_signals = detect_filtered_short_signals(data, symbol, timeframe)

        # 处理密集多头信号（添加冷却检查）
        for sig in cluster_long_signals:
            tf = sig['timeframe']
            signal_id = generate_signal_id_cluster(sig['symbol'], tf, sig['detect_time'], 'long')

            # 检查冷却窗口
            if is_signal_in_cooldown(symbol, tf, 'cluster_long', sig['detect_time']):
                continue

            if signal_id not in st.session_state.shown_signals[(tf, 'cluster_long')]:
                st.session_state.valid_signals[(tf, 'cluster_long')].append(sig)
                st.session_state.shown_signals[(tf, 'cluster_long')].add(signal_id)
                update_tab_content(tf, 'cluster_long')
                _enqueue_latest(sig, tf, 'cluster_long', symbol, signal_id)
                # 更新冷却时间
                update_signal_cooldown(symbol, tf, 'cluster_long', sig['detect_time'])

        # 处理密集空头信号（添加冷却检查）
        for sig in cluster_short_signals:
            tf = sig['timeframe']
            signal_id = generate_signal_id_cluster(sig['symbol'], tf, sig['detect_time'], 'short')

            # 检查冷却窗口
            if is_signal_in_cooldown(symbol, tf, 'cluster_short', sig['detect_time']):
                continue

            if signal_id not in st.session_state.shown_signals[(tf, 'cluster_short')]:
                st.session_state.valid_signals[(tf, 'cluster_short')].append(sig)
                st.session_state.shown_signals[(tf, 'cluster_short')].add(signal_id)
                update_tab_content(tf, 'cluster_short')
                _enqueue_latest(sig, tf, 'cluster_short', symbol, signal_id)
                # 更新冷却时间
                update_signal_cooldown(symbol, tf, 'cluster_short', sig['detect_time'])

        # 处理筛选多头信号（添加冷却检查）
        for sig in filtered_long_signals:
            tf = sig['timeframe']
            signal_id = generate_signal_id_filtered(sig['symbol'], tf, sig['detect_time'], 'long')

            # 检查冷却窗口
            if is_signal_in_cooldown(symbol, tf, 'filtered_long', sig['detect_time']):
                continue

            if signal_id not in st.session_state.shown_signals[(tf, 'filtered_long')]:
                st.session_state.valid_signals[(tf, 'filtered_long')].append(sig)
                st.session_state.shown_signals[(tf, 'filtered_long')].add(signal_id)
                update_tab_content(tf, 'filtered_long')
                _enqueue_latest(sig, tf, 'filtered_long', symbol, signal_id)
                # 更新冷却时间
                update_signal_cooldown(symbol, tf, 'filtered_long', sig['detect_time'])

        # 处理筛选空头信号（添加冷却检查）
        for sig in filtered_short_signals:
            tf = sig['timeframe']
            signal_id = generate_signal_id_filtered(sig['symbol'], tf, sig['detect_time'], 'short')

            # 检查冷却窗口
            if is_signal_in_cooldown(symbol, tf, 'filtered_short', sig['detect_time']):
                continue

            if signal_id not in st.session_state.shown_signals[(tf, 'filtered_short')]:
                st.session_state.valid_signals[(tf, 'filtered_short')].append(sig)
                st.session_state.shown_signals[(tf, 'filtered_short')].add(signal_id)
                update_tab_content(tf, 'filtered_short')
                _enqueue_latest(sig, tf, 'filtered_short', symbol, signal_id)
                # 更新冷却时间
                update_signal_cooldown(symbol, tf, 'filtered_short', sig['detect_time'])

        # 刷新右侧栏
        render_right_sidebar()

    except Exception as e:
        logging.error(f"处理交易对 {symbol} 时出错: {e}")


# ========== WebSocket日志显示 ==========
def render_ws_logs():
    if st.session_state.ws_log_placeholder is None:
        st.session_state.ws_log_placeholder = st.sidebar.empty()
    if not st.session_state.ws_client:
        return

    # 创建日志显示内容
    log_content = "\n".join(st.session_state.ws_client.logs)

    # 使用markdown组件显示日志，设置为可滚动区域
    escaped_log = escape_html(log_content)

    html_log = f"""
    <div style="height: 200px; overflow-y: scroll; background-color: #1e1e1e; padding: 10px; border-radius: 8px; font-family: monospace; font-size: 0.8em; color: #e0e0e0; border: 1px solid #2a2a2a;">
        <pre>{escaped_log}</pre>
    </div>
    """
    st.session_state.ws_log_placeholder.markdown(html_log, unsafe_allow_html=True)


# ========== 工具函数 ==========
def escape_html(text):
    """转义HTML特殊字符"""
    if text is None:
        return ""
    return html.escape(str(text))


def generate_signal_id_cluster(symbol, timeframe, detect_time, signal_type):
    ts = int(detect_time.timestamp())
    unique_str = f"{symbol}|{timeframe}|{ts}|cluster|{signal_type}"
    return hashlib.md5(unique_str.encode()).hexdigest()


def generate_signal_id_filtered(symbol, timeframe, detect_time, signal_type):
    ts = int(detect_time.timestamp())
    unique_str = f"{symbol}|{timeframe}|{ts}|filtered|{signal_type}"
    return hashlib.md5(unique_str.encode()).hexdigest()


# 简化交易对名称
def simplify_symbol(symbol):
    if '/' in symbol:
        return symbol.split('/')[0].lower()
    else:
        return symbol[:-4].lower()


# 生成交易对链接 (币安)
def generate_symbol_link(symbol):
    base_symbol = simplify_symbol(symbol)
    return f"https://www.aicoin.com/chart/binance_{base_symbol}swapusdt"


# ========== 音频处理函数 ==========
def get_audio_base64(file_path="D:\\pycharm_study\\bian13.wav"):
    """获取音频文件的Base64编码"""
    try:
        with open(file_path, "rb") as audio_file:
            return base64.b64encode(audio_file.read()).decode('utf-8')
    except FileNotFoundError:
        logging.error("警报音频文件未找到，请确认alert.wav文件存在")
        return None
    except Exception as e:
        logging.error(f"加载音频文件失败: {str(e)}")
        return None


def play_alert_sound(test_mode=False):
    """播放警报声音，支持后台播放"""
    audio_base64 = get_audio_base64()
    if not audio_base64:
        return

    # 根据模式调整通知内容
    if test_mode:
        notification_title = '声音测试'
        notification_body = '测试声音提示功能'
        notification_icon = 'https://via.placeholder.com/32?text=🔊'
    else:
        notification_title = '新信号警报!'
        notification_body = '检测到新的三均线密集信号，请检查应用!'
        notification_icon = 'https://via.placeholder.com/32?text=🚨🚨🚨🚨🚨🚨🚨🚨'

    # 使用 Web Audio API 播放音频，结合 Notification API
    js_code = f"""
    <script>
    // 请求通知权限（如果未请求）
    if (Notification.permission === 'default') {{
        Notification.requestPermission();
    }}

    // 解码并播放音频使用 Web Audio API
    async function playAlert() {{
        try {{
            let audioContext = window.alertAudioContext;
            if (!audioContext || audioContext.state === 'closed') {{
                audioContext = new (window.AudioContext || window.webkitAudioContext)();
                window.alertAudioContext = audioContext;
            }}
            if (audioContext.state === 'suspended') {{
                await audioContext.resume();
            }}
            const response = await fetch(`data:audio/wav;base64,{audio_base64}`);
            const arrayBuffer = await response.arrayBuffer();
            const audioBuffer = await audioContext.decodeAudioData(arrayBuffer);

            const source = audioContext.createBufferSource();
            source.buffer = audioBuffer;
            source.connect(audioContext.destination);
            source.start(0);

            console.log('{"测试" if test_mode else "警报"}音频播放中...');
        }} catch (error) {{
            console.error('Web Audio API 播放失败:', error);
            // Fallback 到 HTML5 Audio
            const audio = new Audio(`data:audio/wav;base64,{audio_base64}`);
            audio.play().catch(e => console.log('HTML5 Audio 播放失败:', e));
        }}
    }}

    // 播放音频
    playAlert();

    // 发送桌面通知（即使 tab 在后台）
    if (Notification.permission === 'granted') {{
        new Notification('{notification_title}', {{
            body: '{notification_body}',
            icon: '{notification_icon}',
            tag: '{"sound-test" if test_mode else "signal-alert"}'
        }});
    }}
    </script>
    """
    st.components.v1.html(js_code, height=0)


# 初始化声音权限的 JS
def init_audio_permissions():
    """在应用启动时请求通知权限并准备 AudioContext"""
    js_code = """
    <script>
    // 立即请求通知权限
    if (Notification.permission === 'default') {
        Notification.requestPermission();
    }
    // 准备 AudioContext（等待用户交互后 resume）
    if (!window.alertAudioContext) {
        window.alertAudioContext = new (window.AudioContext || window.webkitAudioContext)();
    }
    console.log('声音权限已初始化');
    </script>
    """
    st.components.v1.html(js_code, height=0)


# ========== 交易对列表与 OHLCV ==========
@st.cache_data(ttl=3600)
def get_valid_symbols(api_key, api_secret, top_n=500):
    try:
        exchange = ccxt.binance({
            'apiKey': api_key,
            'secret': api_secret,
            'enableRateLimit': True,
            'options': {
                'defaultType': 'future',  # 使用币安期货
            }
        })
        markets = exchange.load_markets(True)
        tickers = exchange.fetch_tickers()
        volume_data = []

        for symbol, ticker in tickers.items():
            market = markets.get(symbol)
            if not market:
                continue
            # 过滤USDT永续合约 (swap)
            if (market.get('type') == 'swap' and
                    market.get('settle') == 'USDT' and
                    market.get('quote') == 'USDT' and
                    ticker.get('quoteVolume') is not None):
                volume_data.append({'symbol': symbol, 'volume': ticker['quoteVolume']})

        volume_data.sort(key=lambda x: x['volume'], reverse=True)
        top = [x['symbol'] for x in volume_data[:top_n]]
        final = []
        for s in top:
            try:
                exchange.fetch_ohlcv(s, '1m', limit=2)
                final.append(s)
            except Exception:
                logging.debug(f"排除交易对: {s}")
        return final
    except Exception as e:
        logging.error(f"获取交易对失败: {e}")
        return []


def get_cached_ohlcv(exchange, symbol, timeframe, failed_symbols):
    if symbol in failed_symbols:
        return None
    now = time.time()
    cache_key = (symbol, timeframe)
    cfg = TIMEFRAMES[timeframe]
    with cache_lock:
        if cache_key in ohlcv_cache:
            data, ts = ohlcv_cache[cache_key]
            if now - ts < cfg['cache_ttl']:
                return data
            else:
                del ohlcv_cache[cache_key]
    for attempt in range(3):
        try:
            # 币安期货的OHLCV获取
            data = exchange.fetch_ohlcv(symbol, timeframe, limit=cfg['max_bars'])
            # 保留原来较高的数据量要求以保证 MA453 可计算
            if data and len(data) >= 1000:
                with cache_lock:
                    ohlcv_cache[cache_key] = (data, now)
                return data
            else:
                logging.debug(f"{symbol} {timeframe} 数据量不足: {len(data) if data else 0}")
                return None
        except Exception as e:
            logging.debug(f"获取OHLCV错误({symbol},{timeframe}): {e}")
            time.sleep(1 + attempt)
    failed_symbols.add(symbol)
    return None


def calculate_macd(prices, fast_period=12, slow_period=26, signal_period=9):
    """计算MACD指标"""
    if len(prices) < slow_period:
        return None, None, None

    # 计算EMA
    def ema(data, period):
        if len(data) < period:
            return None
        alpha = 2 / (period + 1)
        ema_values = [data[0]]
        for i in range(1, len(data)):
            ema_values.append(alpha * data[i] + (1 - alpha) * ema_values[i - 1])
        return ema_values

    # 计算EMA12和EMA26
    ema_fast = ema(prices, fast_period)
    ema_slow = ema(prices, slow_period)

    if ema_fast is None or ema_slow is None:
        return None, None, None

    # 计算DIF (MACD线)
    dif = []
    min_len = min(len(ema_fast), len(ema_slow))
    for i in range(min_len):
        dif.append(ema_fast[i] - ema_slow[i])

    # 计算DEA (信号线)
    dea = ema(dif, signal_period)

    # 计算MACD柱状图
    histogram = []
    if dea is not None:
        for i in range(len(dea)):
            histogram.append((dif[i] - dea[i]) * 2)

    return dif, dea, histogram


def process_data_all(ohlcvs):
    if not ohlcvs or len(ohlcvs) < 513:
        return None
    try:
        timestamps = np.array([x[0] for x in ohlcvs], dtype=np.int64)
        closes = np.array([float(x[4]) for x in ohlcvs], dtype=np.float64)
        ma7 = np.convolve(closes, np.ones(7) / 7, mode='valid')
        ma34 = np.convolve(closes, np.ones(34) / 34, mode='valid')
        ma170 = np.convolve(closes, np.ones(170) / 170, mode='valid')
        ma453 = np.convolve(closes, np.ones(453) / 453, mode='valid')

        # 计算MACD
        dif, dea, histogram = calculate_macd(
            closes,
            CONFIG['macd_fast'],
            CONFIG['macd_slow'],
            CONFIG['macd_signal']
        )

        min_len = min(len(ma7), len(ma34), len(ma170), len(ma453))
        ma7 = ma7[-min_len:]
        ma34 = ma34[-min_len:]
        ma170 = ma170[-min_len:]
        ma453 = ma453[-min_len:]
        closes = closes[-min_len:]
        timestamps = timestamps[-min_len:]

        # 对齐MACD数据
        if dif is not None and dea is not None:
            dif = dif[-min_len:]
            dea = dea[-min_len:]
            histogram = histogram[-min_len:] if histogram else None
        else:
            dif = np.zeros(min_len)
            dea = np.zeros(min_len)
            histogram = np.zeros(min_len)

        return {
            'timestamps': timestamps,
            'closes': closes,
            'ma7': ma7,
            'ma34': ma34,
            'ma170': ma170,
            'ma453': ma453,
            'macd_dif': dif,
            'macd_dea': dea,
            'macd_histogram': histogram
        }
    except ValueError:
        logging.error(f"无效的收盘价数据: {ohlcvs}")
        return None


# ========== 三均线密集（新版规则） ==========
def find_cluster_indices(data, pct_threshold):
    if data is None:
        return []
    ma34, ma170, ma453 = data['ma34'], data['ma170'], data['ma453']
    n = len(ma34)
    idxs = []
    for i in range(n):
        try:
            m34 = ma34[i]
            m170 = ma170[i]
            m453 = ma453[i]
            mx = max(m34, m170, m453)
            mn = min(m34, m170, m453)
            if mn == 0:  # 防止除零错误
                continue
            # 修改后的计算公式：(最大值 - 最小值) / 最小值 * 100%
            if (mx - mn) / mn <= (pct_threshold / 100.0):
                idxs.append(i)
        except Exception:
            continue
    return idxs


def detect_macd_cross(data, lookback_bars=3):
    """检测MACD金叉和死叉
    返回: (has_golden_cross, has_dead_cross, cross_index)
    """
    if data is None or len(data['macd_dif']) < lookback_bars + 1:
        return False, False, -1

    # 获取最近的数据
    dif = data['macd_dif'][-lookback_bars - 1:]
    dea = data['macd_dea'][-lookback_bars - 1:]

    has_golden_cross = False
    has_dead_cross = False
    cross_index = -1

    for i in range(1, len(dif)):
        # 金叉: DIF上穿DEA
        if dif[i - 1] <= dea[i - 1] and dif[i] > dea[i]:
            has_golden_cross = True
            cross_index = len(data['macd_dif']) - lookback_bars - 1 + i
            break
        # 死叉: DIF下穿DEA
        elif dif[i - 1] >= dea[i - 1] and dif[i] < dea[i]:
            has_dead_cross = True
            cross_index = len(data['macd_dif']) - lookback_bars - 1 + i
            break

    return has_golden_cross, has_dead_cross, cross_index


def detect_price_breakout(data, cluster_idx):
    """检测价格突破方向
    返回: 'long' - 向上突破, 'short' - 向下跌破, None - 未突破
    """
    if data is None or cluster_idx >= len(data['closes']):
        return None

    # 获取密集点后的价格数据
    post_cluster_data = data['closes'][cluster_idx + 1:]
    if len(post_cluster_data) < 1:
        return None

    # 获取密集点的均线值
    ma34_cluster = data['ma34'][cluster_idx]
    ma170_cluster = data['ma170'][cluster_idx]
    ma453_cluster = data['ma453'][cluster_idx]

    max_ma = max(ma34_cluster, ma170_cluster, ma453_cluster)
    min_ma = min(ma34_cluster, ma170_cluster, ma453_cluster)

    # 检查价格突破
    for price in post_cluster_data:
        if price > max_ma:
            return 'long'  # 向上突破
        elif price < min_ma:
            return 'short'  # 向下跌破

    return None  # 未突破


def track_cluster_signals(data, symbol, timeframe, cluster_idx, breakout_direction):
    """跟踪密集信号的买卖点"""
    key = f"{symbol}_{timeframe}_{cluster_idx}"

    # 初始化跟踪状态
    if key not in st.session_state.cluster_tracking:
        st.session_state.cluster_tracking[key] = {
            'symbol': symbol,
            'timeframe': timeframe,
            'cluster_idx': cluster_idx,
            'breakout_direction': breakout_direction,
            'trade_points': [],  # 买卖点列表
            'last_cross_index': -1,
            'completed': False
        }

    tracking_info = st.session_state.cluster_tracking[key]

    # 如果已经完成三次买卖点，不再跟踪
    if tracking_info['completed']:
        return []

    # 检测MACD交叉
    has_golden_cross, has_dead_cross, cross_index = detect_macd_cross(data, CONFIG['recent_bars_for_cross'])

    if cross_index == -1 or cross_index <= tracking_info['last_cross_index']:
        return []  # 没有新的交叉或交叉点已经处理过

    # 根据突破方向确定买卖点类型
    if breakout_direction == 'long' and has_golden_cross:
        # 多头突破，金叉为买点
        trade_point_type = f"买{len(tracking_info['trade_points']) + 1}"
        trade_point_signal = 'buy'
    elif breakout_direction == 'short' and has_dead_cross:
        # 空头突破，死叉为卖点
        trade_point_type = f"卖{len(tracking_info['trade_points']) + 1}"
        trade_point_signal = 'sell'
    else:
        return []  # 不符合条件的交叉

    # 记录买卖点
    trade_point = {
        'type': trade_point_type,
        'signal': trade_point_signal,
        'cross_index': cross_index,
        'detect_time': datetime.fromtimestamp(int(data['timestamps'][cross_index]) / 1000, tz=beijing_tz),
        'price': float(data['closes'][cross_index]),
        'macd_dif': float(data['macd_dif'][cross_index]),
        'macd_dea': float(data['macd_dea'][cross_index])
    }

    tracking_info['trade_points'].append(trade_point)
    tracking_info['last_cross_index'] = cross_index

    # 检查是否达到最大买卖点数量
    if len(tracking_info['trade_points']) >= CONFIG['max_trade_points']:
        tracking_info['completed'] = True

    return tracking_info['trade_points']


def detect_cluster_signals_with_tracking(data, symbol, timeframe):
    """检测密集信号并进行买卖点跟踪 - 修改版"""
    long_signals = []
    short_signals = []

    if data is None or len(data['closes']) < max(CONFIG['cluster_check_window'], CONFIG['cluster_recent_bars']):
        return long_signals, short_signals

    pct = CONFIG['density_threshold_pct_by_tf'][timeframe]

    idxs = find_cluster_indices(data, pct)
    if not idxs:
        return long_signals, short_signals

    n = len(data['closes'])
    recent_window_start = max(0, n - CONFIG['cluster_recent_bars'])
    check_window_start = max(0, n - CONFIG['cluster_check_window'])
    idxs_in_recent = [i for i in idxs if i >= recent_window_start]
    idxs_in_check = [i for i in idxs if i >= check_window_start]

    # 修改：检查窗口内至少有1个密集点（原来是只能有1个）
    if len(idxs_in_recent) >= 1 and len(idxs_in_check) >= 1:
        # 取检查窗口内的最后一个密集点（最近的）
        cluster_idx = idxs_in_check[-1]
        detect_time = datetime.fromtimestamp(int(data['timestamps'][cluster_idx]) / 1000, tz=beijing_tz)
        signal_detect_time = datetime.now(beijing_tz)

        # 获取密集点的均线值
        ma34_cluster = data['ma34'][cluster_idx]
        ma170_cluster = data['ma170'][cluster_idx]
        ma453_cluster = data['ma453'][cluster_idx]
        max_ma = max(ma34_cluster, ma170_cluster, ma453_cluster)
        min_ma = min(ma34_cluster, ma170_cluster, ma453_cluster)

        # 检测MACD交叉
        has_golden_cross, has_dead_cross, cross_index = detect_macd_cross(data, CONFIG['cluster_macd_cross_recent_bars'])

        # 多头信号：MACD金叉且在均线上方
        if has_golden_cross and cross_index >= 0:
            # 检查金叉点的价格是否在均线上方
            cross_price = data['closes'][cross_index]
            if cross_price > max_ma:
                signal = {
                    'symbol': symbol,
                    'timeframe': timeframe,
                    'signal_type': '三均线密集排列(多头)',
                    'detect_time': detect_time,
                    'signal_detect_time': signal_detect_time,
                    'index': cluster_idx,
                    'current_price': float(data['closes'][-1]),
                    'ma34': float(data['ma34'][cluster_idx]),
                    'ma170': float(data['ma170'][cluster_idx]),
                    'ma453': float(data['ma453'][cluster_idx]),
                    'density_percent': ((max_ma - min_ma) / min_ma) * 100,  # 使用新公式
                    'breakout_direction': 'long',
                    'macd_cross_time': datetime.fromtimestamp(int(data['timestamps'][cross_index]) / 1000, tz=beijing_tz),
                    'macd_cross_price': float(cross_price),
                    'macd_cross_index': cross_index
                }
                long_signals.append(signal)

        # 空头信号：MACD死叉且在均线下方
        if has_dead_cross and cross_index >= 0:
            # 检查死叉点的价格是否在均线下方
            cross_price = data['closes'][cross_index]
            if cross_price < min_ma:
                signal = {
                    'symbol': symbol,
                    'timeframe': timeframe,
                    'signal_type': '三均线密集排列(空头)',
                    'detect_time': detect_time,
                    'signal_detect_time': signal_detect_time,
                    'index': cluster_idx,
                    'current_price': float(data['closes'][-1]),
                    'ma34': float(data['ma34'][cluster_idx]),
                    'ma170': float(data['ma170'][cluster_idx]),
                    'ma453': float(data['ma453'][cluster_idx]),
                    'density_percent': ((max_ma - min_ma) / min_ma) * 100,  # 使用新公式
                    'breakout_direction': 'short',
                    'macd_cross_time': datetime.fromtimestamp(int(data['timestamps'][cross_index]) / 1000, tz=beijing_tz),
                    'macd_cross_price': float(cross_price),
                    'macd_cross_index': cross_index
                }
                short_signals.append(signal)

    return long_signals, short_signals


# ========== 新增筛选条件检测 ==========
def detect_first_macd_cross_after_cross(data, symbol, timeframe, cross_type='golden'):
    """检测长期均线交叉后的第一次MACD交叉点"""
    if data is None or len(data['ma170']) < CONFIG['cross_lookback_window']:
        return None

    # 获取最近的数据
    ma170_data = data['ma170'][-CONFIG['cross_lookback_window']:]
    ma453_data = data['ma453'][-CONFIG['cross_lookback_window']:]
    timestamps = data['timestamps'][-CONFIG['cross_lookback_window']:]
    dif_data = data['macd_dif'][-CONFIG['cross_lookback_window']:]
    dea_data = data['macd_dea'][-CONFIG['cross_lookback_window']:]
    closes = data['closes'][-CONFIG['cross_lookback_window']:]

    # 寻找均线交叉点
    cross_points = []
    for i in range(1, len(ma170_data)):
        if cross_type == 'golden':
            # 金叉点（MA170上穿MA453）
            if ma170_data[i - 1] <= ma453_data[i - 1] and ma170_data[i] > ma453_data[i]:
                cross_points.append(i)
        else:
            # 死叉点（MA170下穿MA453）
            if ma170_data[i - 1] >= ma453_data[i - 1] and ma170_data[i] < ma453_data[i]:
                cross_points.append(i)

    if not cross_points:
        return None

    # 取最近的交叉点
    cross_index = cross_points[-1]
    cross_time = datetime.fromtimestamp(int(timestamps[cross_index]) / 1000, tz=beijing_tz)

    # 在交叉点后寻找第一次MACD交叉
    for i in range(cross_index + 1, min(cross_index + 50, len(dif_data) - 1)):
        if cross_type == 'golden':
            # 寻找金叉后的第一次MACD金叉
            if dif_data[i - 1] <= dea_data[i - 1] and dif_data[i] > dea_data[i]:
                # 新增：检查MACD交叉是否发生在最新的N根K线内
                if i >= len(dif_data) - CONFIG['filtered_macd_cross_recent_bars']:
                    macd_cross_time = datetime.fromtimestamp(int(timestamps[i]) / 1000, tz=beijing_tz)
                    return {
                        'symbol': symbol,
                        'timeframe': timeframe,
                        'cross_time': cross_time,
                        'cross_price': (ma170_data[cross_index] + ma453_data[cross_index]) / 2,
                        'cross_index': cross_index,
                        'macd_cross_time': macd_cross_time,
                        'macd_cross_price': closes[i],
                        'macd_cross_index': i
                    }
        else:
            # 寻找死叉后的第一次MACD死叉
            if dif_data[i - 1] >= dea_data[i - 1] and dif_data[i] < dea_data[i]:
                # 新增：检查MACD交叉是否发生在最新的N根K线内
                if i >= len(dif_data) - CONFIG['filtered_macd_cross_recent_bars']:
                    macd_cross_time = datetime.fromtimestamp(int(timestamps[i]) / 1000, tz=beijing_tz)
                    return {
                        'symbol': symbol,
                        'timeframe': timeframe,
                        'cross_time': cross_time,
                        'cross_price': (ma170_data[cross_index] + ma453_data[cross_index]) / 2,
                        'cross_index': cross_index,
                        'macd_cross_time': macd_cross_time,
                        'macd_cross_price': closes[i],
                        'macd_cross_index': i
                    }

    return None


def calculate_density(price1, price2):
    """计算两个价格之间的密集度"""
    if price1 is None or price2 is None or max(price1, price2) == 0:
        return float('inf')

    max_price = max(price1, price2)
    min_price = min(price1, price2)
    return ((max_price - min_price) / max_price) * 100


def detect_filtered_long_signals(data, symbol, timeframe):
    """检测筛选条件多头信号"""
    res = []

    # 条件一：检测金叉后的第一次MACD金叉点
    macd_cross = detect_first_macd_cross_after_cross(data, symbol, timeframe, 'golden')
    if macd_cross is None:
        return res

    # 条件二：计算密集度
    density = calculate_density(macd_cross['cross_price'], macd_cross['macd_cross_price'])
    if density > CONFIG['filtered_long_density_threshold_pct_by_tf'][timeframe]:
        return res

    # 条件三：检查是否是最佳转折点
    key = f"{symbol}_{timeframe}_long"
    best_turn = best_turnaround_points.get(key)

    # 如果当前MACD交叉点价格比记录的最佳点更低，则更新并生成信号
    if best_turn is None or macd_cross['macd_cross_price'] < best_turn.get('macd_cross_price', float('inf')):
        # 更新最佳转折点
        best_turnaround_points[key] = {
            'macd_cross_price': macd_cross['macd_cross_price'],
            'macd_cross_time': macd_cross['macd_cross_time']
        }
    else:
        # 如果当前转折点不是更低点，则不生成信号
        return res

    # 所有条件满足，生成信号
    signal_detect_time = datetime.now(beijing_tz)
    signal = {
        'symbol': symbol,
        'timeframe': timeframe,
        'signal_type': '筛选信号(多头)',
        'detect_time': signal_detect_time,
        'signal_detect_time': signal_detect_time,
        'cross_time': macd_cross['cross_time'],
        'cross_price': macd_cross['cross_price'],
        'macd_cross_time': macd_cross['macd_cross_time'],
        'macd_cross_price': macd_cross['macd_cross_price'],
        'density_percent': density,
        'current_price': float(data['closes'][-1])
    }
    res.append(signal)
    return res


def detect_filtered_short_signals(data, symbol, timeframe):
    """检测筛选条件空头信号"""
    res = []

    # 条件一：检测死叉后的第一次MACD死叉点
    macd_cross = detect_first_macd_cross_after_cross(data, symbol, timeframe, 'dead')
    if macd_cross is None:
        return res

    # 条件二：计算密集度
    density = calculate_density(macd_cross['cross_price'], macd_cross['macd_cross_price'])
    if density > CONFIG['filtered_short_density_threshold_pct_by_tf'][timeframe]:
        return res

    # 条件三：检查是否是最佳转折点
    key = f"{symbol}_{timeframe}_short"
    best_turn = best_turnaround_points.get(key)

    # 如果当前MACD交叉点价格比记录的最佳点更高，则更新并生成信号
    if best_turn is None or macd_cross['macd_cross_price'] > best_turn.get('macd_cross_price', 0):
        # 更新最佳转折点
        best_turnaround_points[key] = {
            'macd_cross_price': macd_cross['macd_cross_price'],
            'macd_cross_time': macd_cross['macd_cross_time']
        }
    else:
        # 如果当前转折点不是更高点，则不生成信号
        return res

    # 所有条件满足，生成信号
    signal_detect_time = datetime.now(beijing_tz)
    signal = {
        'symbol': symbol,
        'timeframe': timeframe,
        'signal_type': '筛选信号(空头)',
        'detect_time': signal_detect_time,
        'signal_detect_time': signal_detect_time,
        'cross_time': macd_cross['cross_time'],
        'cross_price': macd_cross['cross_price'],
        'macd_cross_time': macd_cross['macd_cross_time'],
        'macd_cross_price': macd_cross['macd_cross_price'],
        'density_percent': density,
        'current_price': float(data['closes'][-1])
    }
    res.append(signal)
    return res


def render_cluster_long_signal(tf, signal):
    position_color = "#4CAF50"  # 绿色表示多头

    # 计算涨跌幅
    cluster_price = min(signal['ma34'], signal['ma170'], signal['ma453'])
    current_price = signal['current_price']
    price_change = ((current_price - cluster_price) / cluster_price) * 100
    price_change_color = "#4CAF50" if price_change > 0 else "#F44336"
    price_change_arrow = "↑" if price_change > 0 else "↓"

    # 简化交易对名称并添加超链接
    symbol_simple = simplify_symbol(signal['symbol'])
    symbol_link = generate_symbol_link(signal['symbol'])

    # 显示MACD交叉信息
    macd_cross_info = ""
    if 'macd_cross_time' in signal:
        macd_cross_info = f" | MACD金叉: {signal['macd_cross_time'].strftime('%m-%d %H:%M')}"

    content = (
        f"<div style='margin-bottom: 12px; padding: 12px; border-radius: 8px; background: linear-gradient(135deg, #e8f5e8 0%, #c8e6c9 100%); box-shadow: 0 2px 4px rgba(0,0,0,0.05); border-left: 4px solid {position_color};'>"
        f"<a href='{symbol_link}' target='_blank' style='text-decoration: none; color: {position_color}; font-weight: 600; font-size: 1.1em;'>"
        f"📊 {symbol_simple} [{tf.upper()}] - 密集多头信号</a><br>"
        f"<span style='color: {position_color}; font-weight: 500;'>密集度: {signal['density_percent']:.3f}%</span> | "
        f"现价: {signal['current_price']:.9f} | "
        f"<span style='color: {price_change_color}; font-weight: 500;'>涨跌幅: {price_change:.2f}% {price_change_arrow}</span><br>"
        f"<small style='color: #757575;'>密集时间: {signal['detect_time'].strftime('%m-%d %H:%M')} | 检测时间: {signal['signal_detect_time'].strftime('%m-%d %H:%M')}{macd_cross_info}</small>"
        f"</div>"
    )
    st.markdown(content, unsafe_allow_html=True)


def render_cluster_short_signal(tf, signal):
    position_color = "#F44336"  # 红色表示空头

    # 计算涨跌幅
    cluster_price = min(signal['ma34'], signal['ma170'], signal['ma453'])
    current_price = signal['current_price']
    price_change = ((current_price - cluster_price) / cluster_price) * 100
    price_change_color = "#4CAF50" if price_change > 0 else "#F44336"
    price_change_arrow = "↑" if price_change > 0 else "↓"

    # 简化交易对名称并添加超链接
    symbol_simple = simplify_symbol(signal['symbol'])
    symbol_link = generate_symbol_link(signal['symbol'])

    # 显示MACD交叉信息
    macd_cross_info = ""
    if 'macd_cross_time' in signal:
        macd_cross_info = f" | MACD死叉: {signal['macd_cross_time'].strftime('%m-%d %H:%M')}"

    content = (
        f"<div style='margin-bottom: 12px; padding: 12px; border-radius: 8px; background: linear-gradient(135deg, #ffebee 0%, #ffcdd2 100%); box-shadow: 0 2px 4px rgba(0,0,0,0.05); border-left: 4px solid {position_color};'>"
        f"<a href='{symbol_link}' target='_blank' style='text-decoration: none; color: {position_color}; font-weight: 600; font-size: 1.1em;'>"
        f"📊 {symbol_simple} [{tf.upper()}] - 密集空头信号</a><br>"
        f"<span style='color: {position_color}; font-weight: 500;'>密集度: {signal['density_percent']:.3f}%</span> | "
        f"现价: {signal['current_price']:.9f} | "
        f"<span style='color: {price_change_color}; font-weight: 500;'>涨跌幅: {price_change:.2f}% {price_change_arrow}</span><br>"
        f"<small style='color: #757575;'>密集时间: {signal['detect_time'].strftime('%m-%d %H:%M')} | 检测时间: {signal['signal_detect_time'].strftime('%m-%d %H:%M')}{macd_cross_info}</small>"
        f"</div>"
    )
    st.markdown(content, unsafe_allow_html=True)


def render_filtered_long_signal(tf, signal):
    position_color = "#2196F3"  # 蓝色

    # 计算涨跌幅
    cluster_price = signal['macd_cross_price']
    current_price = signal['current_price']
    price_change = ((current_price - cluster_price) / cluster_price) * 100
    price_change_color = "#4CAF50" if price_change > 0 else "#F44336"
    price_change_arrow = "↑" if price_change > 0 else "↓"

    # 简化交易对名称并添加超链接
    symbol_simple = simplify_symbol(signal['symbol'])
    symbol_link = generate_symbol_link(signal['symbol'])

    content = (
        f"<div style='margin-bottom: 12px; padding: 12px; border-radius: 8px; background: linear-gradient(135deg, #e3f2fd 0%, #bbdefb 100%); box-shadow: 0 2px 4px rgba(0,0,0,0.05); border-left: 4px solid {position_color};'>"
        f"<a href='{symbol_link}' target='_blank' style='text-decoration: none; color: {position_color}; font-weight: 600; font-size: 1.1em;'>"
        f"🎯 {symbol_simple} [{tf.upper()}] - 筛选多头信号</a><br>"
        f"<span style='color: {position_color}; font-weight: 500;'>密集度: {signal['density_percent']:.3f}%</span> | "
        f"现价: {signal['current_price']:.9f} | "
        f"<span style='color: {price_change_color}; font-weight: 500;'>涨跌幅: {price_change:.2f}% {price_change_arrow}</span><br>"
        f"<small style='color: #757575;'>金叉时间: {signal['cross_time'].strftime('%m-%d %H:%M')} | "
        f"MACD金叉: {signal['macd_cross_time'].strftime('%m-%d %H:%M')} | "
        f"检测时间: {signal['signal_detect_time'].strftime('%m-%d %H:%M')}</small>"
        f"</div>"
    )
    st.markdown(content, unsafe_allow_html=True)


def render_filtered_short_signal(tf, signal):
    position_color = "#F44336"  # 红色

    # 计算涨跌幅
    cluster_price = signal['macd_cross_price']
    current_price = signal['current_price']
    price_change = ((current_price - cluster_price) / cluster_price) * 100
    price_change_color = "#4CAF50" if price_change > 0 else "#F44336"
    price_change_arrow = "↑" if price_change > 0 else "↓"

    # 简化交易对名称并添加超链接
    symbol_simple = simplify_symbol(signal['symbol'])
    symbol_link = generate_symbol_link(signal['symbol'])

    content = (
        f"<div style='margin-bottom: 12px; padding: 12px; border-radius: 8px; background: linear-gradient(135deg, #ffebee 0%, #ffcdd2 100%); box-shadow: 0 2px 4px rgba(0,0,0,0.05); border-left: 4px solid {position_color};'>"
        f"<a href='{symbol_link}' target='_blank' style='text-decoration: none; color: {position_color}; font-weight: 600; font-size: 1.1em;'>"
        f"🎯 {symbol_simple} [{tf.upper()}] - 筛选空头信号</a><br>"
        f"<span style='color: {position_color}; font-weight: 500;'>密集度: {signal['density_percent']:.3f}%</span> | "
        f"现价: {signal['current_price']:.9f} | "
        f"<span style='color: {price_change_color}; font-weight: 500;'>涨跌幅: {price_change:.2f}% {price_change_arrow}</span><br>"
        f"<small style='color: #757575;'>死叉时间: {signal['cross_time'].strftime('%m-%d %H:%M')} | "
        f"MACD死叉: {signal['macd_cross_time'].strftime('%m-%d %H:%M')} | "
        f"检测时间: {signal['signal_detect_time'].strftime('%m-%d %H:%M')}</small>"
        f"</div>"
    )
    st.markdown(content, unsafe_allow_html=True)


def _normalize_detect_dt(val):
    # 统一转为带时区的 datetime
    if isinstance(val, datetime):
        return val if val.tzinfo else val.replace(tzinfo=beijing_tz)
    if isinstance(val, str):
        try:
            h, m, s = map(int, val.split(':'))
            now = datetime.now(beijing_tz)
            return datetime(now.year, now.month, now.day, h, m, s, tzinfo=beijing_tz)
        except:
            return datetime.now(beijing_tz)
    return datetime.now(beijing_tz)


def clean_signal_data(signal):
    """确保信号数据中的所有字段都是有效类型"""
    for key in ['current_price', 'ma34', 'ma170', 'ma453', 'density_percent',
                'cross_price', 'macd_cross_price']:
        if key in signal:
            try:
                signal[key] = float(signal[key])
            except (TypeError, ValueError):
                signal[key] = 0.0
    return signal


def _enqueue_latest(signal, tf, strategy, symbol, signal_id):
    """将标准化后的信号加入右侧队列（保留最近68条，最新的在最上方）"""
    if signal_id in st.session_state.ticker_seen:
        return
    st.session_state.ticker_seen.add(signal_id)

    entry = {
        'id': signal_id,
        'symbol': symbol,
        'timeframe': tf,
        'strategy': strategy,  # 'cluster_long', 'cluster_short', 'filtered_long' 或 'filtered_short'
        'detect_dt': _normalize_detect_dt(signal.get('detect_time')),
        'signal_detect_dt': _normalize_detect_dt(signal.get('signal_detect_time')),
        'current_price': signal.get('current_price'),
        'signal_type': signal.get('signal_type'),
        'ma34': signal.get('ma34'),
        'ma170': signal.get('ma170'),
        'ma453': signal.get('ma453'),
        'density_percent': signal.get('density_percent'),
        'cross_time': _normalize_detect_dt(signal.get('cross_time')),
        'macd_cross_time': _normalize_detect_dt(signal.get('macd_cross_time'))
    }

    # 清理数据确保数值类型正确
    entry = clean_signal_data(entry)

    # 添加到队列前端（最新的在最前面）
    st.session_state.latest_signals_ticker.appendleft(entry)
    logging.info(f"加入右侧栏队列: {symbol} {tf} {strategy}")

    # 每个新信号播放声音提示
    if CONFIG.get('play_sound', True):
        play_alert_sound(test_mode=False)


def render_right_sidebar():
    """右侧固定悬浮栏（非 st.sidebar），静态展示最新68条信号"""
    try:
        # 注入一次 CSS
        if not st.session_state.right_panel_css_injected:
            st.markdown("""
                <style>
                /* 右侧固定面板 - 优化为护眼主题，不同策略使用不同颜色 */
                #latest-fixed-panel {
                    position: fixed;
                    top: 80px;
                    right: 12px;
                    width: 380px;
                    height: 1314px;
                    overflow-y: auto; /* 允许垂直滚动 */
                    z-index: 1001;
                    background: linear-gradient(135deg, #f5f7fa 0%, #c3cfe2 100%);
                    backdrop-filter: blur(10px);
                    border: 1px solid #d1d9e6;
                    border-radius: 12px;
                    box-shadow: 0 6px 18px rgba(0,0,0,0.1);
                    padding: 12px 14px;
                    color: #2c3e50;
                    font-family: -apple-system, BlinkMacSystemFont, 'Segoe UI', Roboto, sans-serif;
                }
                #latest-fixed-panel .hdr {
                    font-weight: 700;
                    font-size: 14px;
                    margin-bottom: 6px;
                    color: #2c3e50;
                    text-align: center;
                    padding-bottom: 8px;
                    border-bottom: 1px solid #d1d9e6;
                }
                #latest-fixed-panel .sub {
                    font-size: 12px;
                    color: #7f8c8d;
                    margin-bottom: 8px;
                    text-align: center;
                }
                #latest-fixed-panel .item {
                    font-size: 13px;
                    line-height: 1.35;
                    padding: 8px 10px;
                    margin: 6px 0;
                    border-radius: 8px;
                    word-break: break-all;
                    transition: all 0.3s ease;
                    border: 1px solid transparent;
                }
                #latest-fixed-panel .item.cluster_long {
                    background: linear-gradient(135deg, #e8f5e8 0%, #c8e6c9 100%);
                    border-left: 4px solid #4CAF50;
                }
                #latest-fixed-panel .item.cluster_short {
                    background: linear-gradient(135deg, #ffebee 0%, #ffcdd2 100%);
                    border-left: 4px solid #F44336;
                }
                #latest-fixed-panel .item.filtered_long {
                    background: linear-gradient(135deg, #e3f2fd 0%, #bbdefb 100%);
                    border-left: 4px solid #2196F3;
                }
                #latest-fixed-panel .item.filtered_short {
                    background: linear-gradient(135deg, #ffebee 0%, #ffcdd2 100%);
                    border-left: 4px solid #F44336;
                }
                #latest-fixed-panel .item:hover {
                    transform: translateY(-2px);
                    box-shadow: 0 4px 8px rgba(0,0,0,0.1);
                }
                #latest-fixed-panel .item a {
                    text-decoration: none;
                    font-weight: 600;
                    font-size: 1.05em;
                }
                #latest-fixed-panel .item .symbol {
                    font-weight: 600;
                    margin-right: 4px;
                }
                #latest-fixed-panel .item .timeframe {
                    font-size: 0.9em;
                    color: #7f8c8d;
                    background: rgba(127,140,141,0.1);
                    padding: 2px 6px;
                    border-radius: 4px;
                }
                #latest-fixed-panel .item .price-info {
                    font-size: 0.95em;
                    margin-top: 4px;
                }
                #latest-fixed-panel .item .change-up {
                    color: #27ae60;
                }
                #latest-fixed-panel .item .change-down {
                    color: #e74c3c;
                }
                #latest-fixed-panel .item .time-info {
                    font-size: 0.85em;
                    color: #95a5a6;
                    margin-top: 4px;
                }
                /* 小屏隐藏以避免遮挡 */
                @media (max-width: 1200px) {
                    #latest-fixed-panel { display: none; }
                }
                </style>
                """, unsafe_allow_html=True)
            st.session_state.right_panel_css_injected = True

        # 占位符
        if st.session_state.right_panel_placeholder is None:
            st.session_state.right_panel_placeholder = st.empty()

        items = list(st.session_state.latest_signals_ticker)
        if not items:
            html = """
                <div id="latest-fixed-panel">
                    <div class="hdr">₿₿₿₿₿₿ 最新信号（最多68条）</div>
                    <div class="sub">暂无信号</div>
                </div>
                """
            st.session_state.right_panel_placeholder.markdown(html, unsafe_allow_html=True)
            return

        # 组装 HTML
        lines = []
        for s in items:
            tf = s['timeframe']
            symbol_simple = escape_html(simplify_symbol(s['symbol']))
            symbol_link = escape_html(generate_symbol_link(s['symbol']))

            # 根据策略类型设置颜色和前缀
            if s['strategy'] == 'filtered_long':
                item_class = "filtered_long"
                edge_color = "#2196F3"
                prefix = "🎯"
                signal_type = "筛选多头"
            elif s['strategy'] == 'filtered_short':
                item_class = "filtered_short"
                edge_color = "#F44336"
                prefix = "🎯"
                signal_type = "筛选空头"
            elif s['strategy'] == 'cluster_long':
                item_class = "cluster_long"
                edge_color = "#4CAF50"
                prefix = "📊"
                signal_type = "密集多头"
            else:  # cluster_short
                item_class = "cluster_short"
                edge_color = "#F44336"
                prefix = "📊"
                signal_type = "密集空头"

            dt_str = escape_html(s['detect_dt'].strftime('%m-%d %H:%M'))
            signal_detect_dt_str = escape_html(s['signal_detect_dt'].strftime('%m-%d %H:%M'))

            density = s.get('density_percent')
            density_txt = escape_html(f"{density:.3f}%" if density is not None else "--")

            # 计算涨跌幅
            try:
                if s['strategy'] in ['filtered_long', 'filtered_short']:
                    cluster_price = s.get('macd_cross_price', s['current_price'])
                else:
                    cluster_price = min(s['ma34'], s['ma170'], s['ma453'])
                price_change = ((s['current_price'] - cluster_price) / cluster_price) * 100
            except Exception:
                price_change = 0
            price_change_class = "change-up" if price_change > 0 else "change-down"
            price_change_arrow = "↑" if price_change > 0 else "↓"

            line = (
                f"<div class='item {item_class}'>"
                f"<a href='{symbol_link}' target='_blank' style='color: {edge_color};'>"
                f"<span class='symbol'>{prefix} {symbol_simple}</span> "
                f"<span class='timeframe'>[{tf.upper()}]</span> {signal_type}</a> "
                f"<div class='price-info'>"
                f"密集度: {density_txt} | 现价: {escape_html(f'{s['current_price']:.9f}')} | "
                f"<span class='{price_change_class}'>涨跌幅: {escape_html(f'{price_change:.2f}%')} {price_change_arrow}</span>"
                f"</div>"
                f"<div class='time-info'>检测: {signal_detect_dt_str}</div>"
                f"</div>"
            )
            lines.append(line)

        html = f"""
        <div id="latest-fixed-panel">
            <div class="hdr">₿₿₿₿₿₿ 最新信号（最多68条）</div>
            <div class="sub">总计: {len(items)} 条</div>
            {' '.join(lines)}
        </div>
        """
        st.session_state.right_panel_placeholder.markdown(html, unsafe_allow_html=True)

    except Exception as e:
        logging.error(f"渲染右侧栏失败: {str(e)}")
        # 尝试重新创建右侧栏
        st.session_state.right_panel_placeholder = None
        st.session_state.right_panel_css_injected = False
        st.rerun()


# ========== UI：标签页 ==========
def build_tabs():
    # 优化：将标签导航栏固定在页面底部中间位置 - 美化版
    st.markdown(
        """
        <style>
        .stTabs > div > div:first-child {
            position: fixed;
            bottom: 0;
            left: 50%;
            transform: translateX(-50%);
            z-index: 1000;
            background: linear-gradient(135deg, #f0f4f8 0%, #e3e9ef 100%);
            padding: 8px 16px;
            border-radius: 12px 12px 0 0;
            box-shadow: 0 -2px 10px rgba(0,0,0,0.08);
            transition: all 0.3s ease;
        }
        .stTabs > div > div:first-child:hover {
            box-shadow: 0 -4px 12px rgba(0,0,0,0.12);
        }
        .stTabs > div > div:last-child {
            margin-bottom: 60px; /* 为底部标签栏留出空间 */
        }
        /* 标签样式优化 */
        .stTabs [role="tab"] {
            background: transparent;
            color: #333;
            border: none;
            padding: 6px 12px;
            border-radius: 6px;
            transition: background 0.3s;
        }
        .stTabs [role="tab"]:hover {
            background: rgba(0,0,0,0.05);
        }
        .stTabs [aria-selected="true"] {
            background: #ffffff;
            color: #007bff;
            font-weight: 600;
            box-shadow: 0 2px 4px rgba(0,0,0,0.05);
        }
        </style>
        """,
        unsafe_allow_html=True
    )

    labels = []
    keys = []
    for tf in TIMEFRAMES:
        # 修改标签页为密多和密空
        labels.append(f"{tf.upper()}·密多")
        keys.append((tf, 'cluster_long'))
        labels.append(f"{tf.upper()}·密空")
        keys.append((tf, 'cluster_short'))
        labels.append(f"{tf.upper()}·筛选多")
        keys.append((tf, 'filtered_long'))
        labels.append(f"{tf.upper()}·筛选空")
        keys.append((tf, 'filtered_short'))

    tabs = st.tabs(labels)
    for i, k in enumerate(keys):
        with tabs[i]:
            container = st.container()
            placeholder = st.empty()
            st.session_state.result_containers[k] = {'container': container, 'placeholder': placeholder}


def update_tab_content(tf, strategy):
    container = st.session_state.result_containers[(tf, strategy)]['container']
    placeholder = st.session_state.result_containers[(tf, strategy)]['placeholder']
    with container:
        with placeholder.container():
            signals = st.session_state.valid_signals[(tf, strategy)][-100:][::-1]  # 保留最近100条，最新的在最上方
            if not signals:
                st.markdown("<div style='text-align: center; color: #757575; padding: 20px;'>暂无信号</div>",
                            unsafe_allow_html=True)
                return
            for s in signals:
                if strategy == 'cluster_long':
                    render_cluster_long_signal(tf, s)
                elif strategy == 'cluster_short':
                    render_cluster_short_signal(tf, s)
                elif strategy == 'filtered_long':
                    render_filtered_long_signal(tf, s)
                elif strategy == 'filtered_short':
                    render_filtered_short_signal(tf, s)


# ========== 处理与监控 ==========
def process_symbol_timeframe(exchange, symbol, timeframe, failed_symbols):
    out_cluster_long = []
    out_cluster_short = []
    out_filtered_long = []
    out_filtered_short = []
    try:
        ohlcvs = get_cached_ohlcv(exchange, symbol, timeframe, failed_symbols)
        if ohlcvs is None:
            return symbol, out_cluster_long, out_cluster_short, out_filtered_long, out_filtered_short
        data = process_data_all(ohlcvs)
        cluster_long_list, cluster_short_list = detect_cluster_signals_with_tracking(data, symbol, timeframe)
        filtered_long_list = detect_filtered_long_signals(data, symbol, timeframe)
        filtered_short_list = detect_filtered_short_signals(data, symbol, timeframe)
        for s in cluster_long_list:
            out_cluster_long.append(s)
        for s in cluster_short_list:
            out_cluster_short.append(s)
        for s in filtered_long_list:
            out_filtered_long.append(s)
        for s in filtered_short_list:
            out_filtered_short.append(s)
        return symbol, out_cluster_long, out_cluster_short, out_filtered_long, out_filtered_short
    except Exception as e:
        logging.debug(f"处理 {symbol}({timeframe}) 异常: {e}")
        return symbol, out_cluster_long, out_cluster_short, out_filtered_long, out_filtered_short


def monitor_symbols(api_key, api_secret):
    exchange = ccxt.binance({
        'apiKey': api_key,
        'secret': api_secret,
        'enableRateLimit': True,
        'timeout': 30000,
        'options': {
            'defaultType': 'future',  # 使用币安期货
        }
    })

    build_tabs()

    # 初始化WebSocket客户端
    if CONFIG.get('ws_enabled', True) and st.session_state.symbols_to_monitor:
        try:
            def ws_callback(data):
                data['self'] = st.session_state.ws_client
                handle_ws_message(data)

            st.session_state.ws_client = BinanceWebSocketClient(
                st.session_state.symbols_to_monitor,
                list(TIMEFRAMES.keys()),
                ws_callback
            )
            st.session_state.ws_client.connect()
            # 等待连接建立
            time.sleep(2)
        except Exception as e:
            logging.error(f"WebSocket客户端初始化失败: {e}")

    # 初始化右侧固定展示栏
    render_right_sidebar()

    st.sidebar.markdown("---")
    st.sidebar.subheader(f"待监控交易对（按成交量前{CONFIG['top_n_symbols']}）")
    if not st.session_state.symbols_to_monitor:
        st.session_state.symbols_to_monitor = get_valid_symbols(api_key, api_secret, CONFIG['top_n_symbols'])

    cols = st.sidebar.columns(4)
    syms = st.session_state.symbols_to_monitor
    per_col = max(1, len(syms) // 4)
    for i, c in enumerate(cols):
        start = i * per_col
        end = start + per_col
        if i == len(cols) - 1:
            end = len(syms)
        with c:
            for s in syms[start:end]:
                color = '#4CAF50' if s in st.session_state.failed_symbols else '#F44336'
                # 简化交易对名称显示
                simple_s = simplify_symbol(s)
                st.markdown(f"<span style='color:{color}; font-size: 0.9em;'>• {simple_s}</span>",
                            unsafe_allow_html=True)

    progress_bar = st.sidebar.progress(0)
    status_text = st.sidebar.empty()
    stats_container = st.sidebar.empty()

    # 更新WebSocket日志显示
    render_ws_logs()

    with ThreadPoolExecutor(max_workers=CONFIG.get('max_workers', 4)) as executor:
        while True:
            start_time = time.time()
            st.session_state.detection_round += 1
            new_signals = defaultdict(int)

            # 处理队列中的WS信号
            if st.session_state.ws_client:
                while True:
                    try:
                        msg = st.session_state.ws_client.signal_queue.get_nowait()
                        if msg[0] == 'process_kline':
                            process_kline_signal(msg[1], msg[2])
                    except queue.Empty:
                        break

            # 如果WebSocket未连接，尝试重新连接
            if CONFIG.get('ws_enabled',
                          True) and st.session_state.ws_client and not st.session_state.ws_client.connected:
                if st.session_state.ws_client.reconnect_count < st.session_state.ws_client.max_reconnect:
                    logging.info("尝试重新连接WebSocket")
                    try:
                        st.session_state.ws_client.connect()
                        time.sleep(3)  # 等待连接建立
                    except Exception as e:
                        logging.error(f"WebSocket重连失败: {e}")

            # 如果WebSocket已连接，使用更短的轮询间隔
            if st.session_state.ws_client and st.session_state.ws_client.connected:
                sleep_time = 5
            else:
                sleep_time = 45

            symbols = [s for s in st.session_state.symbols_to_monitor if s not in st.session_state.failed_symbols]
            if not symbols:
                time.sleep(sleep_time)
                continue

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

            # 改为逐个处理完成的任务
            for i, fut in enumerate(as_completed(futures)):
                progress = (i + 1) / max(1, len(futures))
                progress_bar.progress(progress)
                status_text.text(f"检测进度: {progress * 100:.1f}%")

                symbol, cluster_long_signals, cluster_short_signals, filtered_long_signals, filtered_short_signals = fut.result()

                # 立即处理每个任务的信号，实现实时展示（添加冷却检查）
                for sig in cluster_long_signals:
                    tf = sig['timeframe']
                    signal_id = generate_signal_id_cluster(sig['symbol'], tf, sig['detect_time'], 'long')

                    # 检查冷却窗口
                    if is_signal_in_cooldown(symbol, tf, 'cluster_long', sig['detect_time']):
                        continue

                    if signal_id not in st.session_state.shown_signals[(tf, 'cluster_long')]:
                        st.session_state.valid_signals[(tf, 'cluster_long')].append(sig)
                        st.session_state.shown_signals[(tf, 'cluster_long')].add(signal_id)
                        new_signals[(tf, 'cluster_long')] += 1
                        update_tab_content(tf, 'cluster_long')
                        _enqueue_latest(sig, tf, 'cluster_long', symbol, signal_id)
                        # 更新冷却时间
                        update_signal_cooldown(symbol, tf, 'cluster_long', sig['detect_time'])

                for sig in cluster_short_signals:
                    tf = sig['timeframe']
                    signal_id = generate_signal_id_cluster(sig['symbol'], tf, sig['detect_time'], 'short')

                    # 检查冷却窗口
                    if is_signal_in_cooldown(symbol, tf, 'cluster_short', sig['detect_time']):
                        continue

                    if signal_id not in st.session_state.shown_signals[(tf, 'cluster_short')]:
                        st.session_state.valid_signals[(tf, 'cluster_short')].append(sig)
                        st.session_state.shown_signals[(tf, 'cluster_short')].add(signal_id)
                        new_signals[(tf, 'cluster_short')] += 1
                        update_tab_content(tf, 'cluster_short')
                        _enqueue_latest(sig, tf, 'cluster_short', symbol, signal_id)
                        # 更新冷却时间
                        update_signal_cooldown(symbol, tf, 'cluster_short', sig['detect_time'])

                for sig in filtered_long_signals:
                    tf = sig['timeframe']
                    signal_id = generate_signal_id_filtered(sig['symbol'], tf, sig['detect_time'], 'long')

                    # 检查冷却窗口
                    if is_signal_in_cooldown(symbol, tf, 'filtered_long', sig['detect_time']):
                        continue

                    if signal_id not in st.session_state.shown_signals[(tf, 'filtered_long')]:
                        st.session_state.valid_signals[(tf, 'filtered_long')].append(sig)
                        st.session_state.shown_signals[(tf, 'filtered_long')].add(signal_id)
                        new_signals[(tf, 'filtered_long')] += 1
                        update_tab_content(tf, 'filtered_long')
                        _enqueue_latest(sig, tf, 'filtered_long', symbol, signal_id)
                        # 更新冷却时间
                        update_signal_cooldown(symbol, tf, 'filtered_long', sig['detect_time'])

                for sig in filtered_short_signals:
                    tf = sig['timeframe']
                    signal_id = generate_signal_id_filtered(sig['symbol'], tf, sig['detect_time'], 'short')

                    # 检查冷却窗口
                    if is_signal_in_cooldown(symbol, tf, 'filtered_short', sig['detect_time']):
                        continue

                    if signal_id not in st.session_state.shown_signals[(tf, 'filtered_short')]:
                        st.session_state.valid_signals[(tf, 'filtered_short')].append(sig)
                        st.session_state.shown_signals[(tf, 'filtered_short')].add(signal_id)
                        new_signals[(tf, 'filtered_short')] += 1
                        update_tab_content(tf, 'filtered_short')
                        _enqueue_latest(sig, tf, 'filtered_short', symbol, signal_id)
                        # 更新冷却时间
                        update_signal_cooldown(symbol, tf, 'filtered_short', sig['detect_time'])

                # 每个任务后立即刷新右侧栏
                render_right_sidebar()

            # 更新WebSocket日志显示
            render_ws_logs()

            # 本轮结束后更新统计信息
            if st.session_state.ws_client:
                ws_status = "🟢🟢🟢 已连接" if st.session_state.ws_client.connected else "🔴🔴 未连接"
                reconnect_info = f"重连: {st.session_state.ws_client.reconnect_count}/{st.session_state.ws_client.max_reconnect}"
            else:
                ws_status = "未初始化"
                reconnect_info = ""

            stats_container.markdown(
                f"<div style='background: #f0f4f8; padding: 8px; border-radius: 6px; color: #333;'>"
                f"轮次: {st.session_state.detection_round} | 新信号: {dict(new_signals)} | "
                f"失败: {len(st.session_state.failed_symbols)} | {ws_status} | {reconnect_info}"
                f"</div>",
                unsafe_allow_html=True
            )

            elapsed = time.time() - start_time
            sleep_time = max(sleep_time - elapsed, 1)
            time.sleep(sleep_time)


# ========== 入口：侧栏参数 ==========
def main():
    # 注入全局CSS美化 - 柔和护眼主题，简单高效
    st.markdown("""
        <style>
        /* 全局主题：柔和蓝灰调，护眼，简单高效 */
        :root {
            --primary-color: #007bff;
            --background-color: #f6f8fa;
            --text-color: #333333;
            --secondary-background: #ffffff;
            --border-color: #e0e0e0;
        }
        .stApp {
            background: var(--background-color);
            color: var(--text-color);
            font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, Helvetica, Arial, sans-serif;
        }
        /* 标题美化 */
        h1 {
            color: var(--primary-color);
            text-align: center;
            font-size: 1.8em;
            margin-bottom: 20px;
            text-shadow: 0 1px 2px rgba(0,0,0,0.1);
        }
        /* 侧栏美化 */
        .css-1lcbmhc {  /* 侧栏容器 */
            background: linear-gradient(135deg, #ffffff 0%, #f0f4f8 100%);
            border-right: 1px solid var(--border-color);
            padding: 20px;
            border-radius: 0 12px 0 0;
        }
        .stSidebar h2, .stSidebar h3 {
            color: var(--primary-color);
            font-size: 1.1em;
            margin-top: 20px;
        }
        /* 输入框和按钮美化 */
        .stNumberInput input, .stTextInput input, .stSelectbox div {
            border-radius: 6px;
            border: 1px solid var(--border-color);
        }
        .stButton > button {
            background: var(--primary-color);
            color: white;
            border-radius: 6px;
            border: none;
        }
        </style>
        """, unsafe_allow_html=True)

    # 初始化声音权限
    init_audio_permissions()

    st.title('币安平台监控系统 - 三均线密集信号检测与筛选')
    st.sidebar.header('运行参数（可调整）')

    # 密集阈值配置 - 每个时间框架单独设置
    st.sidebar.subheader('三均线密集阈值配置（%）')
    CONFIG['density_threshold_pct_by_tf']['1m'] = st.sidebar.number_input(
        '1m级别', min_value=0.01, max_value=5.0, value=0.13, step=0.01, key='density_1m')
    CONFIG['density_threshold_pct_by_tf']['5m'] = st.sidebar.number_input(
        '5m级别', min_value=0.01, max_value=5.0, value=0.31, step=0.01, key='density_5m')
    CONFIG['density_threshold_pct_by_tf']['30m'] = st.sidebar.number_input(
        '30m级别', min_value=0.01, max_value=5.0, value=1.68, step=0.01, key='density_30m')

    # MACD参数配置
    st.sidebar.subheader('MACD参数配置')
    CONFIG['macd_fast'] = st.sidebar.number_input(
        'MACD快线周期', min_value=5, max_value=20, value=12, step=1, key='macd_fast')
    CONFIG['macd_slow'] = st.sidebar.number_input(
        'MACD慢线周期', min_value=15, max_value=50, value=26, step=1, key='macd_slow')
    CONFIG['macd_signal'] = st.sidebar.number_input(
        'MACD信号线周期', min_value=5, max_value=20, value=9, step=1, key='macd_signal')

    # 买卖点跟踪参数
    st.sidebar.subheader('买卖点跟踪参数')
    CONFIG['max_trade_points'] = st.sidebar.number_input(
        '最大买卖点数量', min_value=1, max_value=10, value=3, step=1, key='max_trade_points')
    CONFIG['recent_bars_for_cross'] = st.sidebar.number_input(
        'MACD交叉检测窗口', min_value=1, max_value=10, value=3, step=1, key='recent_bars_for_cross')

    # 新增：三均线密集MACD交叉最新窗口参数
    st.sidebar.subheader('三均线密集MACD交叉参数')
    CONFIG['cluster_macd_cross_recent_bars'] = st.sidebar.number_input(
        '三均线密集MACD交叉最新窗口', min_value=1, max_value=10, value=3, step=1,
        help='三均线密集MACD交叉必须发生在最新的几根K线之内',
        key='cluster_macd_cross_recent_bars')

    # 新增筛选条件参数
    st.sidebar.subheader('筛选条件参数')
    CONFIG['cross_lookback_window'] = st.sidebar.number_input(
        '金叉/死叉检测窗口', min_value=10, max_value=200, value=168, step=1, key='cross_lookback_window')
    CONFIG['cross_unique_window'] = st.sidebar.number_input(
        '金叉/死叉唯一性检测窗口', min_value=100, max_value=1000, value=513, step=1, key='cross_unique_window')

    # 新增：筛选MACD交叉最新窗口参数
    CONFIG['filtered_macd_cross_recent_bars'] = st.sidebar.number_input(
        '筛选MACD交叉最新窗口', min_value=1, max_value=10, value=3, step=1,
        help='MACD第一次交叉必须发生在最新的几根K线之内',
        key='filtered_macd_cross_recent_bars')

    CONFIG['filtered_long_density_threshold_pct_by_tf']['1m'] = st.sidebar.number_input(
        '筛选多头1m密集度阈值（%）', min_value=0.01, max_value=5.0, value=1.68, step=0.01, key='filtered_long_1m')
    CONFIG['filtered_long_density_threshold_pct_by_tf']['5m'] = st.sidebar.number_input(
        '筛选多头5m密集度阈值（%）', min_value=0.01, max_value=25.0, value=8.68, step=0.01, key='filtered_long_5m')
    CONFIG['filtered_long_density_threshold_pct_by_tf']['30m'] = st.sidebar.number_input(
        '筛选多头30m密集度阈值（%）', min_value=0.01, max_value=25.0, value=18.68, step=0.01, key='filtered_long_30m')
    CONFIG['filtered_short_density_threshold_pct_by_tf']['1m'] = st.sidebar.number_input(
        '筛选空头1m密集度阈值（%）', min_value=0.01, max_value=5.0, value=1.68, step=0.01, key='filtered_short_1m')
    CONFIG['filtered_short_density_threshold_pct_by_tf']['5m'] = st.sidebar.number_input(
        '筛选空头5m密集度阈值（%）', min_value=0.01, max_value=25.0, value=8.68, step=0.01, key='filtered_short_5m')
    CONFIG['filtered_short_density_threshold_pct_by_tf']['30m'] = st.sidebar.number_input(
        '筛选空头30m密集度阈值（%）', min_value=0.01, max_value=25.0, value=18.68, step=0.01, key='filtered_short_30m')

    # 新增信号冷却窗口参数
    st.sidebar.subheader('信号冷却参数')
    CONFIG['signal_cooldown_bars'] = st.sidebar.number_input(
        '信号冷却窗口（K线根数）', min_value=0, max_value=50, value=9, step=1,
        help='同一交易对的两个信号之间低于此数量的K线单位不再次播报，避免MA34细微波动造成的信号杂波',
        key='signal_cooldown_bars')

    st.sidebar.subheader('其他配置')
    CONFIG['cluster_recent_bars'] = st.sidebar.number_input(
        '密集最近判定窗口（X）', min_value=1, max_value=500, value=168, step=1, key='cluster_recent_bars')
    CONFIG['cluster_check_window'] = st.sidebar.number_input(
        '密集检查窗口（Y）', min_value=100, max_value=1000, value=315, step=1, key='cluster_check_window')
    CONFIG['top_n_symbols'] = st.sidebar.number_input(
        '监控交易对数量', min_value=10, max_value=1000, value=300, step=10, key='top_n_symbols')
    CONFIG['max_workers'] = st.sidebar.number_input(
        '最大线程数', min_value=1, max_value=9, value=3, step=1, key='max_workers')
    CONFIG['play_sound'] = st.sidebar.checkbox('播放警报声音', value=True, key='play_sound')
    CONFIG['ws_enabled'] = st.sidebar.checkbox('启用WebSocket', value=True, key='ws_enabled')

    # 新增：声音测试按钮
    test_sound_btn = st.sidebar.button('测试声音提示', key="test_sound")
    if test_sound_btn:
        play_alert_sound(test_mode=True)

    st.sidebar.subheader('API & 控制')
    api_key = st.sidebar.text_input('币安 API Key', value=API_KEY)
    api_secret = st.sidebar.text_input('币安 API Secret', value=API_SECRET, type='password')
    start_btn = st.sidebar.button('开始监控', key="start_monitor")

    if start_btn:
        if not api_key or not api_secret:
            st.sidebar.error('请填写 API Key/Secret')
            return
        with st.spinner('正在加载交易对数据...'):
            st.session_state.symbols_to_monitor = get_valid_symbols(api_key, api_secret, CONFIG['top_n_symbols'])
            # 初始化最后处理时间
            for symbol in st.session_state.symbols_to_monitor:
                for tf in TIMEFRAMES:
                    st.session_state.last_processed[symbol][tf] = 0
            # 初始化最佳转折点记录
            best_turnaround_points.clear()
            # 初始化信号冷却跟踪器
            st.session_state.signal_cooldown_tracker.clear()
            # 初始化密集信号跟踪器
            st.session_state.cluster_tracking.clear()

        # 启动监控
        monitor_symbols(api_key, api_secret)
    else:
        st.info('配置完成后点击侧栏的【开始监控】按钮以启动检测。')


if __name__ == '__main__':
    main()