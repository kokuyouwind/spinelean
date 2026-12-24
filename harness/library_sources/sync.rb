# Mutex・Queue・SizedQueue・ConditionVariable・Monitor を、spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-sync-classes.md）。
# 動いているスレッドはいつも1本なので、ほかのスレッドを待つところは対象外で止め、時間切れは待たずに起こす。
# `__SR_ME__` はいまのスレッド（Thread を使わないファイルでは true）。1行に1つの文だけを書く。
class Thread__sr_Mutex
  def __sr_library = nil
  def initialize
    @owner = nil
  end
  # ロックしたまま終わったスレッドの Mutex は、CRuby がロックを外す
  def __sr_holder
    @owner = nil unless @owner.nil? || __SR_ALIVE__
    @owner
  end
  def lock
    h = __sr_holder
    raise(ThreadError, "deadlock; recursive locking") if __SR_ME__.equal?(h)
    __sr_out_of_model("a Mutex held by another Thread") unless h.nil?
    @owner = __SR_ME__
    self
  end
  def try_lock
    return false unless __sr_holder.nil?
    @owner = __SR_ME__
    true
  end
  def unlock
    __sr_check(__sr_holder)
    @owner = nil
    self
  end
  def __sr_check(h)
    raise(ThreadError, "Attempt to unlock a mutex which is not locked") if h.nil?
    raise(ThreadError, "Attempt to unlock a mutex which is locked by another thread/fiber") unless __SR_ME__.equal?(h)
  end
  def locked? = !__sr_holder.nil?
  def owned? = __SR_ME__.equal?(@owner)
  def synchronize
    raise(ThreadError, "must be called with a block") unless block_given?
    lock
    begin
      yield
    ensure
      unlock
    end
  end
  def sleep(timeout = nil)
    Sync__sr.interval(timeout)
    __sr_check(__sr_holder)
    __sr_out_of_model("Mutex#sleep that waits for another Thread") if timeout.nil?
    nil
  end
end

class Thread__sr_ConditionVariable
  def __sr_library = nil
  def signal = self
  def broadcast = self
  def wait(mutex, timeout = nil)
    __sr_out_of_model("ConditionVariable#wait with something other than a Mutex") unless mutex.is_a?(Thread__sr_Mutex)
    mutex.sleep(timeout)
  end
end

class Thread__sr_Queue
  def __sr_library = nil
  def initialize(items = nil)
    __SR_ME__
    @items = items.nil? ? [] : Sync__sr.items(items)
    @closed = false
  end
  def push(x)
    raise(ClosedQueueError, "queue closed") if @closed
    @items.push(x)
    self
  end
  def enq(x) = push(x)
  def pop(non_block = false) = __sr_pop(non_block, nil)
  def shift(non_block = false) = __sr_pop(non_block, nil)
  def deq(non_block = false) = __sr_pop(non_block, nil)
  def __sr_pop(non_block, timeout)
    raise(ArgumentError, "can't set a timeout if non_block is enabled") if non_block && !timeout.nil?
    Sync__sr.seconds(timeout)
    return @items.shift unless @items.empty?
    raise(ThreadError, "queue empty") if non_block
    return nil if @closed
    __sr_out_of_model("Queue#pop on an empty queue (waits for another thread)") if timeout.nil?
    nil
  end
  def __sr_push(x, count, non_block, timeout) = raise(ArgumentError, "wrong number of arguments (given #{count + 1}, expected 1)")
  def size = @items.size
  def length = @items.size
  def empty? = @items.empty?
  def clear
    @items.clear
    self
  end
  def close
    @closed = true
    self
  end
  def closed? = @closed
  def num_waiting = 0
end

class Thread__sr_SizedQueue < Thread__sr_Queue
  def __sr_library = nil
  def initialize(max)
    __SR_ME__
    @items = []
    @closed = false
    @max = Sync__sr.size(max)
  end
  def max = @max
  def max=(n)
    @max = Sync__sr.size(n)
  end
  def push(x, non_block = false) = __sr_push(x, 1, non_block, nil)
  def enq(x, non_block = false) = __sr_push(x, 1, non_block, nil)
  def __sr_push(x, count, non_block, timeout)
    raise(ArgumentError, "can't set a timeout if non_block is enabled") if non_block && !timeout.nil?
    Sync__sr.seconds(timeout)
    if @items.size >= @max
      raise(ThreadError, "queue full") if non_block
      return nil if !timeout.nil? && timeout == 0
      raise(ClosedQueueError, "queue closed") if @closed
      __sr_out_of_model("SizedQueue#push on a full queue (waits for another thread)") if timeout.nil?
      return nil
    end
    raise(ClosedQueueError, "queue closed") if @closed
    @items.push(x)
    self
  end
end

class Monitor
  def __sr_library = nil
  def initialize
    @count = 0
    @owner = nil
  end
  def __sr_other? = @count > 0 && !__SR_ME__.equal?(@owner)
  # 持ったまま終わったスレッドの Monitor は、対象外にする
  def __sr_ended
    __sr_out_of_model("a Monitor held by a Thread that has ended") if __sr_other? && !__SR_ALIVE__
  end
  def enter
    __sr_out_of_model("a Monitor held by another Thread") if __sr_other?
    @owner = __SR_ME__
    @count += 1
    nil
  end
  def exit
    mon_check_owner
    @count -= 1
    nil
  end
  def try_enter
    __sr_ended
    return false if __sr_other?
    enter
    true
  end
  def synchronize
    enter
    begin
      yield
    ensure
      self.exit
    end
  end
  def mon_enter = enter
  def mon_exit = self.exit
  def mon_try_enter = try_enter
  def try_mon_enter = try_enter
  def mon_synchronize
    enter
    begin
      yield
    ensure
      self.exit
    end
  end
  def mon_locked?
    __sr_ended
    @count > 0
  end
  def mon_owned? = @count > 0 && __SR_ME__.equal?(@owner)
  def mon_check_owner
    __sr_ended
    raise(ThreadError, "current fiber not owner") if @count == 0 || __sr_other?
    nil
  end
  def new_cond = MonitorMixin__sr_ConditionVariable.new(self)
end

class MonitorMixin__sr_ConditionVariable
  def __sr_library = nil
  def initialize(monitor)
    @monitor = monitor
  end
  def wait(timeout = nil)
    @monitor.mon_check_owner
    Sync__sr.interval(timeout)
    __sr_out_of_model("MonitorMixin::ConditionVariable#wait that waits for another Thread") if timeout.nil?
    false
  end
  def wait_while
    while yield
      wait
    end
  end
  def wait_until
    until yield
      wait
    end
  end
  def signal
    @monitor.mon_check_owner
    __sr_signaled
  end
  def broadcast
    @monitor.mon_check_owner
    __sr_signaled
  end
  def __sr_signaled = Thread__sr_ConditionVariable.new
end

module MonitorMixin
  def __sr_library = nil
  def __sr_monitor = @mon_data ||= Monitor.new
  def mon_enter = __sr_monitor.enter
  def mon_exit = __sr_monitor.mon_exit
  def mon_try_enter = __sr_monitor.try_enter
  def try_mon_enter = __sr_monitor.try_enter
  def mon_locked? = __sr_monitor.mon_locked?
  def mon_owned? = __sr_monitor.mon_owned?
  def mon_synchronize
    __sr_monitor.enter
    begin
      yield
    ensure
      __sr_monitor.mon_exit
    end
  end
  def synchronize
    __sr_monitor.enter
    begin
      yield
    ensure
      __sr_monitor.mon_exit
    end
  end
  def new_cond = MonitorMixin__sr_ConditionVariable.new(__sr_monitor)
end

module Sync__sr
  # Mutex#sleep の秒数
  def self.interval(t)
    return nil if t.nil?
    if t.is_a?(Float)
      raise(RangeError, "NaN out of Time range") if t.nan?
      raise(RangeError, "Inf out of Time range") if t.infinite? == 1
    elsif t.is_a?(Integer)
      __sr_out_of_model("an interval of this size") if t > 1000000000
    elsif !t.is_a?(Rational)
      __sr_known(t)
      raise(TypeError, "can't convert #{t.class} into time interval")
    end
    raise(ArgumentError, "time interval must not be negative") if t < 0
  end
  # Queue の timeout:
  def self.seconds(t)
    return nil if t.nil? || t.is_a?(Integer) || t.is_a?(Rational)
    if t.is_a?(Float)
      __sr_out_of_model("a timeout of NaN or Infinity") if t.nan? || t.infinite?
      return nil
    end
    raise(TypeError, "no implicit conversion to float from string") if t.is_a?(String)
    raise(TypeError, "no implicit conversion to float from #{t}") if t == true || t == false
    __sr_known(t)
    raise(TypeError, "can't convert #{t.class} into Float")
  end
  # SizedQueue の大きさ
  def self.size(n)
    n = n.to_i if n.is_a?(Rational)
    if n.is_a?(Float)
      __sr_out_of_model("a queue size of NaN or Infinity") if n.nan? || n.infinite?
      n = n.to_i
    elsif !n.is_a?(Integer)
      raise(TypeError, "no implicit conversion from nil to integer") if n.nil?
      raise(TypeError, "no implicit conversion of #{n} into Integer") if n == true || n == false
      __sr_known(n)
      raise(TypeError, "no implicit conversion of #{n.class} into Integer")
    end
    raise(RangeError, "bignum too big to convert into 'long'") if n.bit_length > 63
    raise(ArgumentError, "queue size must be positive") if n <= 0
    n
  end
  # Queue.new に渡した最初の中身
  def self.items(xs)
    return xs + [] if xs.is_a?(Array)
    return xs.to_a if xs.is_a?(Hash) || xs.is_a?(Range)
    if xs.respond_to?(:to_a)
      ys = xs.to_a
      __sr_out_of_model("to_a that does not return an Array") unless ys.is_a?(Array)
      return ys + []
    end
    __sr_known(xs)
    raise(TypeError, "can't convert #{xs.class} into Array")
  end
  # 変換のメソッドを持たないとわかる値だけを通す
  def self.__sr_known(x)
    __sr_out_of_model("a conversion of this value") unless x.nil? || x == true || x == false || x.is_a?(String) || x.is_a?(Symbol) || x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Array) || x.is_a?(Hash)
  end
end
