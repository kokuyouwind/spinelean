# SizedQueue・ConditionVariable・Monitor・MonitorMixin と、Queue の timeout:（docs/decisions/2026-12-25-sync-classes.md）
require "monitor"

def try
  yield
rescue ThreadError, ArgumentError, ClosedQueueError => e
  "#{e.class}: #{e.message}"
end

class Account
  include MonitorMixin
  attr_reader :balance

  def initialize(balance)
    super()
    @balance = balance
    @changed = new_cond
  end

  def deposit(x)
    synchronize do
      @balance += x
      @changed.broadcast
      @balance
    end
  end

  # 中でもう1度同じロックに入る
  def move(x, to)
    synchronize do
      return :short if @balance < x

      deposit(-x)
      to.deposit(x)
    end
  end
end

q = SizedQueue.new(2)
q << :a
p q.push(:b, timeout: 0).equal?(q), q.push(:c, timeout: 0), q.push(:c, timeout: 0.001)
p try { q.push(:c, true) }
p q.pop, q.size, q.max
q.max = 1
p try { q.push(:d, true) }
q.close
p q.pop, q.pop, try { q << 1 }
p q.class, q.is_a?(Queue), SizedQueue === q

r = Queue.new([1])
p r.pop(timeout: 1), r.pop(timeout: 0.001)
p try { r.pop(true, timeout: 1) }

m = Mutex.new
c = ConditionVariable.new
p try { c.wait(m, 0) }
m.synchronize { p c.wait(m, 0).class, m.owned? }
p c.signal.equal?(c), m.locked?

a = Account.new(10)
b = Account.new(0)
p a.move(4, b), a.move(40, b), a.balance, b.balance
p Thread.new { a.deposit(1) }.value, a.mon_locked?
p try { a.mon_exit }
