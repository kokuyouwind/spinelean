# Spinel の packages/observer/observer.rb（2026.10.25、2814693f6。ruby/observer 0.1.2 をそのまま取り込んだもの。
# Ruby のライセンスか 2 条項 BSD ライセンス、Copyright Yukihiro Matsumoto）の Observable を、メソッドの本体は書き換えずに
# 写したもの（長いコメントと VERSION を省いた）。観測する側は、Spinel のテスト test/observer_notify.rb・observer_changed.rb の
# Watcher・Log と同じ働きのクラスを、オブジェクトの同一性を持つ（ヒープに置く）形で書いた（docs/decisions/2026-12-16-rest-setter.md）。
# 仕様: lean/SpinelSem/Specs/Observable.lean（通知は changed のときだけ、登録した順に1回ずつ）
module Observable
  def add_observer(observer, func=:update)
    @observer_peers = {} unless defined? @observer_peers
    unless observer.respond_to? func
      raise NoMethodError, "observer does not respond to `#{func}'"
    end
    @observer_peers[observer] = func
  end

  def delete_observer(observer)
    @observer_peers.delete observer if defined? @observer_peers
  end

  def delete_observers
    @observer_peers.clear if defined? @observer_peers
  end

  def count_observers
    if defined? @observer_peers
      @observer_peers.size
    else
      0
    end
  end

  def changed(state=true)
    @observer_state = state
  end

  def changed?
    if defined? @observer_state and @observer_state
      true
    else
      false
    end
  end

  def notify_observers(*arg)
    if defined? @observer_state and @observer_state
      if defined? @observer_peers
        @observer_peers.each do |k, v|
          k.__send__(v, *arg)
        end
      end
      @observer_state = false
    end
  end
end

class Ticker
  include Observable

  def tick(*args)
    changed
    notify_observers(*args)
  end
end

class Watcher
  def initialize(name, out)
    @name = name
    @out = out
    @count = 0
  end

  def count
    @count
  end

  def update(*args)
    @count += 1
    @out << [@name, args]
  end

  def deliver(item)
    @out << [@name, :deliver, item]
  end
end

class Stock
  include Observable

  attr_reader :price

  def initialize(price)
    @price = price
  end

  def price=(value)
    changed if value != @price
    @price = value
    notify_observers(self, value)
  end
end

# 通知を1回受けると、自分を観測する側から外す（通知の途中の delete_observer。docs/decisions/2026-12-17-observer-unsubscribe.md）
class Quitter
  def initialize(subject, out)
    @subject = subject
    @out = out
    @calls = 0
  end

  def update(*args)
    @calls += 1
    @out << args
    @subject.delete_observer(self)
  end
end

# 通知を受けると、観測する側 @target の呼ぶメソッドを :deliver に変える（通知の途中の add_observer で、既にある組の値を書き換える。
# docs/decisions/2026-12-17-observer-switch.md）
class Switcher
  def initialize(subject, target, out)
    @subject = subject
    @target = target
    @out = out
    @calls = 0
  end

  def update(*args)
    @calls += 1
    @out << [:switch, args]
    @subject.add_observer(@target, :deliver)
  end
end

# 通知を受けると、まだ登録していない観測する側 @recruit を足そうとする（通知の途中の add_observer で新しいキーを足すので、
# Hash の繰り返しの間の挿入として RuntimeError で抜ける。docs/decisions/2026-12-18-observer-recruit.md）。
# Spinel は例外にしてもキーを残す（reports/2026-12-02-hash-each-add-key-kept.md）ので、ここでは抜けた後の観測する側の数を出さない
class Recruiter
  def initialize(subject, recruit)
    @subject = subject
    @recruit = recruit
    @calls = 0
  end

  def update(*args)
    @calls += 1
    @subject.add_observer(@recruit)
  end
end

class Log
  def initialize
    @lines = []
    @last = nil
  end

  def update(stock, value)
    @last = stock
    @lines << "price #{value}"
  end

  def lines
    @lines
  end
end

out = []
ticker = Ticker.new
p ticker.count_observers
w1 = Watcher.new("w1", out)
w2 = Watcher.new("w2", out)
p ticker.add_observer(w1)
p ticker.count_observers
ticker.tick("test", 123)
ticker.add_observer(w2)
p ticker.count_observers
ticker.tick(42)
ticker.tick
p out
p ticker.delete_observer(w1).inspect
ticker.tick(:cats)
p out.last, w1.count, w2.count
ticker.add_observer(w1, :deliver)
ticker.tick(7)
p out.last(2)
p ticker.add_observer(w2, :deliver)
p ticker.count_observers
ticker.notify_observers(1)
p ticker.changed?
ticker.changed
p ticker.changed?
ticker.notify_observers(2)
p out.last(2)
ticker.delete_observers
p ticker.count_observers
ticker.tick("nope")
p out.size
begin
  ticker.add_observer(Log.new, :missing)
rescue NoMethodError => e
  p e.message
end

s = Stock.new(10)
p s.changed?
log = Log.new
s.add_observer(log)
s.price = 10
s.price = 12
s.price = 12
s.price = 9
p log.lines
p s.changed?
p s.changed
p s.changed?
p s.changed(false)
p s.changed?
p s.notify_observers(s, 0)
p log.lines.size
s.changed
p s.notify_observers(s, 1)
p s.changed?, log.lines.last
p(s.price = 20)
p log.lines.last

out2 = []
t2 = Ticker.new
w3 = Watcher.new("w3", out2)
t2.add_observer(w3)
t2.add_observer(Quitter.new(t2, out2))
t2.tick(1)
p t2.count_observers
t2.tick(2)
p out2

out3 = []
t3 = Ticker.new
w4 = Watcher.new("w4", out3)
t3.add_observer(Switcher.new(t3, w4, out3))
t3.add_observer(w4)
t3.tick(1)
p out3

out4 = []
t4 = Ticker.new
w5 = Watcher.new("w5", out4)
w6 = Watcher.new("w6", out4)
w7 = Watcher.new("w7", out4)
t4.add_observer(w5)
t4.add_observer(Recruiter.new(t4, w7))
t4.add_observer(w6)
begin
  t4.tick(1)
rescue RuntimeError => e
  p e.message
end
p out4, t4.changed?
