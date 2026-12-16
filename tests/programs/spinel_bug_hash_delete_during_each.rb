# spinel-bug: reports/2026-12-17-hash-delete-during-each.md
# 繰り返しの間の Hash#delete（docs/decisions/2026-12-17-hash-delete-during-each.md）。CRuby 4.0.4 は消した組に印をつけて、
# 繰り返しはそれを飛ばして続ける（まだ渡していない組を消せば飛ばし、いまの組を消しても次の組に進む）。
# Spinel は組を詰めるので、いまの組を消すと次の組を飛ばし（[1, 2, 4]・[1, 3]）、Observable の通知の途中で自分を外すと、
# 次の観測する側に通知しない
h = {1 => :a, 2 => :b, 3 => :c, 4 => :d}
seen = []
h.each { |k, v| seen << k; h.delete(k) if k == 2 }
p seen, h
h = {1 => :a, 2 => :b, 3 => :c, 4 => :d}
seen = []
h.each { |k, v| seen << k; h.delete(3) if k == 1 }
p seen, h
h = {1 => :a, 2 => :b, 3 => :c}
seen = []
h.each { |k, v| seen << k; h.delete(k) }
p seen, h
h = {"x" => 1, "y" => 2, "z" => 3}
p h.map { |k, v| h.delete("x") if k == "y"; k }, h
h = {1 => 1, 2 => 2, 3 => 3, 4 => 4}
seen = []
p h.delete_if { |k, v| seen << k; h.delete(k + 1) if k == 1; k == 3 }, seen
h = {a: 1, b: 2}
begin
  h.each { |k, v| h.delete(:a); h[:a] = 3 }
rescue RuntimeError => e
  p e.message, h
end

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

  def changed(state=true)
    @observer_state = state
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
end

# 1回だけ通知を受けて、自分（または victim）を外す
class Once
  def initialize(name, out, victim)
    @name = name
    @out = out
    @victim = victim
    @calls = 0
  end

  def update(t)
    @calls += 1
    @out << @name
    t.delete_observer(@victim || self)
  end
end

out = []
t = Ticker.new
t.add_observer(Once.new("a", out, nil))
t.add_observer(Once.new("b", out, nil))
t.changed
t.notify_observers(t)
p out
t.changed
p t.notify_observers(t)
d = Once.new("d", out, nil)
t.add_observer(Once.new("x", out, d))
t.add_observer(Once.new("c", out, nil))
t.add_observer(d)
t.changed
t.notify_observers(t)
p out
t.changed
t.notify_observers(t)
p out
