# はじめの呼び出しで、自分を define_singleton_method で定義し直すクラスの関数。下のクラスは、いちばん近い上のクラスのものを使う
class Registry
  def self.table
    map = {}
    define_singleton_method(:table) { map }
    map[:owner] = name
    map
  end
end
class Users < Registry; end
class Admins < Users; end

Users.table[:x] = 1
Admins.table[:y] = 2
p Users.table, Admins.table, Registry.table
p Admins.table.equal?(Users.table), Registry.table.equal?(Users.table)

module Counter
  def ticks
    n = 10
    define_singleton_method(:ticks) { n += 1 }
    n
  end
end
class Clock
  extend Counter
end
class Alarm < Clock; end
p Alarm.ticks, Clock.ticks, Clock.ticks, Alarm.ticks, Clock.ticks
