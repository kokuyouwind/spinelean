# Time の複合代入と Float の秒（docs/decisions/2026-12-20-semantics-fixes-0-2-0.md）
t = Time.at(0).utc
t += 86400
p t.day
t -= 3600
p [t.day, t.hour]
t += 0.5
p t.usec
t -= 0.25
p [t.sec, t.usec]
class Clock
  def initialize = @t = Time.at(0).utc
  def tick(n)
    @t += n
    self
  end
  def hour = @t.hour
end
p Clock.new.tick(3600).tick(7200).hour
