# Thread に足したメソッドが、待たずに生きているかを聞く
class Thread
  def lab = alive? ? "live" : "dead"
end
t = Thread.new { 3 }
p t.lab
t.join
