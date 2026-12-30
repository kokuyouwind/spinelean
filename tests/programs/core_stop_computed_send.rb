# 自作の send と、クラスの `===`。名前を計算した send
class Socket2
  def send(data) = [:sent, data]
end
class Conf
  attr_accessor :col
end
class Never
  def self.===(_) = false
end
def set(o, k, v) = o.send("#{k}=", v)
objs = [Socket2.new, Conf.new, Never.new]
c = objs[ARGV.size + 1]
set(c, :col, 7)
p c.col, objs[ARGV.size].send("col"), (Never === objs[2])
