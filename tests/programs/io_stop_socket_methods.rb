# BasicSocket に足したメソッド
require "socket"
class BasicSocket
  def plus(x) = x + 1
end
s = TCPServer.new("127.0.0.1", 0)
p s.plus(1)
s.close
