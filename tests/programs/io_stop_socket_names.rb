# Socket という名前の自作のクラスと、本物のソケット
require "socket"
module Cable
  class Socket
    def x = 1
  end
  def self.made = "cable"
end
s = TCPServer.new("127.0.0.1", 0)
p Cable.made, Cable::Socket.new.x, s.closed?
s.close
