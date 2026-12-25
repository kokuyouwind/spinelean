# 同じプログラムの中でつなぐソケット（docs/decisions/2026-12-25-program-sockets.md）。つながる相手はこのプログラムだけで、
# ポートの番号は結果に出さない。
require "socket"

server = TCPServer.new("127.0.0.1", 0)
client = TCPSocket.new("127.0.0.1", server.addr[1])
peer = server.accept
p client.class, peer.peeraddr[3], peer.peeraddr[1] == client.addr[1]

client.puts "one", 2
client.write("tail")
client.close_write
p peer.gets, peer.read
p peer.recv(4)
peer << "bye"
peer.close
p client.read, client.eof?
client.close
server.close
begin
  client.read
rescue IOError => e
  puts e.message
end

# 受け取った行に答えて、必ず閉じる
def answer(io)
  io.write(io.gets + "ok\n")
ensure
  io.close
end

c, d = UNIXSocket.pair
c.write("ping\n")
answer(d)
p c.read, d.closed?

a, b = UNIXSocket.pair
a.send("hello", 0)
p b.recv(2, Socket::MSG_PEEK), b.recv(10)
p b.recv_nonblock(1, exception: false)
p IO.select([b], nil, nil, 0)
a.close
p b.read

u = UDPSocket.new
u.bind("127.0.0.1", 0)
v = UDPSocket.new
v.connect("127.0.0.1", u.addr[1])
v.send("first", 0)
v.send("second", 0)
p u.recv(3), u.recvfrom(100)[0]
p Socket.unpack_sockaddr_in(Socket.sockaddr_in(80, "127.0.0.1"))
p Addrinfo.tcp("127.0.0.1", 80).inspect_sockaddr
