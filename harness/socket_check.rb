#!/usr/bin/env ruby
# frozen_string_literal: true

# ソケットを代わりのクラスにする書き換え（harness/source_rewrite_sockets.rb）のランダムな差分テスト（CRuby・Spinel・意味論）。
# つなぐ相手は同じプログラムの中だけ（127.0.0.1 と、作業用の場所の UNIX ソケット）。ポートの番号は動かすたびに違うので、結果に出さない。
# 読む長さは、書いてある長さより長くしない（足りないと CRuby は待ち続ける）か、書く側を閉じてからにする。
#
#   $CRUBY harness/socket_check.rb [--seed N] [--count N]

require "optparse"
require_relative "ast"
require_relative "runners"
require_relative "random_compare"

class SocketProgram
  WORDS = ['"ab\n"', '"xyz"', '"é"', '"a\0b"', '"1\n2\n3"', '"\n"', '""', "12", "nil", ":q"].freeze
  SIZES = { '"ab\n"' => 3, '"xyz"' => 3, '"é"' => 2, '"a\0b"' => 3, '"1\n2\n3"' => 5, '"\n"' => 1, '""' => 0, "12" => 2, "nil" => 0, ":q" => 1 }.freeze

  def initialize(rng) = @rng = rng

  def source
    body = @rng.rand(4).zero? ? datagrams : stream
    ["require \"socket\"", "def t; yield; rescue IOError, SystemCallError, ArgumentError, TypeError, NoMethodError => x; p x.class, x.message; end", *body].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  # つながった2つのソケット a と b の作り方
  def pair
    pick([
      ["v = TCPServer.new(\"127.0.0.1\", 0)", "a = TCPSocket.new(\"127.0.0.1\", v.addr[1])", "b = v.accept", "p v.class, a.addr[0], b.peeraddr[3]"],
      ["v = Socket.new(:INET, :STREAM)", "v.bind(Addrinfo.tcp(\"127.0.0.1\", 0))", "v.listen(1)", "a = TCPSocket.new(\"127.0.0.1\", v.local_address.ip_port)", "b, w = v.accept", "p w.ip_address, w.ip_port == a.addr[1]"],
      ["a, b = UNIXSocket.pair", "p a.path, b.peeraddr"],
      ["a, b = Socket.pair(Socket::AF_UNIX, Socket::SOCK_STREAM, 0)", "p a.local_address.unix?"]
    ])
  end

  # それぞれの向きに残っているバイト数と、閉じ方を覚えながら並べる
  def stream
    @left = { "a" => 0, "b" => 0 }
    @ended = {}
    @closed = {}
    pair + Array.new(9) { "t { #{step} }" }
  end

  def step
    s = pick(%w[a b])
    o = s == "a" ? "b" : "a"
    return pick(["p #{s}.closed?", "p #{s}.close", "#{s}.write(\"x\")", "#{s}.read(1)", "p #{s}.close_write", "#{s}.recv(1)", "p #{s}.inspect.size > 0"]) if @closed[s]

    case @rng.rand(13)
    when 0, 1, 2, 3
      return "p #{s}.closed?, #{s}.sync" if @ended[s] || @closed[o]

      w = pick(WORDS)
      how = pick(%w[write write print << send syswrite puts])
      w = '"xyz"' if how == "send" && !w.start_with?('"')
      n = SIZES[w]
      n += 1 if how == "puts" && !w.include?('\n"') && w != '"1\n2\n3"' || (how == "puts" && w == '"1\n2\n3"')
      @left[o] += n
      { "send" => "p #{s}.send(#{w}, 0)", "<<" => "(#{s} << #{w}).equal?(#{s}).then { |q| p q }", "puts" => "p #{s}.puts(#{w})" }.fetch(how) { "p #{s}.#{how}(#{w})" }
    when 4, 5
      return finish(s) if @ended[o] && @rng.rand(2).zero?
      return "p #{s}.peeraddr.size" if @left[s].zero?

      n = 1 + @rng.rand(@left[s])
      @left[s] -= n
      "p #{s}.#{pick(%w[read recv readpartial read_nonblock recv_nonblock])}(#{n})"
    when 6
      return "p IO.select([#{s}], nil, nil, 0)" if @left[s].zero? && !@ended[o]

      n = @left[s].zero? ? 1 : 1 + @rng.rand(@left[s])
      "p #{s}.recv(#{n}, Socket::MSG_PEEK), IO.select([#{s}])[0].size"
    when 7
      return "p #{s}.local_address.class" if @ended[s] || @closed[o]

      @ended[s] = true
      "p #{s}.#{pick(["close_write", "shutdown(1)", "shutdown(:WR)", "shutdown(Socket::SHUT_WR)", "shutdown(\"SHUT_WR\")"])}"
    when 8
      # 読んでいないものを残して閉じると、相手に見える結果が決まらない
      return "p #{s}.getsockopt(:SOCKET, :TYPE).int" unless @left[s].zero?

      @closed[s] = @ended[s] = true
      "p #{s}.close"
    when 9 then "p #{s}.setsockopt(#{pick([":SOCKET, :KEEPALIVE, true", "Socket::SOL_SOCKET, Socket::SO_KEEPALIVE, 1", "\"SOCKET\", \"KEEPALIVE\", 0"])}), #{s}.getsockopt(:SOCKET, :KEEPALIVE).bool"
    when 10 then "p #{s}.#{pick(["recv(-1)", "shutdown(9)", "shutdown(:X)", "getsockopt(:SOCKET, :TYPE)", "remote_address.ip?", "is_a?(BasicSocket)", "class", "binmode?", "tty?", *("recv(0)" if @left[s].positive?)])}"
    when 11 then "p #{s}.recv_nonblock(5, exception: #{@left[s].zero? && !@ended[o] ? "false" : "true"})".tap { @left[s] = [0, @left[s] - 5].max }
    else "p Socket.#{pick(['unpack_sockaddr_in(Socket.sockaddr_in(80, "127.0.0.1"))', 'sockaddr_in(1, "").bytes', 'unpack_sockaddr_un(Socket.sockaddr_un("/x/y"))', 'sockaddr_in(0, "0.0.0.0").size'])}, Addrinfo.#{pick(%w[tcp udp])}(\"127.0.0.1\", 80).#{pick(%w[inspect ip_address ip_port ipv4? socktype protocol afamily inspect_sockaddr ip_unpack ipv4_loopback?])}"
    end
  end

  def finish(s)
    @left[s] = 0
    "p #{s}.#{pick(["read", "gets", "readlines", "each_line.to_a", "eof?", "read(3)", "getc", "readline(chomp: true)", "each_byte.to_a"])}"
      .tap { @ended[s] ||= nil }
  end

  def datagrams
    left = []
    ["a = UDPSocket.new", "a.bind(\"127.0.0.1\", 0)", "k = a.addr[1]", "b = UDPSocket.new", *(@rng.rand(2).zero? ? ["b.connect(\"127.0.0.1\", k)"] : [])].then do |head|
      tied = head.size == 5
      head + Array.new(8) do
        case @rng.rand(4)
        when 0, 1
          left << 1
          "t { p b.send(#{pick(WORDS.first(7))}, 0#{", \"127.0.0.1\", k" unless tied && @rng.rand(2).zero?}) }"
        when 2
          next "t { p a.recv_nonblock(5, exception: false) }" if left.empty?

          left.pop
          pick(["t { p a.recv(#{@rng.rand(5)}) }", "t { d, f = a.recvfrom(#{1 + @rng.rand(5)}); p d, f[0], f[1] == b.addr[1], f[3] }"])
        else pick(["p a.addr[0], a.addr[3]", "p a.addr[1] == k, k == 0, k > 1024, k.class", "p b.closed?, a.class", "t { a.recv(-1) }", "t { p IO.select([a], nil, nil, 0).nil? }"])
        end
      end
    end
  end
end

# 閉じ方を組み合わせた後の、つながりを聞く呼び出し。TCP は、両側が書き終えると、つながっていない状態に戻る
ENDINGS = [
  "a.shutdown(:WR)", "a.shutdown(2)", "a.shutdown(:RD)", "b.shutdown(:WR)", "b.close",
  "b.shutdown(:WR); a.shutdown(:WR)", "a.shutdown(:WR); b.close", "b.close; a.shutdown(:WR)", "a.close_write; b.close_write",
  "a.shutdown(:RD); b.shutdown(2)", "b.write(\"hi\"); b.shutdown(:WR); a.shutdown(:WR)", "a.write(\"hi\"); b.close"
].freeze
AFTER = [
  "a.peeraddr.size", "a.remote_address.class", "a.getpeername.class", "a.getsockopt(:SOCKET, :KEEPALIVE).bool", "a.shutdown(:RD)", "a.shutdown(:WR)",
  "a.close"
].freeze
# 先に shutdown すると送る前に決まってしまうので、送る呼び出しは別のプログラムにする
SENDS = ["a.send(\"\", 0)", "a.send(\"x\", 0)"].freeze
PAIRS = ["v = TCPServer.new(\"127.0.0.1\", 0)\na = TCPSocket.new(\"127.0.0.1\", v.addr[1])\nb = v.accept", "a, b = UNIXSocket.pair"].freeze

def endings
  PAIRS.product(ENDINGS, [AFTER, SENDS]).map do |pair, ending, calls|
    "require \"socket\"\ndef t; yield; rescue IOError, SystemCallError => x; p x.class, x.message; end\n#{pair}\n#{ending}\n#{calls.map { |x| "t { p #{x} }" }.join("\n")}\n"
  end
end

# 種を変えた検査で見つかった形。続けて書いた小さい分は、相手の ACK が来るまで送られないことがあるので、届いた分だけを読むと対象外になる
FOUND = [<<~'HELD', <<~'BUFFERED'].freeze
  require "socket"
  v = TCPServer.new("127.0.0.1", 0)
  a = TCPSocket.new("127.0.0.1", v.addr[1])
  b = v.accept
  a.puts("get")
  p b.gets
  b.puts("one")
  b.puts("two")
  p a.gets, a.gets
  b.write("xyz")
  a.write("ok")
  p a.read(2)
  b.write("q")
  b.write("xyz")
  p a.recv_nonblock(4)
HELD
  require "socket"
  def t; yield; rescue IOError => x; p x.class, x.message; end
  a, b = Socket.pair(Socket::AF_UNIX, Socket::SOCK_STREAM, 0)
  b.write("abc")
  p a.getc
  t { a.recv(5) }
  t { a.recv_nonblock(5) }
  t { a.recvfrom(5) }
  t { a.recvfrom_nonblock(5) }
BUFFERED

if $PROGRAM_NAME == __FILE__
  opts = { seed: 7, count: 200 }
  OptionParser.new do |o|
    o.on("--seed N", Integer) { opts[:seed] = _1 }
    o.on("--count N", Integer) { opts[:count] = _1 }
  end.parse!
  rng = Random.new(opts[:seed])
  sources = FOUND + Array.new(opts[:count]) { SocketProgram.new(rng).source } + endings
  bad = sources.find { !Prism.parse(_1).success? }
  abort "socket-check: 作ったプログラムに文法の誤りがあります\n#{bad}" if bad
  RandomCompare.compare("socket-check", opts[:seed], sources, fresh: true)
end
