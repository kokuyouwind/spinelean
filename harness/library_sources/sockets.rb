# ソケットの代わりのクラスを、spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-program-sockets.md）。files.rb の続き。
# つながる相手は、同じプログラムの中のソケットだけ。空いているポートの番号は Port__sr の値で持つ。1行に1つの文だけを書く。
class IO
  # 読むものがあるか（IO.select）
  def __sr_ready?
    __sr_open
    __sr_out_of_model("IO.select of a stream that is not opened for reading") unless @reads
    !@pipe || @pos < @data.io.size || @peer.closed?
  end
  def __sr_free?
    __sr_open
    __sr_out_of_model("IO.select of a stream that is not opened for writing") unless @writes
    true
  end
end
class SocketError < StandardError
end
# 空いているポートの番号と、ファイルディスクリプタの番号。値は動かすたびに違うので、結果に出せない
class Port__sr
  def __sr_library = nil
  def initialize(least = 32768)
    @least = least
    @live = true
    @addresses = []
  end
  def __sr_live? = @live
  def __sr_drop
    @live = false
  end
  def __sr_text = __sr_out_of_model("the number of a free port or a file descriptor")
  def inspect = __sr_text
  # 空いているポートとして選ばれるのは 32768 以上、開いたソケットの番号は 3 以上
  def __sr_low(x)
    __sr_text unless x.is_a?(Integer) && x < @least
  end
  # このポートの host での sockaddr。同じものには同じオブジェクトを返す
  def __sr_address_at(ad)
    f = @addresses.find { |x| x[0] == ad[0] }
    return f[1] if f
    x = SocketAddress__sr.new(ad)
    @addresses << [ad[0], x]
    x
  end
  def zero? = false
  def positive? = true
  def negative? = false
  def nonzero? = self
  def integer? = true
  def to_i = self
end
# 1つの向きの流れ。書く側が閉じたかを closed? で答える（IO の @peer と同じに使う）
class SocketFlow__sr
  def __sr_library = nil
  def initialize
    @data = FileData__sr.new
    @ended = false
    @finished = false
    @refused = false
    @broken = false
    # TCP で、続けて書いた分がもう届いているか（docs/decisions/2026-12-29-format-subnormal.md）
    @sure = 0
    @count = 0
    @late = false
    @loose = false
    @hazy = 0
  end
  # 書いた直後に呼ぶ。小さい書き込みは、前の分の ACK が来るまで送られない（Nagle）。すぐに送られたかを返す
  def __sr_sent
    @count += 1
    return false if @loose
    @sure = @data.io.size
    # 読む側が ACK をすぐに返すのは、はじめの 16 回と、自分がまだ答えを送っていない間だけ
    @loose = @late || @count > 16
    true
  end
  # 読む側が何かを送った。ACK も一緒に届き、待っていた分が送られる
  def __sr_answered
    n = @data.io.size
    @late = true if n > 0
    @loose = @sure < n
    @sure = n
  end
  def __sr_arrive
    @sure = @data.io.size
  end
  # pos から to までを、届くまで待って読む。more は、先読みに足すか。hazy までは、どこまで先に読んだかがわからない
  def __sr_await(pos, to, more)
    n = @data.io.size
    to = pos + 1 if to <= pos
    @hazy = n if pos < @hazy || (more && @sure < n && to <= @sure)
    @sure = n if to > @sure
  end
  def __sr_vague?(pos, n) = pos < @hazy || (@sure < @data.io.size && pos + n > @sure)
  def __sr_bytes = @data
  def closed? = @ended
  def __sr_end
    @ended = true
  end
  # 書く側が書き終えたか。読む側だけが閉じた（shutdown(:RD)）ときは、ended だけが立つ
  def __sr_finished? = @finished
  def __sr_finish
    @finished = true
    @ended = true
    __sr_arrive
  end
  # 読む側が、もう読まないか
  def __sr_refused? = @refused
  def __sr_refuse
    @refused = true
  end
  # 読んでいないものを残して閉じたので、相手の次の読み書きが ECONNRESET になりうるか
  def __sr_broken? = @broken
  def __sr_break
    @broken = true
  end
end
# UNIX ドメインのソケットのファイル
class SocketFile__sr < FileData__sr
  def __sr_library = nil
  def initialize(server)
    @writer = nil
    @server = server
    # 権限や名前の数を変えられる。中身と属性は聞かれたら止まる
    @perm = [511, nil]
    @times = [[nil], [nil], [nil], [nil]]
    @ino = [nil]
    @names = 1
  end
  def __sr_stat = __sr_out_of_model("the attributes of a socket file")
  def __sr_server = @server
  def io = __sr_out_of_model("the contents of a socket file")
end
class File
  def self.file?(path)
    d = Files__sr.at(path)
    d.is_a?(FileData__sr) && !d.is_a?(SocketFile__sr)
  end
  def self.socket?(path) = Files__sr.at(path).is_a?(SocketFile__sr)
end
class BasicSocket < IO
  def __sr_library = nil
  def initialize
    __sr_out_of_model("a socket made with this class")
  end
  # family は :inet か :unix、kind は :stream か :dgram
  def __sr_setup(family, kind)
    @family = family
    @kind = kind
    @data = nil
    @peer = nil
    @out = nil
    @path = family == :unix ? "" : nil
    @reads = true
    @writes = true
    @appends = false
    @binary = true
    @pipe = true
    @pos = 0
    @ahead = 0
    @version = 0
    @lineno = 0
    @sync = true
    @closed = false
    @shut = false
    @options = {}
    @here = nil
    @there = nil
    @queue = nil
    @limit = 0
    @bound = false
    @far = nil
    @number = nil
  end
  def __sr_family = @family
  def __sr_kind = @kind
  def __sr_here = @here
  def __sr_queue = @queue
  # つなぐ。so は相手のソケット
  def __sr_pair(so)
    return __sr_wire(so) if @kind == :stream
    __sr_face(so)
    so.__sr_face(self)
  end
  def __sr_face(so)
    @queue = []
    @far = so
  end
  def __sr_wire(so)
    f = SocketFlow__sr.new
    d = SocketFlow__sr.new
    __sr_plug(f, d, so)
    so.__sr_plug(d, f, self)
  end
  def __sr_plug(f, d, so)
    @peer = f
    @data = f.__sr_bytes
    @out = d
    @far = so
  end
  def __sr_place(at, to)
    @here = at
    @there = to
  end
  # つながっていないか。TCP は、両側が書き終えるか、相手が読み残して閉じると、つながっていない状態に戻る
  def __sr_apart?
    return true if @peer.nil?
    return false unless @family == :inet && @kind == :stream
    @peer.__sr_broken? || (@out.__sr_finished? && @peer.__sr_finished?)
  end
  def __sr_connected
    __sr_open
    if __sr_apart?
      msg = "getpeername(2)"
      raise(Errno::ENOTCONN, msg)
    end
  end
  def __sr_reading
    raise(IOError, "closed stream") if @closed
    raise(IOError, "not opened for reading") unless @reads
    raise(Errno::ENOTCONN) if @peer.nil?
    __sr_out_of_model("reading datagrams as a stream") if @kind == :dgram
    __sr_out_of_model("reading from a socket whose other end was closed with unread data") if @peer.__sr_broken?
    @data.io.seek(@pos)
    @data.io
  end
  def __sr_writing
    raise(IOError, "closed stream") if @closed
    raise(IOError, "not opened for writing") unless @writes
    __sr_intact
    raise(Errno::EPIPE) if @out.nil? || @shut
    __sr_out_of_model("writing datagrams as a stream") if @kind == :dgram
    if @out.__sr_refused?
      __sr_out_of_model("writing to a closed TCP connection") if @family == :inet || $__sr_error_texts
      raise(Errno::EPIPE)
    end
  end
  # 相手が読み残して閉じた後の書き込みは、最初の1回だけ ECONNRESET になる
  def __sr_intact
    __sr_out_of_model("writing to a socket whose other end was closed with unread data") if @family == :inet && @peer && @peer.__sr_broken?
  end
  def __sr_put(x)
    __sr_out_of_model("writing to a socket without sync") unless @sync
    io = @out.__sr_bytes.io
    io.seek(io.size)
    n = io.write(x)
    __sr_out_of_model("writing so much to a socket that the program may stop") if io.size - @far.__sr_taken > 32768
    if @family == :inet && n > 0
      # TCP_NODELAY があれば、すぐに送る
      @options[[6, 1]] == 1 ? @out.__sr_arrive : (sent = @out.__sr_sent)
      @peer.__sr_answered if sent != false
    end
    n
  end
  def __sr_await(to, more)
    @peer.__sr_await(@pos, to, more) if @family == :inet && @peer
  end
  def __sr_certain(n)
    __sr_out_of_model("reading a TCP stream while a part of it may not have arrived") if @family == :inet && @peer && @peer.__sr_vague?(@pos, n)
  end
  def __sr_buffered?
    __sr_certain(0)
    @ahead > @pos
  end
  def flush
    __sr_open
    self
  end
  def fsync
    __sr_open
    raise(Errno::EINVAL)
  end
  def __sr_ready?
    __sr_open
    __sr_out_of_model("IO.select of a socket that is not open for reading") unless @reads
    return !@queue.empty? if @queue
    __sr_out_of_model("IO.select of a socket that is not connected") if @peer.nil?
    __sr_certain(1) if @pos < @data.io.size
    @pos < @data.io.size || @peer.closed? || @peer.__sr_broken?
  end
  def __sr_free?
    __sr_open
    __sr_out_of_model("IO.select of a socket that is not connected") if @out.nil? || !@writes
    true
  end
  def close
    return nil if @closed
    @closed = true
    @number.__sr_drop if @number
    __sr_release
    if @peer
      if @pos < @data.io.size
        @out.__sr_break
      end
      @out.__sr_finish
      @peer.__sr_refuse
    end
    nil
  end
  def __sr_release
    __sr_out_of_model("closing a server that has connections not yet accepted") if @queue && @kind == :stream && !@queue.empty?
    Sockets__sr.unuse(self)
    @here[1].__sr_drop if @here && @here[1].is_a?(Port__sr) && (@bound || @peer)
  end
  def close_write
    __sr_open
    return nil unless @writes
    return close unless @reads
    __sr_out_of_model("close_write of a socket that is not connected") if @out.nil?
    @writes = false
    @out.__sr_finish
    nil
  end
  def close_read
    __sr_open
    return nil unless @reads
    return close unless @writes
    __sr_out_of_model("close_read of a socket that is not connected") if @peer.nil?
    @reads = false
    # TCP では、相手はまだ書ける
    @peer.__sr_refuse if @family == :unix
    nil
  end
  def shutdown(how = 2)
    n = Sockets__sr.how(how)
    __sr_open
    if __sr_apart?
      msg = "shutdown(2)"
      raise(Errno::ENOTCONN, msg)
    end
    if n != 0
      @shut = true
      @out.__sr_finish
    end
    if n != 1
      @peer.__sr_refuse if @family == :unix
      @peer.__sr_end
    end
    0
  end
  def __sr_unbuffered(quick)
    raise(IOError, quick ? "recvfrom for buffered IO" : "recv for buffered IO") if __sr_buffered?
  end
  # 読まずに見るだけか
  def __sr_peek?(flags)
    __sr_out_of_model("receiving with these flags") unless [0, 2].include?(flags)
    flags == 2
  end
  def recv(n, flags = 0, buf = nil) = __sr_recv(n, flags, buf, false, true)
  def recv_nonblock(n, flags = 0, buf = nil) = __sr_recv(n, flags, buf, true, true)
  def __sr_recv(n, flags, buf, quick, raises)
    __sr_length(n, "negative string size (or size too big)")
    peek = __sr_peek?(flags)
    __sr_out_of_model("receiving into a String") unless buf.nil?
    __sr_open
    if @kind == :dgram
      f = __sr_take(n, peek, quick)
      return __sr_later(raises) if f.nil?
      return f[0]
    end
    __sr_out_of_model("receiving after close_read") unless @reads
    __sr_unbuffered(quick)
    if @peer.nil?
      msg = "recvfrom(2)"
      raise(Errno::ENOTCONN, msg)
    end
    __sr_reading
    if __sr_nothing?
      __sr_out_of_model("receiving from an empty socket") unless quick
      return __sr_later(raises)
    end
    return nil if n.zero?
    at = @pos
    x = __sr_part(n)
    @pos = at if peek
    x.nil? ? nil : x.b
  end
  def __sr_later(raises)
    __sr_out_of_model("IO::EAGAINWaitReadable") if raises
    :wait_readable
  end
  # データグラムを1つ取る。なければ nil
  def __sr_take(n, peek, quick)
    __sr_out_of_model("receiving from a socket that is not bound") if @queue.nil?
    if @queue.empty?
      __sr_out_of_model("receiving from an empty socket") unless quick
      return nil
    end
    f = @queue[0]
    @queue.shift unless peek
    [(f[0].byteslice(0, n) || "").b, f[1]]
  end
  def recvfrom(n, flags = 0) = __sr_recvfrom(n, flags, false, true)
  def recvfrom_nonblock(n, flags = 0) = __sr_recvfrom(n, flags, true, true)
  def __sr_recvfrom(n, flags, quick, raises)
    __sr_length(n, "negative string size (or size too big)")
    peek = __sr_peek?(flags)
    __sr_open
    if @kind == :stream
      x = __sr_recv(n, flags, nil, quick, raises)
      return x if x == :wait_readable
      return x.nil? ? nil : [x, __sr_sender(@family == :unix ? :unix : nil)]
    end
    f = __sr_take(n, peek, quick)
    return __sr_later(raises) if f.nil?
    [f[0], __sr_sender(f[1])]
  end
  # 2つのホストは、同じ String
  def __sr_row(ad)
    x = ad[0].b
    ["AF_INET", ad[1], x, x]
  end
  def __sr_sender(ad)
    return __sr_row(ad) if ad.is_a?(Array)
    ad == :unix ? ["AF_UNIX", ""] : nil
  end
  def __sr_send(x, flags, to)
    __sr_out_of_model("sending with these flags") unless [0, 16384].include?(flags)
    __sr_out_of_model("sending something that is not a String") unless x.is_a?(String)
    __sr_open
    return __sr_datagram(x, to) if @kind == :dgram
    __sr_out_of_model("sending to an address over a stream") unless to.empty?
    __sr_intact
    if @out.nil? || @shut || !@writes
      msg = "send(2)"
      raise(Errno::EPIPE, msg)
    end
    return 0 if x.empty? && !(@family == :unix && @out.__sr_refused?)
    __sr_out_of_model("sending to a closed connection") if @out.__sr_refused?
    __sr_writing
    __sr_put(x)
  end
  def __sr_datagram(x, to)
    if @family == :unix
      __sr_out_of_model("a datagram on this UNIX socket") if @far.nil? || !to.empty? || @far.closed? || @far.__sr_queue.size > 8 || x.bytesize > 32768
      @far.__sr_queue << [x.b, :unix]
      return x.bytesize
    end
    if to.empty? && @there.nil?
      msg = "send(2)"
      raise(Errno::EDESTADDRREQ, msg)
    end
    ad = to.empty? ? @there : Sockets__sr.target(to)
    @here = ["0.0.0.0", Port__sr.new] if @here.nil?
    @bound = true
    @queue = [] if @queue.nil?
    so = Sockets__sr.at_port(:dgram, ad[1])
    __sr_out_of_model("a datagram to a port that this program does not use") if so.nil?
    __sr_out_of_model("a datagram of this size") if x.bytesize > 32768 || so.__sr_queue.size > 60
    Sockets__sr.use(self, :dgram, @here[1])
    so.__sr_deliver(x.b, ["127.0.0.1", @here[1]], self)
    x.bytesize
  end
  def __sr_deliver(x, ad, from)
    __sr_out_of_model("a datagram from another address than the connected one") if @there && @there[1] != ad[1]
    @queue << [x, ad]
  end
  def __sr_option(level, name)
    n = Sockets__sr.level(level)
    [n, Sockets__sr.option(n, name)]
  end
  def setsockopt(level, name = :__sr_unset, value = nil)
    if name == :__sr_unset
      __sr_out_of_model("setsockopt with this value") unless level.is_a?(SocketOption__sr)
      return setsockopt(level.__sr_level, level.__sr_name, level.__sr_data)
    end
    k = __sr_option(level, name)
    __sr_open
    raise(TypeError, "no implicit conversion of nil into String") if value.nil?
    n = true == value ? 1 : false == value ? 0 : value.is_a?(String) && value.bytesize == 4 ? Sockets__sr.number(value) : value
    __sr_out_of_model("setsockopt with this value") unless n.is_a?(Integer)
    __sr_out_of_model("setting this socket option") unless Sockets__sr.flag?(k) && (@family == :inet || k[0] == 1)
    @options[k] = n == 0 ? 0 : 1
    0
  end
  def getsockopt(level, name)
    k = __sr_option(level, name)
    __sr_open
    n = k == [1, 3] ? (@kind == :stream ? 1 : 2) : k == [1, 4] ? 0 : @options[k]
    __sr_out_of_model("the value of this socket option") if n.nil? && !(Sockets__sr.flag?(k) && (@family == :inet || k[0] == 1) && !(k == [1, 2] && @bound))
    SocketOption__sr.new(@family == :unix ? 1 : 2, k[0], k[1], Sockets__sr.packed(n || 0))
  end
  def do_not_reverse_lookup = true
  def do_not_reverse_lookup=(x)
    __sr_out_of_model("looking up the names of hosts") unless x
  end
  def __sr_near
    __sr_open
    @here || (@family == :unix ? "" : ["0.0.0.0", 0])
  end
  def __sr_remote
    __sr_connected
    @there || (@family == :unix ? "" : __sr_out_of_model("the address of the other end"))
  end
  def local_address = Sockets__sr.info(__sr_near, @kind)
  def connect_address = Sockets__sr.info(__sr_near, @kind)
  def remote_address = Sockets__sr.info(__sr_remote, @kind)
  def getsockname = SocketAddress__sr.of(__sr_near)
  def getpeername = SocketAddress__sr.of(__sr_remote)
  def fileno
    __sr_open
    @number = Port__sr.new(3) if @number.nil?
    @number
  end
  def path = @path
  def inspect
    __sr_out_of_model("the file descriptor of a socket") unless @closed
    "#<#{self.class}:(closed)>"
  end
  # --- 待ち受けとつなぐ形 ---
  def __sr_bind(ad)
    if ad.is_a?(String)
      __sr_bind_path(ad)
    else
      __sr_out_of_model("the address of another host") unless ["127.0.0.1", "0.0.0.0"].include?(ad[0])
      po = ad[1] == 0 ? Port__sr.new : ad[1]
      if Sockets__sr.at_port(@kind, po)
        msg = Sockets__sr.at("bind(2)", ad)
        raise(Errno::EADDRINUSE, msg)
      end
      __sr_out_of_model("whether a port is free") unless po.is_a?(Port__sr) && po.__sr_live?
      @here = [ad[0], po]
      Sockets__sr.use(self, @kind, po)
    end
    @bound = true
    @queue = []
  end
  def __sr_bind_path(ad)
    Sockets__sr.fits(ad)
    k = Files__sr.key(ad)
    d = Files__sr.state_of(k)
    d = nil if d == :unknown
    unless d.nil?
      Files__sr.shown(ad) if $__sr_error_texts
      msg = "connect(2) for #{ad}"
      raise(Errno::EADDRINUSE, msg)
    end
    if Files__sr.state_of(Files__sr.parent(k)).nil?
      Files__sr.shown(ad) if $__sr_error_texts
      msg = "connect(2) for #{ad}"
      raise(Errno::ENOENT, msg)
    end
    $__sr_files[k] = SocketFile__sr.new(self)
    @path = ad
    @here = ad
  end
  def __sr_backlog(n)
    __sr_out_of_model("listening with this backlog") unless n.is_a?(Integer) && n.abs < 2147483648
    @limit = n.negative? || n > 4096 ? 4096 : n
    @listens = true
  end
  def __sr_listens? = @listens ? true : false
  # so は受け取る側に置くソケット
  def __sr_offer(so, ad)
    __sr_out_of_model("more connections than the server keeps waiting") if @queue.size > @limit
    @queue << [so, ad]
  end
  def __sr_server(ad)
    so = ad.is_a?(String) ? Sockets__sr.server_at(ad) : Sockets__sr.at_port(:stream, ad[1])
    if so.nil? || so.closed? || !so.__sr_listens?
      __sr_out_of_model("a connection to a port that this program does not use") unless ad.is_a?(String) || (ad[1].is_a?(Port__sr) && !so.nil?) || (ad[1].is_a?(Port__sr) && !ad[1].__sr_live?)
      msg = Sockets__sr.at("connect(2)", ad)
      raise(Errno::ECONNREFUSED, msg)
    end
    so
  end
  def __sr_connect(ad)
    __sr_out_of_model("the address of another host") unless ad.is_a?(String) || ["127.0.0.1", "0.0.0.0"].include?(ad[0])
    so = __sr_server(ad)
    b = so.__sr_answer
    __sr_wire(b)
    if ad.is_a?(String)
      __sr_place(@here, ad)
      b.__sr_place(ad, nil)
      b.__sr_name(ad)
    else
      @here = ["127.0.0.1", @here ? @here[1] : Port__sr.new]
      __sr_place(@here, ["127.0.0.1", ad[1]])
      b.__sr_place(["127.0.0.1", ad[1]], @here)
    end
    so.__sr_offer(b, @here)
    0
  end
  def __sr_name(ad)
    @path = ad
  end
  def __sr_next(quick, raises)
    __sr_open
    unless @listens
      __sr_out_of_model("accept on a datagram socket") if @kind == :dgram
      msg = "accept(2)"
      raise(Errno::EINVAL, msg)
    end
    if @queue.empty?
      __sr_out_of_model("waiting for a connection that does not come") unless quick
      return __sr_later(raises)
    end
    @queue.shift
  end
  def self.do_not_reverse_lookup = true
  def self.do_not_reverse_lookup=(x)
    __sr_out_of_model("looking up the names of hosts") unless x
  end
  def self.__sr_block(so)
    yield so
  ensure
    so.close
  end
end
class IPSocket < BasicSocket
  def __sr_library = nil
  def addr(look = nil)
    __sr_out_of_model("looking up the names of hosts") if true == look || look == :hostname
    ad = __sr_near
    __sr_row(ad)
  end
  def peeraddr(look = nil)
    __sr_out_of_model("looking up the names of hosts") if true == look || look == :hostname
    ad = __sr_remote
    __sr_row(ad)
  end
  def self.getaddress(host) = "#{Sockets__sr.host(host)}"
end
class TCPSocket < IPSocket
  def __sr_library = nil
  def initialize(host, port = :__sr_unset, from = nil, at = nil)
    __sr_setup(:inet, :stream)
    if host != :__sr_raw
      __sr_out_of_model("a local address for a connection") unless from.nil? && at.nil?
      raise(TypeError, "no implicit conversion of true into String") if true == host
      __sr_connect([host.nil? ? "127.0.0.1" : Sockets__sr.host(host), Sockets__sr.port(port)])
    end
  end
  def self.open(host, port = :__sr_unset, from = nil, at = nil)
    so = TCPSocket.new(host, port, from, at)
    return so unless block_given?
    BasicSocket.__sr_block(so) { |o| yield o }
  end
end
class TCPServer < TCPSocket
  def __sr_library = nil
  def initialize(host, port = :__sr_unset)
    __sr_setup(:inet, :stream)
    raise(TypeError, "no implicit conversion of true into String") if true == host
    host = "127.0.0.1" if port == :__sr_unset && host == 0
    __sr_out_of_model("a server for every address of the host") if port == :__sr_unset || host.nil? || host == ""
    __sr_bind([Sockets__sr.host(host), Sockets__sr.port(port)])
    @options[[1, 2]] = 1
    __sr_backlog(4096)
  end
  def __sr_answer = TCPSocket.new(:__sr_raw)
  def accept = __sr_next(false, true)[0]
  def accept_nonblock = __sr_accept(true)
  def __sr_accept(raises)
    f = __sr_next(true, raises)
    f.is_a?(Array) ? f[0] : f
  end
  def listen(n)
    __sr_open
    __sr_backlog(n)
    0
  end
  def self.open(host, port = :__sr_unset)
    so = TCPServer.new(host, port)
    return so unless block_given?
    BasicSocket.__sr_block(so) { |o| yield o }
  end
end
class UDPSocket < IPSocket
  def __sr_library = nil
  def initialize(family = 2)
    __sr_setup(:inet, :dgram)
    __sr_out_of_model("a socket of this family") unless Sockets__sr.family(family) == 2
  end
  def bind(host, port)
    __sr_open
    __sr_out_of_model("a second bind of a socket") if @here
    __sr_bind([Sockets__sr.host(host), Sockets__sr.port(port)])
    0
  end
  def connect(host, port)
    __sr_open
    ad = [Sockets__sr.host(host), Sockets__sr.port(port)]
    __sr_out_of_model("connecting to a port that this program does not use") unless Sockets__sr.at_port(:dgram, ad[1])
    __sr_out_of_model("connecting a socket that has datagrams") if @queue && !@queue.empty?
    @here = ["127.0.0.1", @here ? @here[1] : Port__sr.new]
    @there = ad
    @bound = true
    @queue = [] if @queue.nil?
    Sockets__sr.use(self, :dgram, @here[1])
    0
  end
  def __sr_connected
    __sr_open
    if @there.nil?
      msg = "getpeername(2)"
      raise(Errno::ENOTCONN, msg)
    end
  end
  def write(*xs)
    n = 0
    __sr_out_of_model("writing to a UDP socket that is not connected") if @there.nil?
    xs.each { |x| n += __sr_send(Files__sr.string(x), 0, []) }
    n
  end
  def __sr_free?
    __sr_open
    true
  end
  def self.open(family = 2)
    so = UDPSocket.new(family)
    return so unless block_given?
    BasicSocket.__sr_block(so) { |o| yield o }
  end
end
class UNIXSocket < BasicSocket
  def __sr_library = nil
  def initialize(path, kind = 1)
    __sr_setup(:unix, kind == 1 ? :stream : :dgram)
    __sr_connect(Sockets__sr.file(path)) if path != :__sr_raw
  end
  def self.pair(kind = 1, protocol = 0)
    __sr_out_of_model("a pair of sockets of this kind") unless [1, 2].include?(Sockets__sr.type(kind)) && protocol == 0
    a = UNIXSocket.new(:__sr_raw, Sockets__sr.type(kind))
    b = UNIXSocket.new(:__sr_raw, Sockets__sr.type(kind))
    a.__sr_pair(b)
    return [a, b] unless block_given?
    begin
      yield [a, b]
    ensure
      a.close
      b.close
    end
  end
  def self.socketpair(kind = 1, protocol = 0) = UNIXSocket.pair(kind, protocol)
  def addr = ["AF_UNIX", __sr_near]
  def peeraddr = ["AF_UNIX", __sr_remote]
  def self.open(path)
    so = UNIXSocket.new(path)
    return so unless block_given?
    BasicSocket.__sr_block(so) { |o| yield o }
  end
end
class UNIXServer < UNIXSocket
  def __sr_library = nil
  def initialize(path)
    __sr_setup(:unix, :stream)
    __sr_bind(Sockets__sr.file(path))
    __sr_backlog(4096)
  end
  def __sr_answer = UNIXSocket.new(:__sr_raw)
  def accept = __sr_next(false, true)[0]
  def accept_nonblock = __sr_accept(true)
  def __sr_accept(raises)
    f = __sr_next(true, raises)
    f.is_a?(Array) ? f[0] : f
  end
  def listen(n)
    __sr_open
    __sr_backlog(n)
    0
  end
  def self.open(path)
    so = UNIXServer.new(path)
    return so unless block_given?
    BasicSocket.__sr_block(so) { |o| yield o }
  end
end
class Socket < BasicSocket
  def __sr_library = nil
  def initialize(family, kind, protocol = 0)
    f = Sockets__sr.family(family)
    k = Sockets__sr.type(kind)
    __sr_out_of_model("a socket of this kind") unless [1, 2].include?(f) && [1, 2].include?(k) && (protocol.nil? || protocol == 0 || (f == 2 && protocol == (k == 1 ? 6 : 17)))
    __sr_setup(f == 1 ? :unix : :inet, k == 1 ? :stream : :dgram)
  end
  def __sr_answer = Socket.new(@family == :unix ? 1 : 2, 1)
  def bind(ad)
    __sr_open
    __sr_out_of_model("a second bind of a socket") if @here
    __sr_bind(Sockets__sr.address(ad, @family))
    0
  end
  def listen(n)
    __sr_open
    __sr_out_of_model("listening on a socket that is not bound") unless @bound && @kind == :stream
    __sr_backlog(n)
    0
  end
  def accept
    f = __sr_next(false, true)
    [f[0], Sockets__sr.info(f[1] || "", :stream)]
  end
  def accept_nonblock = __sr_accept(true)
  def __sr_accept(raises)
    f = __sr_next(true, raises)
    f.is_a?(Array) ? [f[0], Sockets__sr.info(f[1] || "", :stream)] : f
  end
  def connect(ad)
    __sr_open
    to = Sockets__sr.address(ad, @family)
    __sr_out_of_model("connecting a datagram socket or a connected one") if @kind == :dgram || @peer || @listens
    __sr_connect(to)
  end
  # はじめの呼び出しの答え（EINPROGRESS か）は相手の速さによるので、UNIX ドメインのもののほかは答えない
  def connect_nonblock(ad) = __sr_dial(ad, true)
  def __sr_dial(ad, raises)
    return connect(ad) if @family == :unix
    __sr_out_of_model("whether a connection is ready at once")
  end
  def __sr_sender(ad) = Sockets__sr.info(ad.is_a?(Array) ? ad : "", @kind)
  def self.pair(family = 1, kind = 1, protocol = 0)
    f = Sockets__sr.family(family)
    k = Sockets__sr.type(kind)
    __sr_out_of_model("a pair of sockets of this kind") unless f == 1 && [1, 2].include?(k) && (protocol.nil? || protocol == 0)
    a = Socket.new(1, k)
    b = Socket.new(1, k)
    a.__sr_pair(b)
    return [a, b] unless block_given?
    begin
      yield [a, b]
    ensure
      a.close
      b.close
    end
  end
  def self.socketpair(family = 1, kind = 1, protocol = 0) = Socket.pair(family, kind, protocol)
  def self.open(family, kind, protocol = 0)
    so = Socket.new(family, kind, protocol)
    return so unless block_given?
    BasicSocket.__sr_block(so) { |o| yield o }
  end
  def self.tcp(host, port)
    so = Socket.new(2, 1)
    so.connect(SocketAddress__sr.of([Sockets__sr.host(host), Sockets__sr.port(port)]))
    return so unless block_given?
    BasicSocket.__sr_block(so) { |o| yield o }
  end
  def self.unix(path)
    so = Socket.new(1, 1)
    so.connect(SocketAddress__sr.of(Sockets__sr.file(path)))
    return so unless block_given?
    BasicSocket.__sr_block(so) { |o| yield o }
  end
  def self.sockaddr_in(port, host) = SocketAddress__sr.of([Sockets__sr.any_host(host), Sockets__sr.port(port)])
  def self.pack_sockaddr_in(port, host) = Socket.sockaddr_in(port, host)
  def self.sockaddr_un(path) = SocketAddress__sr.of(Sockets__sr.fits(path))
  def self.pack_sockaddr_un(path) = Socket.sockaddr_un(path)
  def self.unpack_sockaddr_in(x)
    ad = Sockets__sr.address(x, nil)
    raise(ArgumentError, "not an AF_INET/AF_INET6 sockaddr") if ad.is_a?(String)
    [ad[1], ad[0].b]
  end
  def self.unpack_sockaddr_un(x)
    ad = Sockets__sr.address(x, nil)
    raise(ArgumentError, "not an AF_UNIX sockaddr") unless ad.is_a?(String)
    ad.b
  end
  def self.getaddrinfo(host, port, family = nil, kind = nil, protocol = nil, flags = nil, look = nil)
    __sr_out_of_model("getaddrinfo with these values") unless protocol.nil? && flags.nil? && look != true && look != :hostname
    f = family.nil? ? 0 : Sockets__sr.family(family)
    k = kind.nil? ? 0 : Sockets__sr.type(kind)
    h = Sockets__sr.host(host)
    v = h.include?(":") ? 10 : 2
    __sr_out_of_model("getaddrinfo with these values") unless [0, v].include?(f) && k < 4
    out = []
    [[1, 6], [2, 17], [3, 0]].each do |x|
      if k == 0 || k == x[0]
        y = h.b
        out << [v == 2 ? "AF_INET" : "AF_INET6", Sockets__sr.port(port), y, y, v, x[0], x[1]]
      end
    end
    out
  end
end
# Socket::Option
class SocketOption__sr
  def __sr_library = nil
  def initialize(family, level, name, data)
    @family = Sockets__sr.family(family)
    @level = Sockets__sr.level(level)
    @name = Sockets__sr.option(@level, name)
    __sr_out_of_model("a socket option of this kind") unless data.is_a?(String)
    @data = data
  end
  def self.int(family, level, name, n) = SocketOption__sr.new(family, level, name, Sockets__sr.packed(n))
  def self.bool(family, level, name, x) = SocketOption__sr.new(family, level, name, Sockets__sr.packed(x ? 1 : 0))
  def family = @family
  def level = @level
  def __sr_level = @level
  def __sr_name = @name
  def __sr_data = @data
  def optname = @name
  def data = @data
  def int
    __sr_out_of_model("Socket::Option#int of this data") unless @data.bytesize == 4
    Sockets__sr.number(@data)
  end
  def bool = int != 0
  def inspect
    f = { 0 => "UNSPEC", 1 => "UNIX", 2 => "INET", 10 => "INET6" }[@family]
    l = { [1, 2] => "SOCKET REUSEADDR", [1, 3] => "SOCKET TYPE", [1, 4] => "SOCKET ERROR", [1, 6] => "SOCKET BROADCAST", [1, 9] => "SOCKET KEEPALIVE", [1, 15] => "SOCKET REUSEPORT", [6, 1] => "TCP NODELAY" }[[@level, @name]]
    __sr_out_of_model("Socket::Option#inspect of this option") if f.nil? || l.nil? || [[1, 4]].include?([@level, @name])
    n = int
    v = [@level, @name] == [1, 3] ? { 1 => "SOCK_STREAM", 2 => "SOCK_DGRAM" }[n] : "#{n}"
    __sr_out_of_model("Socket::Option#inspect of this option") if v.nil?
    "#<Socket::Option: #{f} #{l} #{v}>"
  end
end
# sockaddr の文字列。空いているポートの番号を含むので、String の代わりに、アドレスとして渡せるだけのものにする
class SocketAddress__sr
  def __sr_library = nil
  def initialize(ad)
    @ad = ad
  end
  def self.of(ad) = ad.is_a?(Array) && ad[1].is_a?(Port__sr) ? ad[1].__sr_address_at(ad) : Sockets__sr.bytes(ad)
  def __sr_address = @ad
  def __sr_text = __sr_out_of_model("the bytes of an address that has a free port")
  def inspect = __sr_text
  def bytesize = 16
end
class Addrinfo
  def __sr_library = nil
  def initialize(ad, family = nil, kind = nil, protocol = nil)
    name = nil
    if ad.is_a?(Array)
      __sr_out_of_model("Addrinfo.new of this Array") unless ad.size == 4 && ["AF_INET", "AF_INET6"].include?(ad[0])
      name = ad[2] unless ad[2] == ad[3]
      ad = [Sockets__sr.host(ad[3]), Sockets__sr.port(ad[1])]
    else
      ad = Sockets__sr.address(ad, nil)
    end
    __sr_fill_in(ad, kind.nil? ? 0 : Sockets__sr.type(kind), protocol, name)
    @pfamily = Sockets__sr.family(family) unless family.nil?
  end
  def __sr_fill_in(ad, kind, protocol, name)
    @ad = ad
    @kind = kind
    @name = name
    @family = ad.is_a?(String) ? 1 : ad[0].include?(":") ? 10 : 2
    @pfamily = @family
    @protocol = protocol || 0
  end
  def __sr_address = @ad
  def self.__sr_make(ad, kind, protocol)
    a = Addrinfo.new(Sockets__sr.bytes(""))
    a.__sr_fill_in(ad, kind, protocol, nil)
    a
  end
  def self.tcp(host, port) = Addrinfo.__sr_make([Sockets__sr.host(host), Sockets__sr.port(port)], 1, 6)
  def self.udp(host, port) = Addrinfo.__sr_make([Sockets__sr.host(host), Sockets__sr.port(port)], 2, 17)
  def self.ip(host) = Addrinfo.__sr_make([Sockets__sr.host(host), 0], 0, 0)
  def self.unix(path, kind = nil) = Addrinfo.__sr_make(Sockets__sr.fits(path), kind.nil? ? 1 : Sockets__sr.type(kind), 0)
  def afamily = @family
  def pfamily = @pfamily
  def socktype = @kind
  def protocol = @protocol
  def canonname = nil
  def ip? = @family != 1
  def ipv4? = @family == 2
  def ipv6? = @family == 10
  def unix? = @family == 1
  def __sr_ip
    raise(SocketError, "need IPv4 or IPv6 address") if @family == 1
    @ad
  end
  def ip_address = __sr_ip[0].b
  def ip_port = __sr_ip[1]
  def ip_unpack = [__sr_ip[0].b, __sr_ip[1]]
  def unix_path
    raise(SocketError, "need AF_UNIX address") unless @family == 1
    @ad.b
  end
  def ipv4_loopback? = @family == 2 && @ad[0].start_with?("127.")
  def ipv6_loopback? = @ad[0] == "::1" && @family == 10
  def ipv6_unspecified? = @ad[0] == "::" && @family == 10
  def ipv4_multicast?
    n = @family == 2 ? @ad[0].split(".")[0].to_i : 0
    n >= 224 && n < 240
  end
  def ipv4_private?
    return false unless @family == 2
    n = @ad[0].split(".").map { |x| x.to_i }
    n[0] == 10 || (n[0] == 172 && n[1] >= 16 && n[1] < 32) || (n[0] == 192 && n[1] == 168)
  end
  def to_sockaddr = SocketAddress__sr.of(@ad)
  def inspect_sockaddr
    if @family == 1
      return "empty-path-AF_UNIX-sockaddr" if @ad.empty?
      __sr_out_of_model("Addrinfo#inspect of this path") unless @ad.delete("\u{F0000}").match?(/\A[!-~]+\z/)
      return Files__sr.shown(@ad.start_with?("/") ? "#{@ad}" : "UNIX #{@ad}")
    end
    return "#{@ad[0]}" if @ad[1] == 0
    @family == 2 ? "#{@ad[0]}:#{@ad[1]}" : "[#{@ad[0]}]:#{@ad[1]}"
  end
  def inspect
    __sr_out_of_model("Addrinfo#inspect of this value") unless @pfamily == @family
    k = @family == 1 ? { 0 => "", 1 => " SOCK_STREAM", 2 => " SOCK_DGRAM", 3 => " SOCK_RAW", 5 => " SOCK_SEQPACKET" }[@kind] : { [0, 0] => "", [1, 0] => " TCP", [2, 0] => " UDP", [1, 6] => " TCP", [2, 17] => " UDP" }[[@kind, @protocol]]
    __sr_out_of_model("Addrinfo#inspect of this value") if k.nil?
    "#<Addrinfo: #{inspect_sockaddr}#{k}#{" (#{@name})" if @name}>"
  end
end
module Sockets__sr
  # 使っているポート。[種類, 番号, ソケット] の並び
  def self.at_port(kind, po)
    f = $__sr_ports.find { |x| x[0] == kind && x[1].equal?(po) }
    f.nil? ? nil : f[2]
  end
  def self.use(so, kind, po)
    unuse(so)
    $__sr_ports = $__sr_ports + [[kind, po, so]]
  end
  def self.unuse(so)
    $__sr_ports = $__sr_ports.reject { |x| x[2].equal?(so) }
  end
  # 値のクラスを聞くところ。代わりの値は、CRuby での値のクラスを答える
  def self.like(x)
    return 40000 if x.is_a?(Port__sr)
    return "" if x.is_a?(SocketAddress__sr)
    __sr_out_of_model("the class Socket::Option") if x.is_a?(SocketOption__sr)
    x
  end
  # 計算と大小の比べ方を、代わりの値が受け取る所
  def self.plain(x)
    __sr_out_of_model("an operator on a free port, an address, or a socket option") if x.is_a?(Port__sr) || x.is_a?(SocketAddress__sr) || x.is_a?(SocketOption__sr)
    x
  end
  # 同時に使っているポートは違う番号になる。閉じた後の番号は、また使われうる
  def self.same(a, b)
    __sr_out_of_model("comparing a port that is no longer in use") if a.is_a?(Port__sr) && b.is_a?(Port__sr) && !a.equal?(b) && !(a.__sr_live? && b.__sr_live?)
    a.__sr_low(b) if a.is_a?(Port__sr) && b.is_a?(Numeric)
    b.__sr_low(a) if b.is_a?(Port__sr) && a.is_a?(Numeric)
    a == b
  end
  # 整数のリテラルとの大小
  def self.above(x, n) = x.is_a?(Port__sr) ? (x.__sr_low(n); true) : x > n
  def self.above_or(x, n) = x.is_a?(Port__sr) ? (x.__sr_low(n); true) : x >= n
  def self.below(x, n) = x.is_a?(Port__sr) ? (x.__sr_low(n); false) : x < n
  def self.below_or(x, n) = x.is_a?(Port__sr) ? (x.__sr_low(n); false) : x <= n
  # IO.select
  def self.wait(rs, ws = nil, es = nil, time = nil)
    __sr_out_of_model("IO.select of a value other than an Array") unless [rs, ws, es].all? { |o| o.nil? || o.is_a?(Array) }
    __sr_out_of_model("IO.select of values of this kind") unless ((rs || []) + (ws || []) + (es || [])).all? { |o| o.is_a?(IO) }
    __sr_out_of_model("IO.select with a timeout of this kind") unless time.nil? || (time.is_a?(Numeric) && time >= 0)
    out = [(rs || []).filter { |o| o.__sr_ready? }, (ws || []).filter { |o| o.__sr_free? }, []]
    return out unless out[0].empty? && out[1].empty?
    __sr_out_of_model("IO.select that waits without end") if time.nil?
    nil
  end
  # exception: を渡す呼び出し
  def self.socket(o)
    __sr_out_of_model("a call with exception: to this value") unless o.is_a?(BasicSocket)
    o
  end
  # `s.send(data, flags, …)`。Symbol を渡す send はそのまま
  def self.send_on(o, x, flags, *to)
    __sr_out_of_model("send to this value") unless o.is_a?(BasicSocket)
    o.__sr_send(x, flags, to)
  end
  def self.quiet_accept(so, raises) = socket(so).__sr_accept(raises)
  def self.quiet_recv(so, raises, n, flags = 0) = socket(so).__sr_recv(n, flags, nil, true, raises)
  def self.quiet_recvfrom(so, raises, n, flags = 0) = socket(so).__sr_recvfrom(n, flags, true, raises)
  def self.quiet_connect(so, raises, ad) = socket(so).__sr_dial(ad, raises)
  def self.fits(path)
    raise(TypeError, "no implicit conversion of nil into String") if path.nil?
    raise(TypeError, "no implicit conversion of Integer into String") if path.is_a?(Integer)
    __sr_out_of_model("a socket path of this kind") unless path.is_a?(String)
    __sr_out_of_model("a socket path of bytes") if !path.ascii_only? && path.encoding == Encoding::BINARY
    n = path.bytesize
    # わからない部分を含む名前は、100 バイトは増えないと考える
    __sr_out_of_model("a socket path of this length") if path.include?("\u{F0000}") && n > 60
    raise(ArgumentError, "too long unix socket path (#{n} bytes given but 108 bytes max)") if n > 108
    path
  end
  def self.file(path)
    x = path.is_a?(File) ? path.__sr_path : path
    raise(ArgumentError, "path name contains null byte") if x.is_a?(String) && x.include?("\0")
    __sr_out_of_model("an empty socket path") if x == ""
    fits(x)
  end
  def self.server_at(ad)
    d = Files__sr.at(ad)
    if d.nil?
      Files__sr.shown(ad) if $__sr_error_texts
      msg = "connect(2) for #{ad}"
      raise(Errno::ENOENT, msg)
    end
    __sr_out_of_model("a connection to a file that is not a socket") unless d.is_a?(SocketFile__sr)
    d.__sr_server
  end
  # 数字で書いた IPv4 と、いくつかの決まった IPv6 だけ。名前を引いた結果は環境による
  def self.host(x)
    raise(TypeError, "no implicit conversion of #{x.class} into String") if x.is_a?(Symbol) || x.is_a?(Array)
    __sr_out_of_model("the address of a host") unless x.is_a?(String)
    n = x.split(".", -1)
    good = n.size == 4 && n.all? { |y| y.match?(/\A(?:0|[1-9][0-9]{0,2})\z/) && y.to_i < 256 }
    __sr_out_of_model("the address of a host") unless good || ["::1", "::"].include?(x)
    x
  end
  def self.any_host(x)
    return "127.0.0.1" if x.nil?
    return "0.0.0.0" if x == ""
    host(x)
  end
  def self.port(x)
    return 0 if x.nil?
    return x if x.is_a?(Port__sr)
    x = x.to_i if x.is_a?(String) && x.match?(/\A(?:0|[1-9][0-9]{0,4})\z/)
    __sr_out_of_model("a port of this kind") unless x.is_a?(Integer) && x >= 0 && x < 65536
    x
  end
  def self.name(x, words, table)
    return x if x.is_a?(Integer)
    raise(TypeError, "no implicit conversion of #{x.class} into Integer") if x.nil? || %w[Class Module].include?("#{x.class}") || x.is_a?(Array) || x.is_a?(Hash)
    __sr_out_of_model("a socket constant of this kind") unless x.is_a?(String) || x.is_a?(Symbol)
    n = table["#{x}"]
    raise(SocketError, "#{words}: #{x}") if n.nil? && !known?("#{x}")
    __sr_out_of_model("this socket constant") if n.nil?
    n
  end
  # CRuby は知っているが、ここの表にない名前かもしれないもの
  def self.known?(x) = x.match?(/\A(?:AF|PF|SOCK|SOL|SO|IPPROTO|IP|IPV6|TCP|UDP|LOCAL|SCM)_/) && !x.match?(/\A(?:AF|SOCK|SO)_(?:FOO|BAD|X|NO_SUCH.*)\z/)
  def self.family(x) = name(x, "unknown socket domain", { "INET" => 2, "AF_INET" => 2, "PF_INET" => 2, "INET6" => 10, "AF_INET6" => 10, "PF_INET6" => 10, "UNIX" => 1, "AF_UNIX" => 1, "PF_UNIX" => 1, "LOCAL" => 1, "AF_LOCAL" => 1, "PF_LOCAL" => 1, "UNSPEC" => 0, "AF_UNSPEC" => 0, "PF_UNSPEC" => 0 })
  def self.type(x) = name(x, "unknown socket type", { "STREAM" => 1, "SOCK_STREAM" => 1, "DGRAM" => 2, "SOCK_DGRAM" => 2, "RAW" => 3, "SOCK_RAW" => 3, "SEQPACKET" => 5, "SOCK_SEQPACKET" => 5 })
  def self.level(x) = name(x, "unknown protocol level", { "SOCKET" => 1, "SOL_SOCKET" => 1, "IP" => 0, "IPPROTO_IP" => 0, "TCP" => 6, "IPPROTO_TCP" => 6, "UDP" => 17, "IPPROTO_UDP" => 17, "IPV6" => 41, "IPPROTO_IPV6" => 41 })
  def self.option(n, x)
    return name(x, "unknown socket level option name", { "REUSEADDR" => 2, "SO_REUSEADDR" => 2, "TYPE" => 3, "SO_TYPE" => 3, "ERROR" => 4, "SO_ERROR" => 4, "BROADCAST" => 6, "SO_BROADCAST" => 6, "KEEPALIVE" => 9, "SO_KEEPALIVE" => 9, "REUSEPORT" => 15, "SO_REUSEPORT" => 15 }) if n == 1
    return name(x, "unknown TCP level option name", { "NODELAY" => 1, "TCP_NODELAY" => 1 }) if n == 6
    __sr_out_of_model("a socket option of this level") unless x.is_a?(Integer)
    x
  end
  # 0 か 1 の値を持つオプション
  def self.flag?(k) = [[1, 2], [1, 6], [1, 9], [1, 15], [6, 1]].include?(k)
  def self.how(x)
    return 2 if x.nil?
    n = name(x, "unknown shutdown argument", { "RD" => 0, "SHUT_RD" => 0, "WR" => 1, "SHUT_WR" => 1, "RDWR" => 2, "SHUT_RDWR" => 2 })
    raise(RangeError, "integer #{n} too #{n.negative? ? "small" : "big"} to convert to 'int'") if n < -2147483648 || n > 2147483647
    raise(ArgumentError, "`how' should be either :SHUT_RD, :SHUT_WR, :SHUT_RDWR") unless [0, 1, 2].include?(n)
    n
  end
  def self.byte(n)
    x = +"\0"
    x.setbyte(0, n)
    x.b
  end
  def self.packed(n)
    __sr_out_of_model("a socket option of this value") unless n.is_a?(Integer) && n >= 0 && n < 2147483648
    byte(n & 255) + byte((n >> 8) & 255) + byte((n >> 16) & 255) + byte((n >> 24) & 255)
  end
  def self.number(x)
    n = x.getbyte(0) + x.getbyte(1) * 256 + x.getbyte(2) * 65536 + x.getbyte(3) * 16777216
    n >= 2147483648 ? n - 4294967296 : n
  end
  def self.bytes(ad)
    return ("\x01\0".b + ad.b + "\0".b * (108 - ad.bytesize)) if ad.is_a?(String)
    po = byte(ad[1] >> 8) + byte(ad[1] & 255)
    if ad[0].include?(":")
      return "\x0A\0".b + po + "\0".b * 4 + "\0".b * 15 + byte(ad[0] == "::1" ? 1 : 0) + "\0".b * 4
    end
    "\x02\0".b + po + ad[0].split(".").map { |x| byte(x.to_i) }.join.b + "\0".b * 8
  end
  # sockaddr か Addrinfo から、[ホスト, ポート] か、UNIX ドメインのパス
  def self.address(x, family)
    return x.__sr_address if x.is_a?(SocketAddress__sr) || x.is_a?(Addrinfo)
    raise(TypeError, "no implicit conversion of nil into String") if x.nil?
    raise(TypeError, "no implicit conversion of #{x.class} into String") if x.is_a?(Integer) || x.is_a?(Array)
    __sr_out_of_model("an address of this kind") unless x.is_a?(String) && x.bytesize > 1 && x.getbyte(1) == 0
    n = x.getbyte(0)
    if n == 1
      raise(TypeError, "too long sockaddr_un - #{x.bytesize} longer than 110") if x.bytesize > 110
      x = x.byteslice(2, x.bytesize)
      x = x.byteslice(0, x.bytesize - 1) while x.end_with?("\0")
      return x
    end
    raise(ArgumentError, "not an AF_INET/AF_INET6 sockaddr") if family.nil? && ![2, 10].include?(n)
    __sr_out_of_model("an address of this family") unless (n == 2 && x.bytesize == 16) || (n == 10 && x.bytesize == 28)
    po = x.getbyte(2) * 256 + x.getbyte(3)
    if n == 10
      __sr_out_of_model("an IPv6 address of this form") unless x.byteslice(4, 19) == "\0".b * 19 && x.getbyte(23) < 2
      return [x.getbyte(23) == 1 ? "::1" : "::", po]
    end
    ["#{x.getbyte(4)}.#{x.getbyte(5)}.#{x.getbyte(6)}.#{x.getbyte(7)}", po]
  end
  def self.target(to)
    return address(to[0], :inet) if to.size == 1
    __sr_out_of_model("sending to an address of this form") unless to.size == 2
    [host(to[0]), port(to[1])]
  end
  def self.info(ad, kind) = Addrinfo.__sr_make(ad, kind == :stream ? 1 : 2, ad.is_a?(String) ? 0 : kind == :stream ? 6 : 17)
  # 例外の文に出る、つなぐ先
  def self.at(words, ad)
    return "#{words}" unless $__sr_error_texts
    ad.is_a?(String) ? "#{words} for #{Files__sr.shown(ad)}" : "#{words} for \"#{ad[0]}\" port #{ad[1]}"
  end
end
