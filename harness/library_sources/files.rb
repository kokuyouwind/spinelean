# ファイルとパイプの代わりのクラスを、spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-program-files.md）。
# ファイルの中身はプログラムの中だけに持つ。はじめからあるファイルのことは何も言わず、聞かれたら対象外で止める。1行に1つの文だけを書く。
class FileData__sr
  def __sr_library = nil
  def initialize
    @io = StringIO.new(+"")
    @writer = nil
    @version = 0
    @null = false
  end
  # 書いたものを捨てる `/dev/null` か
  def null = @null
  def __sr_discard
    @null = true
  end
  def io = @io
  # 長さを変える。伸びた所は 0 のバイト
  def resize(n)
    if n > @io.size
      @io.seek(@io.size)
      @io.write("\0" * (n - @io.size))
    elsif n < @io.size
      @io.truncate(n)
      changed
    end
  end
  # まだディスクに出ていない書き込みを持つハンドル
  def writer = @writer
  def hold(h)
    @writer = h
  end
  # 書いてある所が変わった回数。終わりに足すだけなら変わらない
  def version = @version
  def changed
    @version += 1
  end
end
class IO
  def __sr_library = nil
  include Enumerable
  def initialize(data, path, reads, writes, appends, binary, pipe)
    @data = data
    @path = path
    @reads = reads
    @writes = writes
    @appends = appends
    @binary = binary
    @pipe = pipe
    @pos = 0
    # 先に読んである所の終わり。@pos 以下なら、先読みはない
    @ahead = 0
    @version = 0
    @lineno = 0
    @sync = pipe && writes
    @closed = false
    @peer = nil
  end
  def __sr_join(h)
    @peer = h
  end
  def __sr_path = @path
  # 中身。たまっている自分の書き込みは先に出す
  def __sr_data
    raise(IOError, "closed stream") if @closed
    __sr_out_of_model("the size of a pipe") if @pipe
    __sr_settle
    @data
  end
  # 読んで空いた所までの位置
  def __sr_taken = @ahead > @pos ? @ahead : @pos
  def self.pipe
    d = FileData__sr.new
    r = IO.new(d, nil, true, false, false, false, true)
    w = IO.new(d, nil, false, true, false, false, true)
    r.__sr_join(w)
    w.__sr_join(r)
    return [r, w] unless block_given?
    begin
      yield [r, w]
    ensure
      r.close
      w.close
    end
  end
  # 渡せるのは、開いた File・パイプとファイルの名前。はじめから終わりまで写す
  def self.copy_stream(from, to)
    a = from.is_a?(IO) ? from : Files__sr.open(from, "rb", nil)
    b = to.is_a?(IO) ? to : Files__sr.open(to, "wb", nil)
    __sr_out_of_model("IO.copy_stream of a stream that is not opened for this") if a.closed? || b.closed? || !a.__sr_reads? || !b.__sr_writes?
    s = a.read || ""
    b.write(s)
    b.flush
    a.close unless from.is_a?(IO)
    b.close unless to.is_a?(IO)
    s.bytesize
  end
  def __sr_reads? = @reads
  def __sr_writes? = @writes
  def __sr_open
    raise(IOError, "closed stream") if @closed
  end
  def __sr_reading
    raise(IOError, "closed stream") if @closed
    raise(IOError, "not opened for reading") unless @reads
    __sr_settle
    __sr_out_of_model("reading a file that has writes not yet flushed by another handle") if @data.writer
    __sr_out_of_model("reading a file that was changed after a part of it was read ahead") if @ahead > @pos && @version != @data.version
    @data.io.seek(@pos)
    @data.io
  end
  # たまっている自分の書き込みを出す
  def __sr_settle
    @data.hold(nil) if @data.writer.equal?(self)
  end
  # 終わりまで読むもの。パイプは、書く側が閉じるまで終わりがわからない
  def __sr_whole
    io = __sr_reading
    __sr_out_of_model("reading a pipe to the end before its writer is closed") if @pipe && !@peer.closed?
    io
  end
  # 位置を進める。1行や1文字を読むものは、まとめて先に読む
  def __sr_fill(to)
    @version = @data.version if @ahead <= @pos
    @ahead = @pos if @ahead < @pos
    n = @data.io.size
    @ahead = @ahead + 8192 > n ? n : @ahead + 8192 while @ahead < to || (@ahead == @pos && @ahead < n)
  end
  def __sr_as_text(s) = @binary && s ? s.b : s
  def __sr_writing
    raise(IOError, "closed stream") if @closed
    raise(IOError, "not opened for writing") unless @writes
    raise(Errno::EPIPE) if @pipe && @peer.closed?
    __sr_out_of_model("two handles that write to one file") if @data.writer && !@data.writer.equal?(self)
    @ahead = 0
  end
  def __sr_put(s)
    return s.bytesize if @data.null
    io = @data.io
    at = @appends || @pipe ? io.size : @pos
    if at < io.size
      @data.changed
    elsif at > io.size
      io.seek(io.size)
      io.write("\0" * (at - io.size))
    end
    io.seek(at)
    n = io.write(s)
    @pos = io.pos
    __sr_out_of_model("writing so much to a pipe that the program may stop") if @pipe && io.size - @peer.__sr_taken > 32768
    n
  end
  def write(*xs)
    xs = xs.map { |x| Files__sr.string(x) }
    return 0 if xs.size == 1 && xs[0].empty?
    __sr_writing
    n = 0
    xs.each { |x| n += __sr_put(x) }
    @data.hold(self) unless @sync || @pipe
    n
  end
  def syswrite(x)
    s = Files__sr.string(x)
    __sr_writing
    __sr_out_of_model("syswrite after a write that is not yet flushed") if @data.writer
    __sr_put(s)
  end
  def write_nonblock(x)
    s = Files__sr.string(x)
    __sr_writing
    __sr_settle
    __sr_put(s)
  end
  def <<(x)
    write(x)
    self
  end
  def putc(x)
    __sr_out_of_model("putc of this value") unless x.is_a?(String) && x.ascii_only? && !x.empty?
    write(x[0])
    x
  end
  # パイプの先読みは、位置を動かそうとしたり flush を呼んだりすると、なくなる
  def __sr_keeps
    __sr_out_of_model("moving in a pipe after a part of it was read ahead") if @pipe && @ahead > @pos
  end
  def flush
    __sr_open
    __sr_keeps
    __sr_settle
    self
  end
  def fsync
    flush
    raise(Errno::EINVAL) if @pipe
    0
  end
  def fdatasync = fsync
  def sync
    __sr_open
    @sync
  end
  def sync=(x)
    __sr_open
    __sr_out_of_model("IO#sync= after a write that is not yet flushed") if @data.writer.equal?(self)
    # パイプの書き出していない分は、読む側から見えない
    __sr_out_of_model("turning off sync of a pipe") if @pipe && !x
    @sync = x ? true : false
    x
  end
  def close
    return nil if @closed
    __sr_settle
    @closed = true
    nil
  end
  def closed? = @closed
  def close_write
    return nil if @closed
    raise(IOError, "closing non-duplex IO for writing") unless @writes && !@reads
    close
  end
  def close_read
    return nil if @closed
    raise(IOError, "closing non-duplex IO for reading") unless @reads && !@writes
    close
  end
  # 読む長さ
  def __sr_length(n, negative)
    raise(TypeError, "no implicit conversion from nil to integer") if n.nil?
    raise(TypeError, "no implicit conversion of String into Integer") if n.is_a?(String)
    __sr_out_of_model("reading with a length of this kind") unless n.is_a?(Integer) && n.abs < 4611686018427387904
    raise(ArgumentError, "#{negative}") if n.negative?
  end
  # n バイトまで読む。先読みがあれば、それだけを返す
  def __sr_part(n)
    @data.io.seek(@pos)
    n = @ahead - @pos if @ahead > @pos && n > @ahead - @pos
    s = @data.io.read(n)
    @pos = @data.io.pos
    s
  end
  # 読んだものを入れる文字列
  def __sr_buffer(buf)
    return if buf.nil?
    __sr_out_of_model("reading into a value that is not a String") unless buf.is_a?(String)
    # 凍結した文字列なら、読む前に例外になる
    buf.replace(buf)
  end
  def __sr_give(s, buf)
    return s if buf.nil?
    __sr_into(buf, s)
    s ? buf : nil
  end
  # 渡された文字列に入れる。文字の種類は、渡された文字列のものが残る
  def __sr_into(buf, s)
    __sr_buffer(buf)
    t = s || ""
    buf.replace(t.ascii_only? ? (buf + t).byteslice(buf.bytesize, t.bytesize) : t.dup.force_encoding(buf.encoding))
  end
  def read(n = nil, buf = nil)
    if n.nil?
      s = __sr_whole.read
      @pos = @data.io.pos
      @ahead = 0
      return __sr_give(__sr_as_text(s), buf)
    end
    __sr_length(n, "negative length #{n} given")
    __sr_buffer(buf)
    io = __sr_reading
    __sr_out_of_model("reading more than a pipe has before its writer is closed") if @pipe && !@peer.closed? && io.size - @pos < n
    return __sr_give("".b, buf) if n.zero?
    s = io.read(n)
    @pos = io.pos
    __sr_give(s, buf)
  end
  def __sr_some(n, buf)
    s = __sr_part(n)
    __sr_into(buf, s) if buf
    raise(EOFError, "end of file reached") if s.nil?
    buf || s
  end
  def __sr_nothing? = @pipe && !@peer.closed? && @pos == @data.io.size
  def readpartial(n, buf = nil)
    __sr_length(n, "negative length #{n} given")
    __sr_buffer(buf)
    __sr_reading
    return __sr_give("".b, buf) if n.zero?
    __sr_out_of_model("reading an empty pipe before its writer is closed") if __sr_nothing?
    __sr_some(n, buf)
  end
  def sysread(n, buf = nil)
    __sr_length(n, "negative string size (or size too big)")
    __sr_buffer(buf)
    __sr_out_of_model("sysread of 0 bytes into a String") if n.zero? && buf
    return "".b if n.zero?
    __sr_reading
    raise(IOError, "sysread for buffered IO") if @ahead > @pos
    __sr_out_of_model("reading an empty pipe before its writer is closed") if __sr_nothing?
    __sr_some(n, buf)
  end
  def read_nonblock(n, buf = nil) = __sr_nonblock(n, buf, true)
  def __sr_nonblock(n, buf, raises)
    __sr_length(n, "negative length #{n} given")
    __sr_buffer(buf)
    # ほかの読み方と違って、読める開き方かを先に調べない
    __sr_out_of_model("read_nonblock of a stream that is not opened for reading") unless @reads || @closed
    __sr_reading
    return __sr_give("".b, buf) if n.zero?
    if __sr_nothing?
      return :wait_readable unless raises
      __sr_out_of_model("IO::EAGAINWaitReadable")
    end
    if !raises && @pos >= @data.io.size
      __sr_into(buf, nil) if buf
      return nil
    end
    __sr_some(n, buf)
  end
  def __sr_line(sep, limit)
    io = __sr_reading
    __sr_out_of_model("a line separator or a limit of this kind") unless sep == :__sr_unset || sep.nil? || sep.is_a?(String) || sep.is_a?(Integer)
    return "" if sep == 0 || limit == 0
    __sr_out_of_model("a limit of a line in a binary file") if @binary && (sep.is_a?(Integer) || limit != :__sr_unset)
    s = sep == :__sr_unset ? io.gets : limit == :__sr_unset ? io.gets(sep) : io.gets(sep, limit)
    to = io.pos
    __sr_out_of_model("reading a line that a pipe has not finished") if @pipe && !@peer.closed? && to == io.size && (s.nil? || !(sep == :__sr_unset && s.end_with?("\n")))
    if s
      __sr_fill(to)
      @lineno += 1
    end
    @pos = to
    __sr_as_text(s)
  end
  def __sr_chomp(s, sep)
    return s if s.nil?
    __sr_out_of_model("chomp: with a line separator") unless sep == :__sr_unset || sep.is_a?(Integer)
    s.chomp
  end
  def gets(sep = :__sr_unset, limit = :__sr_unset) = __sr_line(sep, limit)
  def __sr_gets(sep, limit) = __sr_chomp(__sr_line(sep, limit), sep)
  def readline(sep = :__sr_unset, limit = :__sr_unset)
    s = __sr_line(sep, limit)
    raise(EOFError, "end of file reached") if s.nil?
    s
  end
  def __sr_readline(sep, limit) = __sr_chomp(readline(sep, limit), sep)
  def __sr_limit(sep, limit, name)
    raise(ArgumentError, "invalid limit: 0 for #{name}") if sep == 0 || limit == 0
  end
  def readlines(sep = :__sr_unset, limit = :__sr_unset) = __sr_readlines(sep, limit, false)
  def __sr_readlines(sep, limit, chomp)
    __sr_limit(sep, limit, "readlines")
    __sr_whole
    out = []
    while (s = __sr_line(sep, limit))
      out << (chomp ? __sr_chomp(s, sep) : s)
    end
    out
  end
  def each
    __sr_out_of_model("IO#each without a block") unless block_given?
    __sr_reading
    while (s = __sr_line(:__sr_unset, :__sr_unset))
      yield s
    end
    self
  end
  def each_line(sep = :__sr_unset, limit = :__sr_unset)
    __sr_out_of_model("IO#each_line without a block") unless block_given?
    __sr_limit(sep, limit, "each_line")
    __sr_reading
    while (s = __sr_line(sep, limit))
      yield s
    end
    self
  end
  def __sr_each_line(sep, limit)
    __sr_limit(sep, limit, "each_line")
    __sr_reading
    while (s = __sr_line(sep, limit))
      yield __sr_chomp(s, sep)
    end
    self
  end
  # CRuby は先に、あれば size を聞く（each_cons は、それが n より小さければ何もしない）。パイプに size はない
  def each_slice(n)
    __sr_out_of_model("IO#each_slice of this form") unless block_given? && n.is_a?(Integer) && n.positive?
    size unless @pipe
    out = []
    each do |x|
      out << x
      if out.size == n
        yield out
        out = []
      end
    end
    yield out unless out.empty?
    self
  end
  def each_cons(n)
    __sr_out_of_model("IO#each_cons of this form") unless block_given? && n.is_a?(Integer) && n.positive?
    return self if !@pipe && size < n
    out = []
    each do |x|
      out = out.drop(1) if out.size == n
      out += [x]
      yield out.dup if out.size == n
    end
    self
  end
  # 次の1バイトがあるかを見る。見るだけで先読みになる
  def __sr_more
    io = __sr_reading
    __sr_out_of_model("reading an empty pipe before its writer is closed") if __sr_nothing?
    __sr_fill(@pos)
    io
  end
  def getc
    io = __sr_more
    s = @binary ? io.read(1) : io.getc
    __sr_fill(io.pos)
    @pos = io.pos
    s
  end
  def getbyte
    io = __sr_more
    s = io.getbyte
    @pos = io.pos
    s
  end
  def readchar
    s = getc
    raise(EOFError, "end of file reached") if s.nil?
    s
  end
  def readbyte
    s = getbyte
    raise(EOFError, "end of file reached") if s.nil?
    s
  end
  def each_char
    __sr_out_of_model("IO#each_char without a block") unless block_given?
    while (s = getc)
      yield s
    end
    self
  end
  def each_codepoint
    __sr_out_of_model("IO#each_codepoint without a block") unless block_given?
    while (s = getc)
      yield s.ord
    end
    self
  end
  def each_byte
    __sr_out_of_model("IO#each_byte without a block") unless block_given?
    # CRuby は Errno::EBADF にし、文に番号が入る
    __sr_out_of_model("IO#each_byte of a stream not opened for reading") unless @closed || @reads
    while (s = getbyte)
      yield s
    end
    self
  end
  def ungetc(x) = __sr_unget(x)
  def ungetbyte(x) = __sr_unget(x)
  # 読んだばかりのものを戻すときだけ。違うものは、ファイルの中身と先読みが分かれる
  def __sr_unget(x)
    io = __sr_reading
    return nil if x.nil?
    n = x.is_a?(String) ? x.bytesize : 1
    io.seek(@pos - n) if @pos >= n
    same = @pos >= n && (x.is_a?(String) ? n.zero? || io.read(n) == x.b : io.getbyte == x)
    __sr_out_of_model("putting back something other than what was just read") unless same
    @ahead = @pos if @ahead < @pos
    @version = @data.version
    @pos -= n
    nil
  end
  def eof?
    io = __sr_more
    @pos >= io.size
  end
  def eof = eof?
  def __sr_seekable
    __sr_open
    __sr_keeps
    raise(Errno::ESPIPE) if @pipe
    __sr_settle
  end
  def pos
    __sr_seekable
    @pos
  end
  def tell = pos
  def __sr_move(n)
    @pos = n
    @ahead = 0
  end
  def pos=(n)
    __sr_pos(n)
  end
  def __sr_pos(n)
    raise(TypeError, "no implicit conversion from nil to integer") if n.nil?
    raise(TypeError, "no implicit conversion of String into Integer") if n.is_a?(String)
    __sr_out_of_model("a position of this kind") unless n.is_a?(Integer) && n.abs < 4611686018427387904
    __sr_seekable
    raise(Errno::EINVAL, "#{Files__sr.__sr_failed("Invalid argument", "rb_io_set_pos", @path)}") if n.negative?
    __sr_move(n)
  end
  def seek(n, whence = 0)
    __sr_out_of_model("IO#seek with values of this kind") unless n.is_a?(Integer) && n.abs < 4611686018427387904 && [0, 1, 2, :SET, :CUR, :END].include?(whence)
    __sr_seekable
    m = [0, :SET].include?(whence) ? n : [1, :CUR].include?(whence) ? @pos + n : @data.io.size + n
    raise(Errno::EINVAL, "#{Files__sr.__sr_failed("Invalid argument", "rb_io_seek", @path)}") if m.negative?
    __sr_move(m)
    0
  end
  def rewind
    __sr_seekable
    __sr_move(0)
    @lineno = 0
    0
  end
  def lineno
    __sr_open
    raise(IOError, "not opened for reading") unless @reads
    @lineno
  end
  def lineno=(n)
    __sr_open
    raise(IOError, "not opened for reading") unless @reads
    __sr_out_of_model("IO#lineno= with a value of this kind") unless n.is_a?(Integer) && n.abs < 2147483648
    @lineno = n
  end
  def pread(n, at, buf = nil)
    __sr_out_of_model("IO#pread with values of this kind") unless n.is_a?(Integer) && n.positive? && at.is_a?(Integer) && !at.negative?
    __sr_buffer(buf)
    __sr_open
    raise(Errno::ESPIPE) if @pipe
    raise(IOError, "not opened for reading") unless @reads
    __sr_out_of_model("reading a file that has writes not yet flushed") if @data.writer
    @data.io.seek(at)
    s = @data.io.read(n)
    __sr_into(buf, s) if buf
    raise(EOFError, "end of file reached") if s.nil?
    buf || s
  end
  # Enumerable を include したクラスを継承したクラスには size を足せないので、File ではなくここに書く
  def size
    raise(NoMethodError, "undefined method 'size' for an instance of IO") if @pipe
    __sr_open
    __sr_settle
    __sr_out_of_model("the size of a file that has writes not yet flushed by another handle") if @data.writer
    @data.io.size
  end
  def binmode
    __sr_open
    @binary = true
    self
  end
  def binmode?
    __sr_open
    @binary
  end
  def inspect
    return @closed ? "#<File:#{Files__sr.shown(@path)} (closed)>" : "#<File:#{Files__sr.shown(@path)}>" unless @pipe
    __sr_out_of_model("the file descriptor of a pipe") unless @closed
    "#<IO:(closed)>"
  end
end
class File < IO
  def __sr_library = nil
  def path = Files__sr.shown(@path)
  def truncate(n)
    __sr_open
    raise(IOError, "not opened for writing") unless @writes
    __sr_out_of_model("truncating a file to this length") unless n.is_a?(Integer) && n.abs < 1000000
    raise(Errno::EINVAL, "#{Files__sr.__sr_failed("Invalid argument", "rb_file_truncate", @path)}") if n.negative?
    __sr_out_of_model("truncating a file that has writes not yet flushed by another handle") if @data.writer && !@data.writer.equal?(self)
    flush
    @data.resize(n)
    0
  end
  # `__sr_` の付いた名前は、キーワード引数を位置で受け取る形。付かないものは、渡せる引数の数を CRuby に合わせる
  def self.open(path, mode = "r", perm = nil)
    f = Files__sr.open(path, mode, nil)
    return f unless block_given?
    begin
      yield f
    ensure
      f.close
    end
  end
  def self.__sr_open(path, mode, perm, encoding)
    f = Files__sr.open(path, mode, encoding)
    return f unless block_given?
    begin
      yield f
    ensure
      f.close
    end
  end
  def self.read(path, n = nil, at = nil, options = nil)
    __sr_out_of_model("File.read with options of this kind") unless options.nil?
    File.__sr_read(path, n, at, nil, "r")
  end
  def self.__sr_read(path, n, at, encoding, mode)
    __sr_out_of_model("reading from a place of this kind") unless at.nil? || at.is_a?(Integer)
    raise(ArgumentError, "negative offset #{at} given") if at && at.negative?
    f = Files__sr.open(path, mode, encoding)
    f.__sr_pos(at) if at
    s = f.read(n)
    f.close
    s
  end
  def self.binread(path, n = nil, at = nil) = File.__sr_read(path, n, at, nil, "rb")
  def self.write(path, x, at = nil) = File.__sr_write(path, x, at, nil, "w")
  def self.__sr_write(path, x, at, encoding, mode)
    __sr_out_of_model("writing to a place of this kind") unless at.nil? || (at.is_a?(Integer) && !at.negative? && mode == "w")
    f = Files__sr.open(path, at.nil? ? mode : 65, encoding)
    f.__sr_pos(at) if at
    n = f.write(x)
    f.close
    n
  end
  def self.binwrite(path, x, at = nil)
    __sr_out_of_model("File.binwrite with a place") unless at.nil?
    File.__sr_write(path, x, nil, nil, "wb")
  end
  def self.readlines(path, sep = :__sr_unset, limit = :__sr_unset) = File.__sr_readlines(path, sep, limit, false, nil)
  def self.__sr_readlines(path, sep, limit, chomp, encoding)
    f = Files__sr.open(path, "r", encoding)
    xs = f.__sr_readlines(sep, limit, chomp)
    f.close
    xs
  end
  def self.foreach(path, sep = :__sr_unset, limit = :__sr_unset)
    __sr_out_of_model("File.foreach without a block") unless block_given?
    File.__sr_foreach(path, sep, limit, false, nil) { |x| yield x }
  end
  def self.__sr_foreach(path, sep, limit, chomp, encoding)
    f = Files__sr.open(path, "r", encoding)
    begin
      while (s = chomp ? f.__sr_gets(sep, limit) : f.gets(sep, limit))
        yield s
      end
    ensure
      f.close
    end
    nil
  end
  def self.exist?(path) = !Files__sr.at(path).nil?
  def self.file?(path) = Files__sr.at(path).is_a?(FileData__sr)
  def self.directory?(path) = Files__sr.at(path) == :dir
  def self.size(path) = Files__sr.settled(path).io.size
  def self.size?(path)
    return nil unless File.exist?(path)
    n = File.size(path)
    n.zero? ? nil : n
  end
  def self.zero?(path) = File.exist?(path) && File.file?(path) && File.size(path).zero?
  def self.empty?(path) = File.zero?(path)
  def self.delete(*paths)
    paths.each { |x| Files__sr.remove(x) }
    paths.size
  end
  def self.unlink(*paths) = File.delete(*paths)
  def self.rename(from, to)
    Files__sr.rename(from, to)
    0
  end
  def self.truncate(path, n)
    File.open(path, "r+") { |f| f.truncate(n) }
    0
  end
  def self.join(*xs) = Files__sr.join(xs, 0)
  def self.basename(path, suffix = nil)
    s = Files__sr.text(path)
    return "" if s.empty?
    b = s.split("/").reject { |x| x.empty? }[-1]
    return "/" if b.nil?
    return b if suffix.nil?
    if suffix == ".*"
      e = File.extname(b)
      return e.empty? ? b : b[0, b.size - e.size]
    end
    b.end_with?(suffix) && b != suffix ? b[0, b.size - suffix.size] : b
  end
  def self.dirname(path, level = 1)
    __sr_out_of_model("File.dirname with a level") unless level == 1
    s = Files__sr.text(path)
    s = s[0, s.size - 1] while s.size > 1 && s.end_with?("/")
    i = s.rindex("/")
    return "." if i.nil?
    s = s[0, i]
    s = s[0, s.size - 1] while s.end_with?("/")
    s.empty? ? "/" : s
  end
  def self.extname(path)
    b = File.basename(path)
    k = 0
    k += 1 while k < b.size && b[k] == "."
    i = b.rindex(".")
    i.nil? || i <= k - 1 ? "" : i == b.size - 1 ? "." : b[i, b.size - i]
  end
  def self.expand_path(path, base = nil) = Files__sr.expand(path, base)
  def self.absolute_path(path, base = nil) = Files__sr.expand(path, base)
  def self.split(path) = [File.dirname(path), File.basename(path)]
end
class Dir
  def __sr_library = nil
  def self.exist?(path) = Files__sr.at(path) == :dir
  def self.mkdir(path, perm = nil)
    Files__sr.make_dir(path)
    0
  end
  def self.rmdir(path)
    Files__sr.remove_dir(path)
    0
  end
  def self.delete(path) = Dir.rmdir(path)
  def self.unlink(path) = Dir.rmdir(path)
  def self.children(path, enc = nil) = Files__sr.children(path, enc, false)
  def self.entries(path, enc = nil) = Files__sr.children(path, enc, true)
  def self.each_child(path, enc = nil)
    __sr_out_of_model("Dir.each_child without a block") unless block_given?
    Files__sr.children(path, enc, false).each { |x| yield x }
    nil
  end
  def self.empty?(path) = !Files__sr.at(path).is_a?(FileData__sr) && Files__sr.names(Files__sr.dir_key(path, "rb_dir_s_empty_p")).empty?
  def self.mktmpdir(prefix = nil, parent = nil)
    __sr_out_of_model("Dir.mktmpdir in a given directory") unless parent.nil?
    __sr_out_of_model("Dir.mktmpdir with a prefix of this kind") unless prefix.nil? || prefix.is_a?(String)
    $__sr_dirs += 1
    path = "/\u{F0000}tmp/d#{$__sr_dirs}"
    $__sr_files[path] = :dir
    $__sr_new_dirs[path] = true
    return path unless block_given?
    begin
      yield path
    ensure
      Files__sr.remove_tree(path)
    end
  end
end
module Files__sr
  # 名前のわからない部分（プロセス番号・一時ディレクトリ）を含む文字列は、結果に出せない
  def self.shown(s)
    __sr_out_of_model("a path that contains a process number or the name of a temporary directory") if s.include?("\u{F0000}")
    s
  end
  # 書くものを文字列にする。書き換えが名前を変えたクラスは、違う名前になるので断る
  def self.string(x)
    s = "#{x}"
    __sr_out_of_model("the name of a class in a file") if s.include?("__sr_") && !x.is_a?(String)
    s
  end
  def self.text(x)
    raise(ArgumentError, "path name contains null byte") if x.is_a?(String) && x.include?("\0")
    return x if x.is_a?(String)
    return x.__sr_path if x.is_a?(File)
    raise(TypeError, "no implicit conversion of nil into String") if x.nil?
    raise(TypeError, "no implicit conversion of Integer into String") if x.is_a?(Integer)
    __sr_out_of_model("a path that is not a String")
  end
  # 同じファイルを指す書き方をそろえる
  def self.key(x)
    s = text(x)
    __sr_out_of_model("a path of this form") if s.empty? || s.start_with?("~") || s.start_with?("|")
    __sr_out_of_model("a path of bytes") if !s.ascii_only? && s.encoding == Encoding::BINARY
    parts = s.split("/").reject { |y| y.empty? || y == "." }
    top = s.start_with?("/") ? "" : $__sr_cwd == "/" ? "" : $__sr_cwd
    # はじめの場所（Dir.pwd の値）
    if s.start_with?("/") && parts[0] == "\u{F0000}cwd"
      top = "."
      parts = parts.drop(1)
    end
    return up(top, parts) if parts.include?("..")
    return top == "" ? "/" : top if parts.empty?
    "#{top}/#{parts.join("/")}"
  end
  # `..` を含む名前。プログラムが作ったディレクトリから上に戻るところだけ
  def self.up(top, parts)
    k = top
    parts.each do |y|
      if y == ".."
        __sr_out_of_model("a path with ..") unless $__sr_new_dirs.key?(k) && $__sr_files[k] == :dir
        k = parent(k)
      else
        k = "#{k}/#{y}"
      end
    end
    k
  end
  # その名前にあるもの。何もなければ nil。プログラムが触っていない名前は、はじめの状態で決まるので答えられない
  def self.at(x)
    d = state_of(key(x))
    __sr_out_of_model("whether a file exists before the program writes it") if d == :unknown
    unslashed(x) unless d.nil? || d == :dir
    d
  end
  # ディレクトリでないものを指す名前の終わりに `/` か `/.` が付いた形。例外の種類が、することごとに違う
  def self.unslashed(x)
    __sr_out_of_model("a name that ends with a slash but is not a directory") if slashed?(x)
  end
  def self.slashed?(x) = text(x).end_with?("/") || text(x).end_with?("/.")
  def self.state_of(k)
    return $__sr_files[k] if $__sr_files.key?(k)
    return :dir if k == "/" || k == "."
    return :null if k == "/dev/null"
    d = state_of(parent(k))
    return nil if d.nil?
    __sr_out_of_model("a file inside a file") if d.is_a?(FileData__sr)
    # プロセス番号の入った名前は、ほかで使っていないと考える
    return nil if k[parent(k).size, k.size].include?("\u{F0000}pid")
    # プログラムが作ったディレクトリの中身は全部わかる
    $__sr_new_dirs.key?(parent(k)) ? nil : :unknown
  end
  def self.parent(k)
    i = k.rindex("/")
    i.zero? ? "/" : k[0, i]
  end
  def self.settled(x)
    d = at(x)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_file_s_size", x)}") if d.nil?
    __sr_out_of_model("the size of something that is not a file") unless d.is_a?(FileData__sr)
    __sr_out_of_model("a file that has writes not yet flushed") if d.writer
    d
  end
  # システムコールの例外。わからない部分を含む名前は、例外の文を読まないプログラムでだけ使える
  def self.__sr_failed(words, at, path)
    t = text(path)
    shown(t) if $__sr_error_texts
    "#{words} @ #{at} - #{t}"
  end
  def self.mode(m)
    return flags(m) if m.is_a?(Integer)
    raise(TypeError, "no implicit conversion of #{m.class} into String") unless m.is_a?(String)
    name, enc = m.split(":", 2)
    b = name[0, 1]
    rest = name[1, name.size] || ""
    raise(ArgumentError, "invalid access mode #{m}") unless ["r", "w", "a"].include?(b) && ["", "+", "b", "t", "+b", "b+", "+t", "t+"].include?(rest)
    both = rest.include?("+")
    [b == "r" || both, b != "r" || both, b == "w", b == "a", b != "r", rest.include?("b"), enc]
  end
  def self.flags(m)
    __sr_out_of_model("File.open with these flags") unless (m & ~(3 | 64 | 512 | 1024)).zero? && (m & 3) < 3
    [(m & 3) != 1, (m & 3) != 0, (m & 512) != 0, (m & 1024) != 0, (m & 64) != 0, false, nil]
  end
  def self.binary?(enc)
    return false if enc.nil?
    s = "#{enc}".downcase
    return false if s == "utf-8" || s == "utf-8:utf-8"
    __sr_out_of_model("reading a file in this encoding") unless s == "binary" || s == "ascii-8bit"
    true
  end
  def self.open(x, m, enc)
    k = key(x)
    reads, writes, trunc, appends, create, bin, enc2 = mode(m)
    bin = binary?(enc || enc2) || (bin && enc.nil? && enc2.nil?)
    d = state_of(k)
    # はじめて空にして書く名前。はじめから何があっても、書き込みは失敗しないと考える
    first = d == :unknown && trunc && create
    d = first ? nil : at(x)
    unslashed(x) if d.nil?
    if d == :null
      d = FileData__sr.new
      d.__sr_discard
      return File.new(d, text(x), reads, writes, appends, bin, false)
    end
    raise(Errno::EISDIR, "#{__sr_failed("Is a directory", "rb_sysopen", x)}") if d == :dir && writes
    __sr_out_of_model("opening a directory") if d == :dir
    if d.nil?
      raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_sysopen", x)}") if !create || state_of(parent(k)).nil?
      d = FileData__sr.new
      $__sr_files[k] = d
    elsif trunc
      __sr_out_of_model("emptying a file that has writes not yet flushed") if d.writer
      d.resize(0)
    end
    File.new(d, text(x), reads, writes, appends, bin, false)
  end
  def self.remove(x)
    d = at(x)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "apply2files", x)}") if d.nil?
    __sr_out_of_model("deleting something that is not a file with File.delete") unless d.is_a?(FileData__sr)
    $__sr_files[key(x)] = nil
  end
  def self.remove_all(xs)
    xs.each { |x| remove(x) }
    xs.size
  end
  def self.rename(from, to)
    d = at(from)
    # 移す先の途中がファイルなら、移す元がなくても ENOTDIR になる
    state_of(key(to))
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_file_s_rename", "(#{text(from)}, #{text(to)})")}") if d.nil?
    __sr_out_of_model("renaming something that is not a file") if !d.is_a?(FileData__sr) || [:dir, :null].include?(state_of(key(to)))
    unslashed(to) unless state_of(key(to)) == :dir
    # 移す先。その名前に何があったかは結果に出ない（書き込みは失敗しないと考える）
    __sr_out_of_model("renaming a file to a name inside it") if key(to).start_with?("#{key(from)}/")
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_file_s_rename", "(#{text(from)}, #{text(to)})")}") if state_of(key(to)).nil? && state_of(parent(key(to))).nil?
    $__sr_files[key(from)] = nil
    $__sr_files[key(to)] = d
  end
  def self.make_dir(x)
    d = state_of(key(x))
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "dir_s_mkdir", x)}") if d.nil? && state_of(parent(key(x))).nil?
    # はじめて触る名前は、作るのに失敗しないと考える
    d = nil if d == :unknown
    unslashed(x) unless d.nil? || d == :dir
    raise(Errno::EEXIST, "#{__sr_failed("File exists", "dir_s_mkdir", x)}") unless d.nil?
    $__sr_files[key(x)] = :dir
    $__sr_new_dirs[key(x)] = true
  end
  def self.names(k) = $__sr_files.select { |f, d| d && parent(f) == k }.keys.map { |f| f[k.size + 1, f.size] }
  def self.children(x, enc, all)
    xs = mixed((all ? [".", ".."] : []) + names(dir_key(x, "dir_initialize")).each { |y| shown(y) })
    binary?(enc) ? xs.map { |y| y.b } : xs
  end
  def self.remove_dir(x)
    __sr_out_of_model("removing a directory that the program did not make") unless at(x).nil? || $__sr_new_dirs.key?(key(x))
    __sr_out_of_model("removing a file with Dir.rmdir") if at(x).is_a?(FileData__sr)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "dir_s_rmdir", x)}") if at(x).nil?
    raise(Errno::ENOTEMPTY, "#{__sr_failed("Directory not empty", "dir_s_rmdir", x)}") unless names(key(x)).empty?
    $__sr_files[key(x)] = nil
  end
  def self.remove_tree(k)
    $__sr_files.keys.each { |f| $__sr_files[f] = nil if f == k || f.start_with?("#{k}/") }
  end
  # 動かした場所によらない、絶対パスの計算
  def self.expand(x, base)
    s = text(x)
    __sr_out_of_model("a path that starts with ~") if s.start_with?("~")
    __sr_out_of_model("a path that starts with //") if s.start_with?("//")
    unless s.start_with?("/")
      __sr_out_of_model("a path relative to the working directory") if base.nil? && $__sr_cwd == "."
      s = "#{base.nil? ? $__sr_cwd : expand(base, nil)}/#{s}"
    end
    out = []
    s.split("/").each do |y|
      if y == ".."
        out.pop
      elsif !y.empty? && y != "."
        out.push(y)
      end
    end
    "/#{out.join("/")}"
  end
  def self.join(xs, depth)
    __sr_out_of_model("File.join of a deeply nested Array") if depth > 100
    out = nil
    xs.each do |x|
      raise(ArgumentError, "string contains null byte") if x.is_a?(String) && x.include?("\0")
      s = x.is_a?(Array) ? join(x, depth + 1) : text(x)
      if out.nil?
        out = +"#{s}"
      elsif out.end_with?("/") && s.start_with?("/")
        out = out[0, out.size - 1] while out.end_with?("/")
        out = "#{out}#{s}"
      else
        out = out.end_with?("/") || s.start_with?("/") ? "#{out}#{s}" : "#{out}/#{s}"
      end
    end
    out || ""
  end
  # キーワード引数を渡す呼び出し。ほかの種類のオブジェクトには、もとの形で呼ぶ
  # 引数のある each の受け手。IO#each の区切りは扱わない
  def self.not_io(o)
    __sr_out_of_model("IO#each with an argument") if o.is_a?(IO)
    o
  end
  def self.gets_chomp(o, sep = :__sr_unset, limit = :__sr_unset)
    return o.__sr_gets(sep, limit) if o.is_a?(IO)
    plain(sep)
    s = o.gets
    s.nil? ? nil : s.chomp
  end
  def self.readline_chomp(o, sep = :__sr_unset, limit = :__sr_unset)
    return o.__sr_readline(sep, limit) if o.is_a?(IO)
    plain(sep)
    o.readline.chomp
  end
  def self.readlines_chomp(o, sep = :__sr_unset, limit = :__sr_unset)
    return o.__sr_readlines(sep, limit, true) if o.is_a?(IO)
    plain(sep)
    o.readlines.map { |x| x.chomp }
  end
  def self.lines_chomp(o, sep = :__sr_unset, limit = :__sr_unset)
    unless o.is_a?(IO)
      plain(sep)
      o.each_line { |x| yield x.chomp }
      return o
    end
    o.__sr_each_line(sep, limit) { |x| yield x }
  end
  def self.plain(sep)
    __sr_out_of_model("chomp: with a line separator") unless sep == :__sr_unset
  end
  def self.quiet_read(o, raises, n, buf = nil)
    __sr_out_of_model("a call with exception: to this value") unless o.is_a?(IO)
    o.__sr_nonblock(n, buf, raises)
  end
  def self.quiet_write(o, raises, x)
    __sr_out_of_model("a call with exception: to this value") unless o.is_a?(IO)
    o.write_nonblock(x)
  end
  def self.puts_on(o, xs)
    if o.is_a?(IO)
      xs.empty? ? o.write("\n") : xs.each { |x| line(o, x, 0) }
      return nil
    end
    return o.puts if xs.empty?
    xs.each { |x| o.puts(x) }
    nil
  end
  def self.line(o, x, depth)
    __sr_out_of_model("puts of a deeply nested Array") if depth > 100
    if x.is_a?(Array)
      x.each { |y| line(o, y, depth + 1) }
    else
      s = Files__sr.string(x)
      s.end_with?("\n") ? o.write(s) : o.write(s, "\n")
    end
  end
  def self.print_on(o, xs)
    if o.is_a?(IO)
      __sr_out_of_model("print without arguments") if xs.empty?
      xs.each { |x| o.write(x) }
      return nil
    end
    return o.print if xs.empty?
    xs.each { |x| o.print(x) }
    nil
  end
end
