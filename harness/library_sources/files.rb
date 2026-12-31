# ファイルとパイプの代わりのクラスを、spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-program-files.md）。
# ファイルの中身はプログラムの中だけに持つ。はじめからあるファイルのことは何も言わず、聞かれたら対象外で止める。1行に1つの文だけを書く。
# `__sr_meta_` の付いた名前だけの行は、権限や時刻を聞くプログラムにだけ入れる（docs/decisions/2026-12-25-file-stat.md）。
# `__sr_lazy_` の付いた名前だけの行は、`f.each_char`・`File.foreach(path)` などをブロックなしで呼ぶプログラムにだけ入れる。
# `__sr_std_` の付いた名前だけの行は、標準出力・標準エラー出力も値として使うプログラムにだけ入れる。
# `__sr_self_` の付いた名前だけの行は、自分のソースのファイル（`__FILE__`）を扱うプログラムにだけ入れる。
# `__sr_mode_` の付いた名前だけの行は、binmode?・external_encoding・set_encoding を使うプログラムにだけ入れる（docs/decisions/2026-12-29-file-streams.md）。
# `__sr_link_` の付いた名前だけの行は、シンボリックリンクを作るプログラムにだけ入れる。そのときは __sr_link_key が key になり、元の key は plain_key になる。
class FileData__sr
  def __sr_library = nil
  def initialize
    @io = StringIO.new(+"")
    @writer = nil
    @version = 0
    @null = false
    @folder = false
  end
  # 作ったときに渡した権限と、そのときの umask（はじめの値のままなら nil）
  def __sr_meta_made(perm)
    @perm = [perm, $__sr_umask]
    @times = [[nil], [nil], [nil], [nil]]
    @ino = [nil]
    @names = 1
  end
  # 名前の数（`File.link` で増える）
  def __sr_meta_named(n)
    __sr_out_of_model("the names of the program's own file") if @names.nil?
    @names += n
    __sr_meta_changed
  end
  # 書いた・権限を変えた・読んだ。時刻は、次に聞かれるまでわからない値になる
  def __sr_meta_written
    return if @null
    @times = [[nil], @times[1], [nil], @times[3]]
  end
  def __sr_meta_changed
    return if @null
    @times = [@times[0], @times[1], [nil], @times[3]]
  end
  def __sr_meta_read
    return if @null
    @times = [@times[0], [nil], @times[2], @times[3]]
  end
  def __sr_meta_perm(perm)
    @perm = [perm, 0]
    __sr_meta_changed
  end
  def __sr_meta_many? = @names.nil? ? __sr_out_of_model("the names of the program's own file") : @names > 1
  # 開けるか。権限を外したファイルも、管理者なら読み書きできる
  def __sr_meta_usable(reads, writes)
    return if @perm.nil?
    n = @perm[1].nil? ? @perm[0] : @perm[0] & ~@perm[1]
    __sr_out_of_model("opening a file without the permission") if (reads && (n & 256).zero?) || (writes && (n & 128).zero?)
  end
  def __sr_meta_set(a, m)
    @times = [m, a, [nil], @times[3]]
  end
  def __sr_stat
    __sr_std_refuse("the attributes")
    __sr_self_known
    __sr_out_of_model("the attributes of a file that has writes not yet flushed") if @writer
    __sr_out_of_model("the attributes of a device or a directory by its handle") if @null || @folder
    File__sr_Stat.new(@io.size, @perm, @times, @ino, @names)
  end
  # 書いたものを捨てる `/dev/null` か
  def null = @null
  def __sr_discard
    @null = true
  end
  # 標準出力（true）・標準エラー出力（false）。ファイルなら nil
  def __sr_std_is(out)
    @std = out
  end
  def __sr_std_out = @std
  def __sr_std_refuse(name)
    __sr_out_of_model("#{name} of the standard output") unless @std.nil?
  end
  # プログラム自身のソース。中身を読まないプログラムでは、読んだら対象外で止める
  def __sr_self_put(text)
    @io = text.nil? ? nil : StringIO.new(text)
    @times = [[nil], [nil], [nil], [nil]]
    @ino = [nil]
    @names = nil
    self
  end
  def __sr_self_known = @io.nil? ? __sr_out_of_model("the text of the program's own file") : self
  def io
    __sr_self_known
    __sr_std_refuse("the contents")
    __sr_out_of_model("reading a directory as a file in this way") if @folder
    @io
  end
  # 開いたディレクトリ
  def __sr_folder
    @folder = true
  end
  def folder = @folder
  # 長さを変える。伸びた所は 0 のバイト
  def resize(n)
    __sr_self_known
    __sr_meta_written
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
  # IO::Buffer.map のメモリから書いた
  def overwritten
    __sr_meta_written
    changed
  end
end
# シンボリックリンク。指す先は、書いたままの文字列
class LinkData__sr
  def __sr_library = nil
  def initialize(target)
    @target = "#{target}"
    @times = [[nil], [nil], [nil], [nil]]
    @ino = [nil]
  end
  def __sr_target = "#{@target}"
  def __sr_set_times(a, m)
    @times = [m, a, [nil], @times[3]]
  end
  def __sr_link_info
    File__sr_Stat.new(@target.include?("\u{F0000}") ? -1 : @target.bytesize, [511, 0], @times, @ino, 1).__sr_as_link
  end
end
class IO
  def __sr_library = nil
  include Enumerable
  def initialize(data, path, reads, writes, appends, binary, pipe)
    @data = data
    # 渡した文字列は、後で書き換わりうる
    @path = path.is_a?(String) ? "#{path}" : path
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
  # 標準出力・標準エラー出力のオブジェクト
  def self.__sr_standard(out)
    d = FileData__sr.new
    d.__sr_std_is(out)
    w = IO.new(d, nil, false, true, false, false, false)
    w.sync = true unless out
    w
  end
  def __sr_std_write(xs)
    xs.each { |x| print(x) } if @data.__sr_std_out
    xs.sum { |x| x.bytesize }
  end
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
  # 渡せるのは、開いた File・パイプ・StringIO とファイルの名前。n が nil か負なら、はじめから終わりまで写す
  def self.copy_stream(from, to, n = nil)
    __sr_out_of_model("IO.copy_stream with a length of this kind") unless n.nil? || n.is_a?(Integer)
    __sr_out_of_model("IO.copy_stream of a stream to itself") if from.equal?(to)
    a = from.is_a?(IO) || from.instance_of?(StringIO) ? from : Files__sr.open(from, "rb", nil)
    b = to.is_a?(IO) || to.instance_of?(StringIO) ? to : Files__sr.open(to, "wb", nil)
    __sr_out_of_model("IO.copy_stream of a stream that is not opened for this") if (a.is_a?(IO) && (a.closed? || !a.__sr_reads?)) || (b.is_a?(IO) && (b.closed? || !b.__sr_writes?))
    b.flush if b.is_a?(IO)
    s = n == 0 ? "" : (n.nil? || n.negative? ? a.read : a.read(n)) || ""
    b.write(s) unless s.empty?
    # ファイルからファイルへ写したものは、すぐに出る。StringIO から写したものは、書き込みと同じようにたまる
    b.flush if a.is_a?(IO) && b.is_a?(IO)
    a.close if a.is_a?(IO) && !from.is_a?(IO)
    b.close if b.is_a?(IO) && !to.is_a?(IO)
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
    @data.__sr_meta_read unless @pipe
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
    __sr_await(to, @ahead < to || @ahead == @pos)
    n = @data.io.size
    @ahead = @ahead + 8192 > n ? n : @ahead + 8192 while @ahead < to || (@ahead == @pos && @ahead < n)
  end
  # 位置 to までを、届くまで待って読む。ソケットだけが、届いているかを数える（sockets.rb）
  def __sr_await(to, more) = nil
  # 先に読んだ分が残っているか
  def __sr_buffered? = @ahead > @pos
  def __sr_as_text(s) = @binary && s ? s.b : s
  def __sr_writing
    raise(IOError, "closed stream") if @closed
    raise(IOError, "not opened for writing") unless @writes
    raise(Errno::EPIPE) if @pipe && @peer.closed?
    __sr_out_of_model("two handles that write to one file") if @data.writer && !@data.writer.equal?(self)
    @ahead = 0
  end
  def __sr_put(s)
    # 空の書き込みは、位置も中身も変えない
    return s.bytesize if @data.null || s.empty?
    @data.__sr_meta_written unless @pipe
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
    return __sr_std_write(xs) unless @data.__sr_std_out.nil?
    __sr_writing
    n = 0
    xs.each { |x| n += __sr_put(x) }
    @data.hold(self) unless @sync || @pipe
    n
  end
  def syswrite(x)
    @data.__sr_std_refuse("syswrite")
    s = Files__sr.string(x)
    __sr_writing
    __sr_out_of_model("syswrite after a write that is not yet flushed") if @data.writer
    __sr_put(s)
  end
  def write_nonblock(x)
    @data.__sr_std_refuse("write_nonblock")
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
    raise(TypeError, "no implicit conversion from nil to integer") if x.nil?
    __sr_out_of_model("putc of this value") unless x.is_a?(Integer) || x.is_a?(Float) || (x.is_a?(String) && !x.empty?)
    write(x.is_a?(String) ? x[0] : (x.to_i & 255).chr)
    x
  end
  # パイプの先読みは、位置を動かそうとしたり flush を呼んだりすると、なくなる
  def __sr_keeps
    __sr_out_of_model("moving in a pipe after a part of it was read ahead") if @pipe && @ahead > @pos
  end
  # 位置を尋ねることと flush と、書ける File の size は、先読みを捨てる（fsync は捨てない）
  def flush
    __sr_flushed
    @ahead = 0
    self
  end
  def __sr_flushed
    __sr_open
    __sr_keeps
    __sr_settle
  end
  def fsync
    @data.__sr_std_refuse("fsync")
    __sr_flushed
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
    @data.__sr_std_refuse("closing")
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
  def __sr_certain(n) = nil
  # n バイトまで読む。先読みがあれば、それだけを返す
  def __sr_part(n)
    @data.io.seek(@pos)
    n = @ahead - @pos if __sr_buffered? && n > @ahead - @pos
    __sr_certain(n)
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
    __sr_unreadable(n) if @data.folder && buf.nil?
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
    __sr_await(@pos + n, false)
    # 先読みが足りなければ、続きもまとめて先に読む
    __sr_fill(@pos + n > io.size ? io.size : @pos + n) if @ahead > @pos && @pos + n > @ahead
    s = io.read(n)
    @pos = io.pos
    __sr_give(s, buf)
  end
  # 開いたディレクトリは、読もうとしたときに例外になる
  def __sr_unreadable(n)
    __sr_open
    __sr_out_of_model("reading a directory with values of this kind") unless n.nil? || (n.is_a?(Integer) && n.positive?)
    raise(Errno::EISDIR, "#{Files__sr.__sr_failed("Is a directory", "io_fread", @path)}")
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
    raise(IOError, "sysread for buffered IO") if __sr_buffered?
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
  # ASCII でない区切りは、開いたものと同じエンコーディングでなければならない
  def __sr_separated(sep)
    return if !sep.is_a?(String) || sep.ascii_only?
    __sr_open
    bytes = sep.encoding == Encoding::BINARY
    raise(ArgumentError, "encoding mismatch: #{@binary ? "ASCII-8BIT" : "UTF-8"} IO with #{bytes ? "ASCII-8BIT" : "UTF-8"} RS") if (@binary ? true : false) != bytes
  end
  def __sr_line(sep, limit)
    Files__sr.separator(sep, limit)
    __sr_separated(sep)
    io = __sr_reading
    return __sr_as_text(+"") if sep == 0 || limit == 0
    s = sep == "" ? __sr_paragraph(io, limit) : @binary ? __sr_bytes_line(io, sep, limit) : sep == :__sr_unset ? io.gets : limit == :__sr_unset ? io.gets(sep) : io.gets(sep, limit)
    to = io.pos
    __sr_out_of_model("reading a line that a pipe has not finished") if @pipe && !@peer.closed? && to == io.size && (s.nil? || !(sep == :__sr_unset && s.end_with?("\n")))
    if s
      __sr_fill(to)
      @lineno += 1 if __sr_whole_line?(s, sep, limit)
    end
    @pos = to
    __sr_as_text(s)
  end
  # 段落。前の空行を飛ばし、後ろに続く空行も読んでおく
  def __sr_paragraph(io, limit)
    s = nil
    while (x = io.gets)
      s = s.nil? ? x : "#{s}#{x}" unless s.nil? && x == "\n"
      break if !s.nil? && s.end_with?("\n\n")
    end
    __sr_out_of_model("a limit of a paragraph") if limit.is_a?(Integer) && !limit.negative? && !s.nil? && s.bytesize >= limit
    at = io.pos
    at = io.pos while io.getbyte == 10
    io.seek(at)
    s
  end
  # バイト列として読むときの上限は、文字の途中でも切る
  def __sr_bytes_line(io, sep, limit)
    n = sep.is_a?(Integer) ? sep : limit
    s = sep == :__sr_unset || sep.is_a?(Integer) ? io.gets : io.gets(sep)
    return s if s.nil? || !n.is_a?(Integer) || n.negative? || s.bytesize <= n
    io.seek(@pos)
    io.read(n)
  end
  # 上限で行の途中までしか読まなかったときは、行番号が進まない（CRuby 4.0.4 で確かめた）。
  def __sr_whole_line?(s, sep, limit)
    n = sep.is_a?(Integer) ? sep : limit
    return true if n == :__sr_unset || n.nil? || n < 0 || s.bytesize < n
    return false if sep.nil?
    s.end_with?(sep.is_a?(Integer) || sep == :__sr_unset ? "\n" : sep == "" ? "\n\n" : sep)
  end
  def __sr_chomp(s, sep)
    return s if s.nil? || sep.nil?
    return s.chomp if sep == :__sr_unset || sep.is_a?(Integer)
    return s.chomp(sep) unless sep == ""
    # 段落は、空行まで読んだときだけ、終わりの改行を全部取る
    return s unless s.end_with?("\n\n")
    s = s[0, s.size - 1] while s.end_with?("\n")
    s
  end
  def gets(sep = :__sr_unset, limit = :__sr_unset) = __sr_line(sep, limit)
  def __sr_gets(sep, limit) = __sr_chomp(__sr_line(sep, limit), sep)
  def readline(sep = :__sr_unset, limit = :__sr_unset)
    s = __sr_line(sep, limit)
    raise(EOFError, "end of file reached") if s.nil?
    s
  end
  def __sr_readline(sep, limit) = __sr_chomp(readline(sep, limit), sep)
  # 区切りが nil でなければ、閉じているかを先に見る
  def __sr_limit(sep, limit, name)
    __sr_open unless sep.nil?
    raise(ArgumentError, "invalid limit: 0 for #{name}") if sep == 0 || limit == 0
  end
  def readlines(sep = :__sr_unset, limit = :__sr_unset) = __sr_readlines(sep, limit, false)
  def __sr_readlines(sep, limit, chomp)
    Files__sr.separator(sep, limit)
    __sr_separated(sep)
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
    return Files__sr.__sr_lazy_lines(self, sep, limit) unless block_given?
    __sr_out_of_model("IO#each_line without a block") unless block_given?
    Files__sr.separator(sep, limit)
    __sr_separated(sep)
    __sr_limit(sep, limit, "each_line")
    __sr_reading
    while (s = __sr_line(sep, limit))
      yield s
    end
    self
  end
  def __sr_each_line(sep, limit)
    Files__sr.separator(sep, limit)
    __sr_separated(sep)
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
    return Files__sr.__sr_lazy_chars(self) unless block_given?
    __sr_out_of_model("IO#each_char without a block") unless block_given?
    while (s = getc)
      yield s
    end
    self
  end
  def each_codepoint
    return Files__sr.__sr_lazy_codepoints(self) unless block_given?
    __sr_out_of_model("IO#each_codepoint without a block") unless block_given?
    while (s = getc)
      yield s.ord
    end
    self
  end
  def each_byte
    return Files__sr.__sr_lazy_bytes(self) unless block_given?
    __sr_out_of_model("IO#each_byte without a block") unless block_given?
    # CRuby は Errno::EBADF にし、文に番号が入る
    __sr_out_of_model("IO#each_byte of a stream not opened for reading") unless @closed || @reads
    # CRuby は、書き込みを流す前の場所から読む
    __sr_out_of_model("IO#each_byte after a write that is not yet flushed") if !@closed && @data.writer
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
    @data.__sr_std_refuse("the position")
    __sr_open
    __sr_keeps
    raise(Errno::ESPIPE) if @pipe
    __sr_out_of_model("the position in a directory") if @data.folder
    __sr_settle
  end
  def pos
    __sr_seekable
    @ahead = 0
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
  def seek(n, whence = 0) = __sr_seek(n, whence, "rb_io_seek")
  def __sr_seek(n, whence, at)
    raise(TypeError, "no implicit conversion from nil to integer") if n.nil?
    __sr_out_of_model("IO#seek with values of this kind") unless n.is_a?(Integer) && n.abs < 4611686018427387904 && [0, 1, 2, :SET, :CUR, :END].include?(whence)
    __sr_seekable
    m = [0, :SET].include?(whence) ? n : [1, :CUR].include?(whence) ? @pos + n : @data.io.size + n
    raise(Errno::EINVAL, "#{Files__sr.__sr_failed("Invalid argument", at, @path)}") if m.negative?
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
  def __sr_offset(n, words)
    raise(TypeError, "#{words}") if n.nil?
    raise(TypeError, "no implicit conversion of String into Integer") if n.is_a?(String)
    __sr_out_of_model("a place or a length of this kind") unless n.is_a?(Integer) && n.abs < 4611686018427387904
  end
  def pread(n, at, buf = nil)
    __sr_offset(n, "no implicit conversion of nil into Integer")
    __sr_offset(at, "no implicit conversion from nil to integer")
    raise(ArgumentError, "negative string size (or size too big)") if n.negative?
    __sr_buffer(buf)
    __sr_out_of_model("IO#pread of 0 bytes with values of this kind") if n.zero? && (at.negative? || !buf.nil?)
    return "".b if n.zero?
    __sr_open
    raise(IOError, "not opened for reading") unless @reads
    raise(Errno::ESPIPE) if @pipe
    raise(Errno::EINVAL, "#{Files__sr.__sr_failed("Invalid argument", "rb_io_pread", @path)}") if at.negative?
    __sr_out_of_model("reading a file that has writes not yet flushed") if @data.writer
    @data.io.seek(at)
    @data.__sr_meta_read
    s = @data.io.read(n)
    __sr_into(buf, s) if buf
    raise(EOFError, "end of file reached") if s.nil?
    buf || s
  end
  # 位置を動かさずに書く
  def pwrite(x, at)
    @data.__sr_std_refuse("pwrite")
    s = Files__sr.string(x)
    __sr_offset(at, "no implicit conversion from nil to integer")
    __sr_open
    raise(IOError, "not opened for writing") unless @writes
    raise(Errno::ESPIPE) if @pipe
    raise(Errno::EINVAL, "#{Files__sr.__sr_failed("Invalid argument", "rb_io_pwrite", @path)}") if at.negative?
    __sr_out_of_model("IO#pwrite to a file that was opened to append or has writes not yet flushed") if @appends || @data.writer || @data.null
    __sr_out_of_model("IO#pwrite to a place this far") if at > 1000000
    return 0 if s.empty?
    @data.__sr_meta_written
    @data.changed
    @data.resize(at) if at > @data.io.size
    @data.io.seek(at)
    @data.io.write(s)
  end
  def sysseek(n, whence = 0)
    __sr_offset(n, "no implicit conversion from nil to integer")
    __sr_open
    raise(IOError, "sysseek for buffered IO") if @reads && @ahead > @pos
    __sr_out_of_model("sysseek after a write that is not yet flushed") if @data.writer
    __sr_seek(n, whence, "rb_io_sysseek")
    @pos
  end
  # 番号は、外から渡す列から読む
  def fileno
    __sr_open
    return @data.__sr_std_out ? 1 : 2 unless @data.__sr_std_out.nil?
    @number = [nil] if @number.nil?
    Files__sr.draw(@number)
  end
  def to_i = fileno
  def tty?
    @data.__sr_std_refuse("tty?")
    __sr_open
    false
  end
  def isatty = tty?
  def pid
    __sr_open
    nil
  end
  def close_on_exec?
    @data.__sr_std_refuse("close_on_exec?")
    __sr_open
    @exec.nil? || @exec
  end
  def close_on_exec=(x)
    __sr_open
    @exec = x ? true : false
    x
  end
  def __sr_timeout(t)
    __sr_out_of_model("a timeout of this kind") unless t.nil? || ((t.is_a?(Integer) || t.is_a?(Float)) && t >= 0)
  end
  def wait_readable(t = nil)
    __sr_timeout(t)
    __sr_open
    raise(IOError, "not opened for reading") unless @reads
    return self unless __sr_nothing?
    __sr_out_of_model("waiting for a pipe that nobody writes") if t.nil?
    nil
  end
  def wait_writable(t = nil)
    __sr_open
    raise(IOError, "not opened for writing") unless @writes
    __sr_timeout(t)
    self
  end
  # Enumerable を include したクラスを継承したクラスには size を足せないので、File ではなくここに書く
  def size
    raise(NoMethodError, "undefined method 'size' for an instance of IO") unless @data.__sr_std_out.nil?
    raise(NoMethodError, "undefined method 'size' for an instance of IO") if @pipe
    __sr_open
    __sr_settle
    __sr_out_of_model("the size of a file that has writes not yet flushed by another handle") if @data.writer
    @ahead = 0 if @writes
    @data.io.size
  end
  # 開いているファイルそのもの。後で名前が変わっていてもよい
  def stat = __sr_now
  def __sr_now
    __sr_open
    __sr_out_of_model("the attributes of a pipe") if @pipe
    @data.__sr_stat
  end
  def __sr_chmod(perm)
    __sr_open
    __sr_out_of_model("changing the attributes of a file that has writes not yet flushed") if @data.writer
    @data.__sr_meta_perm(Files__sr.perm(perm))
    0
  end
  def binmode
    __sr_open
    @binary = true
    __sr_mode_opened(true, "BINARY")
    self
  end
  def binmode?
    __sr_open
    __sr_mode_bytes ? true : false
  end
  # `"rb"` で開いたか binmode を呼んだかと、書いてあるエンコーディング
  def __sr_mode_opened(bytes, enc)
    @bytes = bytes
    @named = enc.nil? ? nil : Files__sr.binary?(enc) ? Encoding::BINARY : Encoding::UTF_8
  end
  def __sr_mode_bytes = @bytes
  # 閉じた後は、書くために開いたものでも既定のものを答える
  def external_encoding
    return @named unless @named.nil?
    return Encoding::BINARY if @binary
    @writes && !@closed ? nil : Encoding::UTF_8
  end
  def internal_encoding = nil
  def set_encoding(enc, inner = nil)
    __sr_out_of_model("IO#set_encoding with an internal encoding") unless inner.nil? || (!enc.nil? && Files__sr.binary?(enc) == Files__sr.binary?(inner))
    b = Files__sr.binary?(enc)
    __sr_open
    @binary = b
    __sr_mode_opened(@bytes, enc)
    self
  end
  def inspect
    return @data.__sr_std_out ? "#<IO:<STDOUT>>" : "#<IO:<STDERR>>" unless @data.__sr_std_out.nil?
    return @closed ? "#<File:#{Files__sr.shown(@path)} (closed)>" : "#<File:#{Files__sr.shown(@path)}>" unless @pipe
    __sr_out_of_model("the file descriptor of a pipe") unless @closed
    "#<IO:(closed)>"
  end
end
class File < IO
  def __sr_library = nil
  def path = Files__sr.shown(@path)
  def lstat
    __sr_open
    File.lstat(@path)
  end
  def mtime = __sr_now.mtime
  def atime = __sr_now.atime
  def ctime = __sr_now.ctime
  def birthtime = __sr_now.birthtime
  def chmod(perm) = __sr_chmod(perm)
  # 持ち主を変えない形だけ
  def chown(user, group)
    __sr_out_of_model("changing the owner of a file") unless user.nil? && group.nil?
    __sr_open
    @data.__sr_meta_changed
    0
  end
  def truncate(n)
    __sr_open
    raise(IOError, "not opened for writing") unless @writes
    raise(TypeError, "no implicit conversion from nil to integer") if n.nil?
    __sr_out_of_model("truncating a file to this length") unless n.is_a?(Integer) && n.abs < 1000000
    raise(Errno::EINVAL, "#{Files__sr.__sr_failed("Invalid argument", "rb_file_truncate", @path)}") if n.negative?
    __sr_out_of_model("truncating a file that has writes not yet flushed by another handle") if @data.writer && !@data.writer.equal?(self)
    flush
    @data.resize(n)
    0
  end
  # `__sr_` の付いた名前は、キーワード引数を位置で受け取る形。付かないものは、渡せる引数の数を CRuby に合わせる
  def self.open(path, mode = "r", perm = nil)
    f = Files__sr.open(path, mode, nil, perm)
    return f unless block_given?
    begin
      yield f
    ensure
      f.close
    end
  end
  def self.__sr_open(path, mode, perm, encoding)
    f = Files__sr.open(path, mode, encoding, perm)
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
  def self.__sr_write(path, x, at, encoding, mode, perm = nil)
    __sr_out_of_model("writing to a place of this kind") unless at.nil? || (at.is_a?(Integer) && !at.negative? && mode == "w")
    f = Files__sr.open(path, at.nil? ? mode : 65, encoding, perm)
    f.__sr_pos(at) if at
    n = f.write(x)
    f.close
    n
  end
  def self.binwrite(path, x, at = nil)
    __sr_out_of_model("File.binwrite with a place") unless at.nil?
    File.__sr_write(path, x, nil, nil, "wb")
  end
  def self.__sr_binwrite(path, x, at, encoding, mode, perm = nil) = File.__sr_write(path, x, at, encoding, mode, perm)
  def self.readlines(path, sep = :__sr_unset, limit = :__sr_unset) = File.__sr_readlines(path, sep, limit, false, nil)
  def self.__sr_readlines(path, sep, limit, chomp, encoding)
    Files__sr.separator(sep, limit)
    f = Files__sr.open(path, "r", encoding)
    xs = f.__sr_readlines(sep, limit, chomp)
    f.close
    xs
  end
  def self.foreach(path, sep = :__sr_unset, limit = :__sr_unset)
    return Files__sr.__sr_lazy_file(path, sep, limit, false, nil) unless block_given?
    __sr_out_of_model("File.foreach without a block") unless block_given?
    File.__sr_foreach(path, sep, limit, false, nil) { |x| yield x }
  end
  def self.__sr_foreach(path, sep, limit, chomp, encoding)
    return Files__sr.__sr_lazy_file(path, sep, limit, chomp, encoding) unless block_given?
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
  # stat・lstat・ftype は、開いている File を渡しても、名前で調べる
  def self.stat(path) = Files__sr.stat(Files__sr.text(path), "rb_file_s_stat")
  def self.lstat(path)
    path = Files__sr.text(path)
    return Files__sr.__sr_link_at(path).__sr_link_info if Files__sr.__sr_link_there?(path)
    Files__sr.stat(path, "rb_file_s_lstat")
  end
  def self.mtime(path) = Files__sr.stat(path, "rb_file_s_mtime").mtime
  def self.atime(path) = Files__sr.stat(path, "rb_file_s_atime").atime
  def self.ctime(path) = Files__sr.stat(path, "rb_file_s_ctime").ctime
  def self.birthtime(path) = Files__sr.stat(path, "rb_file_s_birthtime").birthtime
  def self.ftype(path)
    path = Files__sr.text(path)
    return "link" if Files__sr.__sr_link_there?(path)
    Files__sr.stat(path, "rb_file_s_ftype").ftype
  end
  def self.world_readable?(path) = Files__sr.asked(path)&.world_readable?
  def self.world_writable?(path) = Files__sr.asked(path)&.world_writable?
  def self.readable?(path) = Files__sr.yes(Files__sr.asked(path)&.readable?)
  def self.writable?(path) = Files__sr.yes(Files__sr.asked(path)&.writable?)
  def self.executable?(path) = Files__sr.yes(Files__sr.asked(path)&.executable?)
  def self.readable_real?(path) = File.readable?(path)
  def self.writable_real?(path) = File.writable?(path)
  def self.executable_real?(path) = File.executable?(path)
  def self.owned?(path) = Files__sr.yes(Files__sr.asked(path)&.owned?)
  def self.grpowned?(path) = Files__sr.yes(Files__sr.asked(path)&.grpowned?)
  def self.setuid?(path) = Files__sr.yes(Files__sr.asked(path)&.setuid?)
  def self.setgid?(path) = Files__sr.yes(Files__sr.asked(path)&.setgid?)
  def self.sticky?(path) = Files__sr.yes(Files__sr.asked(path)&.sticky?)
  def self.symlink?(path)
    return true if Files__sr.__sr_link_there?(path)
    Files__sr.yes(Files__sr.asked(path)&.symlink?)
  end
  def self.symlink(target, path) = Files__sr.symlink(target, path)
  def self.readlink(path)
    return Files__sr.__sr_link_at(path).__sr_target if Files__sr.__sr_link_there?(path)
    Files__sr.not_link(path)
  end
  def self.lutime(a, m, *paths) = Files__sr.lutime(a, m, paths)
  def self.pipe?(path) = Files__sr.yes(Files__sr.asked(path)&.pipe?)
  def self.socket?(path) = Files__sr.yes(Files__sr.asked(path)&.socket?)
  def self.blockdev?(path) = Files__sr.yes(Files__sr.asked(path)&.blockdev?)
  def self.chardev?(path) = Files__sr.yes(Files__sr.asked(path)&.chardev?)
  def self.identical?(a, b) = Files__sr.identical?(a, b)
  def self.umask(perm = :__sr_unset) = Files__sr.umask(perm)
  def self.link(from, to) = Files__sr.link(from, to)
  def self.chmod(perm, *paths) = Files__sr.chmod(perm, paths)
  def self.utime(a, m, *paths) = Files__sr.utime(a, m, paths)
  def self.delete(*paths)
    paths.each { |x| Files__sr.remove(x) }
    paths.size
  end
  def self.unlink(*paths) = Files__sr.remove_all(paths)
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
  def self.path(path) = +Files__sr.text(path)
  def self.absolute_path?(path) = Files__sr.text(path).start_with?("/")
  def self.split(path) = [File.dirname(path), File.basename(path)]
end
class Dir
  def __sr_library = nil
  def self.exist?(path) = Files__sr.at(path) == :dir
  def self.mkdir(path, perm = nil)
    Files__sr.perm(perm) unless perm.nil?
    Files__sr.make_dir(path)
    $__sr_dir_meta[Files__sr.key(path)] = Files__sr.__sr_meta_dir(perm)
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
    return Files__sr.__sr_lazy_children(path, enc) unless block_given?
    __sr_out_of_model("Dir.each_child without a block") unless block_given?
    Files__sr.children(path, enc, false).each { |x| yield x }
    nil
  end
  def self.empty?(path) = !Files__sr.at(path).is_a?(FileData__sr) && Files__sr.names(Files__sr.dir_key(path, "rb_dir_s_empty_p")).empty?
  def self.mktmpdir(prefix = nil, parent = nil)
    __sr_out_of_model("Dir.mktmpdir in a given directory") unless parent.nil?
    __sr_out_of_model("Dir.mktmpdir with a prefix of this kind") unless prefix.nil? || prefix.is_a?(String)
    $__sr_dirs += 1
    path = "/\u{F0000}tmp/\u{F0000}d#{$__sr_dirs.to_s.rjust(6, "0")}"
    $__sr_files[path] = :dir
    $__sr_new_dirs[path] = 1
    $__sr_dir_meta[path] = Files__sr.__sr_meta_temp
    return path unless block_given?
    begin
      yield path
    ensure
      Files__sr.remove_tree(path)
    end
  end
end
# ファイルやディレクトリの、聞いたときの様子。size が nil ならディレクトリ、perm が nil なら、はじめからあったディレクトリ。
# 時刻・番号・持ち主は、外から渡す列（時計の列と同じもの）から読む。1つの値を2度読んでも、列は毎回1つ進める（harness/random_record.rb と同じ）
class File__sr_Stat
  def __sr_library = nil
  include Comparable
  def initialize(size, perm, times, ino, names)
    @size = size
    @perm = perm
    @times = times
    @ino = ino
    @dev = [nil]
    @uid = [nil]
    @gid = [nil]
    @blksize = [nil]
    @blocks = [nil]
    @nlink = [names]
    @link = false
  end
  def __sr_as_link
    @link = true
    self
  end
  def __sr_time(i)
    n = Files__sr.draw(@times[i])
    Time.at(n.div(1000000000), n % 1000000000, :nsec)
  end
  def mtime = __sr_time(0)
  def atime = __sr_time(1)
  def ctime = __sr_time(2)
  def birthtime = __sr_time(3)
  def ino = Files__sr.draw(@ino)
  def dev = Files__sr.draw(@dev)
  def uid = Files__sr.draw(@uid)
  def gid = Files__sr.draw(@gid)
  def blksize = Files__sr.draw(@blksize)
  def blocks = Files__sr.draw(@blocks)
  def nlink = Files__sr.draw(@nlink)
  # umask を引いた後の権限
  def __sr_bits
    first = Files__sr.first_umask
    __sr_out_of_model("the mode of a directory that the program did not make") if @perm.nil?
    mask = @perm[1]
    if mask.nil?
      __sr_out_of_model("more readings of the clock than the input has") if first.nil?
      mask = first
    end
    @perm[0] & ~mask
  end
  def mode = __sr_bits + (@size.nil? ? 16384 : @link ? 40960 : 32768)
  def world_readable?
    b = __sr_bits
    (b & 4).zero? ? nil : b
  end
  def world_writable?
    b = __sr_bits
    (b & 2).zero? ? nil : b
  end
  # 持ち主として読めるか。はじめの umask は、持ち主の権限を減らさないと考える
  def __sr_allows(bit)
    __sr_out_of_model("the permissions of a directory that the program did not make") if @perm.nil?
    n = @perm[1].nil? ? @perm[0] : @perm[0] & ~@perm[1]
    return true if (n & bit) != 0
    # 管理者は、権限がなくても読み書きできる
    __sr_out_of_model("whether a file without this permission can be used")
  end
  # 権限のわからないファイルは、起動した自分のソースだけ。読めたから動いている
  def readable? = !@size.nil? && @perm.nil? ? true : __sr_allows(256)
  def writable? = __sr_allows(128)
  def executable?
    return __sr_allows(64) if @size.nil?
    __sr_out_of_model("the permissions of the program's own file") if @perm.nil?
    return false if (@perm[0] & 73).zero?
    __sr_out_of_model("whether a file with this permission can be run")
  end
  def readable_real? = readable?
  def writable_real? = writable?
  def executable_real? = executable?
  def __sr_special(bit)
    __sr_out_of_model("the mode of a directory that the program did not make") if @perm.nil?
    (@perm[0] & bit) != 0
  end
  def setuid? = __sr_special(2048)
  def setgid? = __sr_special(1024)
  def sticky? = __sr_special(512)
  def owned?
    __sr_out_of_model("the owner of a directory that the program did not make") if @perm.nil?
    true
  end
  # 親のディレクトリに setgid が付いていなければ、作ったファイルのグループは自分のもの
  def grpowned? = owned?
  def size
    __sr_out_of_model("the size of a directory") if @size.nil?
    __sr_out_of_model("the size of a link to a path that contains a process number or the name of a temporary directory") if @size.negative?
    @size
  end
  def size?
    n = size
    n.zero? ? nil : n
  end
  def zero? = @size.nil? ? false : @size.zero?
  def file? = !@size.nil? && !@link
  def directory? = @size.nil?
  def ftype = @size.nil? ? "directory" : @link ? "link" : "file"
  def symlink? = @link
  def pipe? = false
  def socket? = false
  def blockdev? = false
  def chardev? = false
  def __sr_mtime = Files__sr.draw(@times[0])
  def <=>(o)
    return nil unless o.is_a?(File__sr_Stat)
    a = __sr_mtime
    b = o.__sr_mtime
    a <=> b
  end
  def inspect = __sr_out_of_model("File::Stat#inspect")
end
module Files__sr
  # 外から渡す列の先頭を取り出す。もう知っている値なら、取り出したものは使わない
  def self.draw(cell)
    n = __sr_clock.shift
    cell[0] = n if cell[0].nil?
    __sr_out_of_model("more readings of the clock than the input has") if cell[0].nil?
    cell[0]
  end
  # 起動したときの umask。持ち主の権限は減らさないと考える
  def self.first_umask
    n = __sr_clock.shift
    $__sr_first_umask = n & 63 if $__sr_first_umask.nil? && !n.nil?
    $__sr_first_umask
  end
  def self.umask(perm)
    was = first_umask
    was = $__sr_umask unless $__sr_umask.nil?
    __sr_out_of_model("more readings of the clock than the input has") if was.nil?
    $__sr_umask = perm(perm) & 511 unless perm == :__sr_unset
    was
  end
  # 前の値を使わない `File.umask(0o22)`
  def self.set_umask(perm)
    first_umask
    $__sr_umask = perm(perm) & 511
    nil
  end
  def self.perm(x)
    raise(TypeError, "no implicit conversion from nil to integer") if x.nil?
    raise(TypeError, "no implicit conversion of String into Integer") if x.is_a?(String)
    __sr_out_of_model("permissions of this kind") unless x.is_a?(Integer) && x >= 0 && x < 1024
    x
  end
  def self.__sr_meta_dir(perm) = [[perm.nil? ? 511 : perm(perm), $__sr_umask], [nil]]
  def self.__sr_meta_temp = [[448, 0], [nil]]
  def self.stat(x, at)
    return x.__sr_now if x.is_a?(IO)
    raise(Errno::ENOTDIR, "#{__sr_failed("Not a directory", at, x)}") if key(x) != "/" && key(x) != "." && state_of(parent(key(x))).is_a?(FileData__sr)
    d = at(x)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", at, x)}") if d.nil?
    stat_of(d, x)
  end
  def self.stat_of(d, x)
    return d.__sr_stat if d.is_a?(FileData__sr)
    __sr_out_of_model("the attributes of a device") unless d == :dir
    k = key(x)
    $__sr_dir_meta[k] = [nil, [nil]] unless $__sr_dir_meta.key?(k)
    perm, ino = $__sr_dir_meta[k]
    File__sr_Stat.new(nil, perm, [[nil], [nil], [nil], [nil]], ino, nil)
  end
  # 何もなければ nil になる問い合わせ
  def self.asked(x)
    return x.__sr_now if x.is_a?(IO)
    d = at(x)
    d.nil? ? nil : stat_of(d, x)
  end
  def self.yes(x) = x ? true : false
  def self.identical?(a, b)
    c = at(a)
    d = at(b)
    return false if c.nil? || d.nil?
    return c.equal?(d) if c.is_a?(FileData__sr) || d.is_a?(FileData__sr)
    return true if key(a) == key(b)
    __sr_out_of_model("whether two directories are the same")
  end
  def self.attributes(x)
    d = at(x)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "apply2files", x)}") if d.nil?
    if d == :dir
      __sr_out_of_model("changing the attributes of a directory that the program did not make") unless $__sr_new_dirs.key?(key(x))
      return nil
    end
    __sr_out_of_model("the attributes of a device") unless d.is_a?(FileData__sr)
    __sr_out_of_model("changing the attributes of a file that has writes not yet flushed") if d.writer
    d
  end
  def self.link(from, to)
    __sr_out_of_model("a second name of a link") if __sr_link_there?(from) || __sr_link_there?(to)
    __sr_out_of_model("a second name with a slash after it") if slashed?(to)
    d = at(from)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_file_s_link", "(#{text(from)}, #{text(to)})")}") if d.nil? || state_of(parent(key(to))).nil?
    __sr_out_of_model("a second name of something that is not a file") unless d.is_a?(FileData__sr)
    raise(Errno::EEXIST, "#{__sr_failed("File exists", "rb_file_s_link", "(#{text(from)}, #{text(to)})")}") unless [nil, :unknown].include?(state_of(key(to)))
    $__sr_files[key(to)] = d
    d.__sr_meta_named(1)
    0
  end
  def self.chmod(perm, xs)
    n = perm(perm)
    xs.each { |x| chmod_one(n, x) }
    xs.size
  end
  def self.chmod_one(n, x)
    d = attributes(x)
    if d.nil?
      $__sr_dir_meta[key(x)] = [[n, 0], $__sr_dir_meta[key(x)][1]]
    else
      d.__sr_meta_perm(n)
    end
  end
  def self.utime(a, m, xs)
    b = nanos(a)
    c = nanos(m)
    __sr_out_of_model("setting only one of the times to now") if a.nil? != m.nil?
    xs.each { |x| (attributes(x) || __sr_out_of_model("changing the times of a directory")).__sr_meta_set(b, c) }
    xs.size
  end
  def self.nanos(t)
    return [nil] if t.nil?
    return [t * 1000000000] if t.is_a?(Integer)
    __sr_out_of_model("a time of this kind") unless t.is_a?(Time)
    [t.to_i * 1000000000 + t.nsec]
  end
  # 名前のわからない部分（プロセス番号・一時ディレクトリ）を含む文字列は、結果に出せない
  def self.shown(s)
    __sr_out_of_model("a path that contains a process number or the name of a temporary directory") if s.include?("\u{F0000}")
    s
  end
  # `x.freeze` の x。File・IO・Dir なら止める
  def self.__sr_freezable(x)
    __sr_out_of_model("freeze of an IO or a Dir") if IO === x || Dir === x
    x
  end
  # `p path`・`p Dir.glob(x)`
  def self.__sr_displayed(x)
    if x.is_a?(String)
      Files__sr.shown(x)
    elsif x.is_a?(Symbol)
      Files__sr.shown(x.to_s)
    elsif x.is_a?(Array)
      x.each { |y| Files__sr.__sr_displayed(y) }
    elsif !(x.nil? || true == x || false == x || x.is_a?(Integer) || x.is_a?(Float))
      __sr_out_of_model("a value that may contain the name of a temporary directory")
    end
    x
  end
  # `path.end_with?("/q")`。わからない部分より後ろだけで決まるとき
  def self.__sr_ends?(s, x)
    return s.end_with?(x) unless s.is_a?(String) && s.include?("\u{F0000}")
    tail = s.split("\u{F0000}", -1).last[3..]
    __sr_out_of_model("the end of a path that contains a process number or the name of a temporary directory") if x.size > tail.size && x.end_with?(tail)
    tail.end_with?(x)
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
  # リンクをたどった名前
  def self.__sr_link_key(x) = __sr_link_follow(plain_key(x), 0)
  def self.__sr_link_follow(k, depth)
    __sr_meta_closed(k)
    __sr_out_of_model("a loop of links") if depth > 20
    i = 1
    while (j = k.index("/", i))
      return __sr_link_jump(k, j, depth) if $__sr_files[k[0, j]].is_a?(LinkData__sr)
      i = j + 1
    end
    $__sr_files[k].is_a?(LinkData__sr) ? __sr_link_jump(k, k.size, depth) : k
  end
  # 名前 k のはじめの j 文字がリンクのとき、その先に置き換えて、続きをたどる
  def self.__sr_link_jump(k, j, depth)
    t = $__sr_files[k[0, j]].__sr_target
    t = "#{t}#{k[j, k.size]}"
    __sr_link_follow(t.start_with?("/") ? plain_key(t) : __sr_link_join(parent(k[0, j]), t), depth + 1)
  end
  # そろえた名前 k のディレクトリから見た名前 t
  def self.__sr_link_join(k, t)
    top = k == "/" ? "" : k
    parts = t.split("/").reject { |y| y.empty? || y == "." }
    return up(top, parts) if parts.include?("..")
    parts.empty? ? k : "#{top}/#{parts.join("/")}"
  end
  # 最後の名前はたどらない
  def self.__sr_link_place(x)
    k = plain_key(x)
    return k if k == "/" || k == "."
    p = __sr_link_follow(parent(k), 0)
    "#{p == "/" ? "" : p}/#{k[k.rindex("/") + 1, k.size]}"
  end
  def self.__sr_link_refuse(k)
    __sr_out_of_model("a link in this use") if $__sr_files[k].is_a?(LinkData__sr)
  end
  def self.__sr_link_at(x) = $__sr_files[__sr_link_place(x)]
  def self.__sr_link_there?(x)
    return false if x.is_a?(IO) || !__sr_link_at(x).is_a?(LinkData__sr)
    __sr_out_of_model("a link with a slash after its name") if slashed?(x)
    true
  end
  def self.symlink(target, x)
    t = text(target)
    k = __sr_link_place(x)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_file_s_symlink", "(#{t}, #{text(x)})")}") if state_of(parent(k)).nil?
    raise(Errno::EEXIST, "#{__sr_failed("File exists", "rb_file_s_symlink", "(#{t}, #{text(x)})")}") if $__sr_files[k].is_a?(LinkData__sr) || ![nil, :unknown].include?(state_of(k))
    __sr_out_of_model("a link to a name of this form") if t.empty? || slashed?(x)
    $__sr_files[k] = LinkData__sr.new(t)
    0
  end
  def self.not_link(x)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_readlink", x)}") if at(x).nil?
    raise(Errno::EINVAL, "#{__sr_failed("Invalid argument", "rb_readlink", x)}")
  end
  def self.lutime(a, m, xs)
    __sr_out_of_model("setting only one of the times to now") if a.nil? != m.nil?
    xs.each { |x| lutime_one(a, m, x) }
    xs.size
  end
  def self.lutime_one(a, m, x)
    return __sr_link_at(x).__sr_set_times(nanos(a), nanos(m)) if __sr_link_there?(x)
    utime(a, m, [x])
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
  # `File.delete(x) if File.exist?(x)` の問い合わせ。はじめにあったかがわからない x は、ここで消して、なかったことにする
  # （あれば、消せるファイルだったと考える）
  def self.__sr_cleared?(x)
    k = key(x)
    if state_of(k) == :unknown
      unslashed(x)
      $__sr_files[k] = nil
    end
    d = at(x)
    __sr_out_of_model("deleting a directory as a file") if d == :dir
    !d.nil?
  end
  # `Dir.mkdir(x) unless Dir.exist?(x)` の問い合わせ。はじめにあったかがわからない x は、中身のわからないディレクトリにする
  def self.__sr_made?(x)
    k = key(x)
    $__sr_files[k] = :dir if state_of(k) == :unknown
    d = at(x)
    __sr_out_of_model("a directory of a name that is not a directory") unless d.nil? || d == :dir
    d == :dir
  end
  # ディレクトリでないものを指す名前の終わりに `/` か `/.` が付いた形。例外の種類が、することごとに違う
  def self.unslashed(x)
    __sr_out_of_model("a name that ends with a slash but is not a directory") if slashed?(x)
  end
  def self.slashed?(x) = text(x).end_with?("/") || text(x).end_with?("/.")
  # 持ち主の権限を外したディレクトリがある間は、そのディレクトリ自身のことしか答えない（中の名前には、管理者でなければ届かないことがある）
  def self.__sr_meta_closed(k)
    $__sr_dir_meta.each { |d, m| __sr_out_of_model("a name beside a directory without the permission") if d != k && m[0] && $__sr_files[d] == :dir && (m[0][0] & ~(m[0][1].nil? ? 0 : m[0][1]) & 448) != 448 }
  end
  def self.state_of(k)
    __sr_meta_closed(k)
    __sr_link_refuse(k)
    return $__sr_files[k] if $__sr_files.key?(k)
    return :dir if k == "/" || k == "." || k == "/\u{F0000}tmp"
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
  # はじめからある、起動したファイル。権限は、読み書きできることのほかは何も言わない
  def self.__sr_self_file(path, text)
    $__sr_files[key(path)] = FileData__sr.new.__sr_self_put(text)
    nil
  end
  def self.mode(m)
    return flags(m) if m.is_a?(Integer)
    raise(TypeError, "no implicit conversion of #{m.class} into String") unless m.is_a?(String)
    name, enc = m.split(":", 2)
    name = "" if name.nil?
    b = name[0, 1]
    rest = name[1, name.size] || ""
    raise(ArgumentError, "invalid access mode #{m}") unless ["r", "w", "a"].include?(b) && rest.delete("+btx").empty?
    __sr_out_of_model("File.open with this mode") unless ["", "+", "b", "t", "+b", "b+", "+t", "t+"].include?(rest)
    both = rest.include?("+")
    [b == "r" || both, b != "r" || both, b == "w", b == "a", b != "r", rest.include?("b"), enc]
  end
  def self.flags(m)
    __sr_out_of_model("File.open with these flags") unless (m & ~(3 | 64 | 512 | 1024)).zero? && (m & 3) < 3
    [(m & 3) != 1, (m & 3) != 0, (m & 512) != 0, (m & 1024) != 0, (m & 64) != 0, false, nil]
  end
  def self.binary?(enc)
    return false if enc.nil?
    __sr_out_of_model("an encoding of this kind") unless enc.is_a?(String) || enc.is_a?(Encoding)
    s = "#{enc}".downcase
    return false if s == "utf-8" || s == "utf-8:utf-8"
    __sr_out_of_model("reading a file in this encoding") unless ["binary", "ascii-8bit", "binary:utf-8", "ascii-8bit:utf-8"].include?(s)
    true
  end
  def self.open(x, m, enc, perm = nil)
    k = key(x)
    # `"wx"`: もうある名前なら例外
    fresh = m.is_a?(String) && m.start_with?("w") && m.split(":", 2)[0].count("x") == 1
    m = m.sub("x", "") if fresh
    if m.is_a?(Integer)
      # EXCL は CREAT と一緒のときだけ働く。SYNC・DSYNC は、書いたものがディスクに出る時だけを変える
      fresh = (m & 192) == 192
      m &= ~(128 | 1052672)
    end
    reads, writes, trunc, appends, create, bin, enc2 = mode(m)
    bin = binary?(enc || enc2) || (bin && enc.nil? && enc2.nil?)
    perm = perm(perm) unless perm.nil?
    raise(Errno::EEXIST, "#{__sr_failed("File exists", "rb_sysopen", x)}") if fresh && __sr_link_there?(x)
    d = state_of(k)
    # はじめて空にして書く名前。はじめから何があっても、書き込みは失敗しないと考える
    first = d == :unknown && trunc && create && !fresh
    d = first ? nil : at(x)
    raise(Errno::EEXIST, "#{__sr_failed("File exists", "rb_sysopen", x)}") if fresh && d
    unslashed(x) if d.nil?
    if d == :null
      d = FileData__sr.new
      d.__sr_discard
    end
    d.__sr_meta_usable(reads, writes) if d.is_a?(FileData__sr) && !d.null
    raise(Errno::EISDIR, "#{__sr_failed("Is a directory", "rb_sysopen", x)}") if d == :dir && writes
    if d == :dir
      d = FileData__sr.new
      d.__sr_folder
    elsif d.nil?
      raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_sysopen", x)}") if !create || state_of(parent(k)).nil?
      d = FileData__sr.new
      $__sr_files[k] = d
      d.__sr_meta_made(perm.nil? ? 438 : perm)
    elsif trunc && !d.null
      __sr_out_of_model("emptying a file that has writes not yet flushed") if d.writer
      d.resize(0)
    end
    f = File.new(d, text(x), reads, writes, appends, bin, false)
    f.__sr_mode_opened(m.is_a?(String) && m.split(":", 2)[0].include?("b"), enc || enc2)
    f
  end
  def self.remove(x)
    return $__sr_files[__sr_link_place(x)] = nil if __sr_link_there?(x)
    d = at(x)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "apply2files", x)}") if d.nil?
    __sr_out_of_model("deleting something that is not a file with File.delete") unless d.is_a?(FileData__sr)
    d.__sr_meta_named(-1)
    $__sr_files[key(x)] = nil
  end
  def self.remove_all(xs)
    xs.each { |x| remove(x) }
    xs.size
  end
  def self.rename(from, to)
    __sr_out_of_model("renaming a link") if __sr_link_there?(from) || __sr_link_there?(to)
    d = at(from)
    # 移す先の途中がファイルなら、移す元がなくても ENOTDIR になる
    state_of(key(to))
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_file_s_rename", "(#{text(from)}, #{text(to)})")}") if d.nil?
    __sr_out_of_model("renaming something that is not a file") if !d.is_a?(FileData__sr) || [:dir, :null].include?(state_of(key(to)))
    unslashed(to) unless state_of(key(to)) == :dir
    # 移す先。その名前に何があったかは結果に出ない（書き込みは失敗しないと考える）
    __sr_out_of_model("renaming a file to a name inside it") if key(to).start_with?("#{key(from)}/")
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "rb_file_s_rename", "(#{text(from)}, #{text(to)})")}") if state_of(key(to)).nil? && state_of(parent(key(to))).nil?
    __sr_out_of_model("renaming a file to another name of the same file") if d.equal?($__sr_files[key(to)]) && d.__sr_meta_many?
    $__sr_files[key(to)].__sr_meta_named(-1) if $__sr_files[key(to)].is_a?(FileData__sr) && key(from) != key(to)
    $__sr_files[key(from)] = nil
    $__sr_files[key(to)] = d
    d.__sr_meta_changed
  end
  def self.make_dir(x)
    __sr_out_of_model("making a directory where a link is") if __sr_link_there?(x)
    d = state_of(key(x))
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "dir_s_mkdir", x)}") if d.nil? && state_of(parent(key(x))).nil?
    # はじめて触る名前は、作るのに失敗しないと考える
    d = nil if d == :unknown
    unslashed(x) unless d.nil? || d == :dir
    raise(Errno::EEXIST, "#{__sr_failed("File exists", "dir_s_mkdir", x)}") unless d.nil?
    $__sr_files[key(x)] = :dir
    $__sr_new_dirs[key(x)] = ($__sr_new_dirs[key(x)] || 0) + 1
  end
  def self.names(k)
    __sr_meta_closed("")
    $__sr_files.select { |f, d| d && parent(f) == k }.keys.map { |f| f[k.size + 1, f.size] }
  end
  def self.children(x, enc, all)
    xs = mixed((all ? [".", ".."] : []) + names(dir_key(x, "dir_initialize")).each { |y| shown(y) })
    binary?(enc) ? xs.map { |y| y.b } : xs
  end
  def self.remove_dir(x)
    __sr_out_of_model("removing a link as a directory") if __sr_link_there?(x)
    __sr_out_of_model("removing a directory that the program did not make") unless at(x).nil? || $__sr_new_dirs.key?(key(x))
    __sr_out_of_model("removing a file with Dir.rmdir") if at(x).is_a?(FileData__sr)
    raise(Errno::ENOENT, "#{__sr_failed("No such file or directory", "dir_s_rmdir", x)}") if at(x).nil?
    raise(Errno::ENOTEMPTY, "#{__sr_failed("Directory not empty", "dir_s_rmdir", x)}") if $__sr_files.any? { |f, d| d && parent(f) == key(x) }
    $__sr_files[key(x)] = nil
  end
  def self.remove_tree(k)
    __sr_meta_closed("")
    $__sr_files.each { |f, d| d.__sr_meta_named(-1) if d.is_a?(FileData__sr) && f.start_with?("#{k}/") }
    $__sr_files.keys.each { |f| $__sr_files[f] = nil if f == k || f.start_with?("#{k}/") }
  end
  # 動かした場所によらない、絶対パスの計算
  def self.expand(x, base)
    s = text(x)
    __sr_out_of_model("a path that starts with ~") if s.start_with?("~")
    __sr_out_of_model("a path that starts with //") if s.start_with?("//")
    unless s.start_with?("/")
      __sr_out_of_model("a path relative to the working directory") if base.nil? && $__sr_cwd.start_with?(".")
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
  # ブロックなしで呼んだときの Enumerator。使うときに、はじめて読む
  def self.__sr_lazy_codepoints(f) = Enumerator.new { |y| f.each_codepoint { |x| y << x } }
  def self.__sr_lazy_chars(f) = Enumerator.new { |y| f.each_char { |x| y << x } }
  def self.__sr_lazy_bytes(f) = Enumerator.new { |y| f.each_byte { |x| y << x } }
  def self.__sr_lazy_lines(f, sep, limit) = Enumerator.new { |y| f.each_line(sep, limit) { |x| y << x } }
  def self.__sr_lazy_file(path, sep, limit, chomp, enc) = Enumerator.new { |y| File.__sr_foreach(path, sep, limit, chomp, enc) { |x| y << x } }
  def self.__sr_lazy_children(path, enc) = Enumerator.new { |y| Dir.each_child(path, enc) { |x| y << x } }
  # 行の区切りと上限の型
  def self.__sr_same(x) = x
  def self.separator(sep, limit)
    raise(TypeError, "no implicit conversion of Symbol into Integer") if sep.is_a?(Symbol) && sep != :__sr_unset && limit == :__sr_unset
    raise(TypeError, "no implicit conversion of Integer into String") if sep.is_a?(Integer) && limit != :__sr_unset
    __sr_out_of_model("a line separator or a limit of this kind") unless (sep == :__sr_unset || sep.nil? || sep.is_a?(String) || sep.is_a?(Integer)) && (limit == :__sr_unset || limit.nil? || limit.is_a?(Integer))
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
  # xs は、書式に当てはめた1つの文字列。引数がなければ空
  def self.printf_on(o, xs)
    raise(ArgumentError, "too few arguments") if xs.empty? && (o.is_a?(IO) || o.is_a?(StringIO))
    if o.is_a?(IO)
      o.write(xs[0])
      return nil
    end
    return o.print(xs[0]) if o.respond_to?(:printf)
    o.printf(xs[0])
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
