# IO::Buffer の代わりのクラスを、spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-io-buffer.md）。CRuby 4.0.4 の io_buffer.c に合わせる。
# メモリは String に持つ。番地で結果が変わる形は、聞かれたら対象外で止める。1行に1つの文だけを書く。
class BufferMemory__sr
  def __sr_library = nil
  # own: このメモリがバッファだけのものか（`IO::Buffer.for(s) { … }` は、s を直接読み書きする）
  def initialize(text, own)
    @text = text
    @own = own
    @left = false
    @moves = 0
  end
  def text
    __sr_out_of_model("a part of a String after the block of IO::Buffer.for") if @left
    @text
  end
  def leave
    @left = true
  end
  # 大きさを変えて、番地が動いたかもしれない回数
  def moves = @moves
  def put(at, x)
    s = text
    if @own
      n = at + x.bytesize
      s.replace(s.byteslice(0, at) + x + s.byteslice(n, s.bytesize - n))
    else
      i = 0
      while i < x.bytesize
        s.setbyte(at + i, x.getbyte(i))
        i += 1
      end
    end
  end
  def resize(n)
    k = @text.bytesize
    return if n == k
    @moves += 1
    @text.replace(n < k ? @text.byteslice(0, n) : @text + "\0".b * (n - k))
  end
end
# IO::Buffer.map のメモリ。shared なら、書いたものがファイルに出て、ファイルへの書き込みも見える
class BufferFile__sr
  def __sr_library = nil
  def initialize(data, at, size, shared)
    @data = data
    @at = at
    @size = size
    @version = data.version
    @copy = shared ? nil : data.io.string.b.byteslice(at, size)
  end
  def text
    __sr_out_of_model("a mapped file that has writes not yet flushed") if @data.writer
    __sr_out_of_model("a mapped file that became shorter") if @data.io.size < @at + @size
    return @data.io.string.b.byteslice(@at, @size) if @copy.nil?
    __sr_out_of_model("a private mapping of a file that was changed") if @data.version != @version
    @copy
  end
  def moves = 0
  def put(at, x)
    s = text
    if @copy.nil?
      io = @data.io
      io.seek(@at + at)
      io.write(x)
      @data.overwritten
    else
      n = at + x.bytesize
      @copy = s.byteslice(0, at) + x + s.byteslice(n, s.bytesize - n)
    end
  end
  def resize(n)
    __sr_out_of_model("resizing a mapped file")
  end
end
class Buffer
  include Comparable
  def __sr_library = nil
  class LockedError < RuntimeError; end
  class AllocationError < RuntimeError; end
  class AccessError < RuntimeError; end
  class InvalidatedError < RuntimeError; end
  class MaskError < ArgumentError; end
  def initialize(size = 65536, flags = :__sr_unset)
    @memory = nil
    @at = 0
    @size = 0
    @flags = 0
    # 切り出したものなら、もとのバッファ（String を直接読むものは :text）
    @root = nil
    @moves = 0
    n = Buffer.__sr_io_count(size, "Size")
    k = flags == :__sr_unset ? Buffer.__sr_io_kind(n) : Buffer.__sr_io_count(flags, "Flags") & 239
    __sr_io_allocate(n, k)
  end
  def self.__sr_io_count(v, what)
    raise(TypeError, "not an Integer") unless v.is_a?(Integer)
    raise(ArgumentError, "#{what} can't be negative!") if v.negative?
    __sr_out_of_model("IO::Buffer with an Integer this large") if v > 4611686018427387903
    v
  end
  # 組み込みのクラスの名前。クラスの値を文字列にすると、名前の変わったクラスのことを追えなくなる
  def self.__sr_io_name(v) = v.nil? ? "nil" : v.is_a?(Integer) ? "Integer" : v.is_a?(String) ? "String" : v.is_a?(Symbol) ? "Symbol" : "Array"
  # 1ページ（4096 バイト）から MAPPED、それより小さければ INTERNAL
  def self.__sr_io_kind(n) = n >= 4096 ? 4 : 2
  def __sr_io_allocate(n, flags)
    return if n.zero?
    # allocate の語があるだけで、ほかの書き換えはクラスの値への allocate を疑う
    raise(AllocationError, "Could not alloc" + "ate buffer!") if (flags & 6).zero?
    __sr_out_of_model("an IO::Buffer this large") if n > 16777216
    @memory = BufferMemory__sr.new("\0".b * n, true)
    @at = 0
    @size = n
    @flags = flags
    @root = nil
  end
  def __sr_io_set(memory, at, size, flags, root)
    @memory = memory
    @at = at
    @size = size
    @flags = flags
    @root = root
    @moves = memory.nil? ? 0 : memory.moves
    self
  end
  def self.for(s)
    raise(TypeError, "no implicit conversion of #{Buffer.__sr_io_name(s)} into String") if s.nil? || s.is_a?(Integer) || s.is_a?(Symbol) || s.is_a?(Array)
    __sr_out_of_model("IO::Buffer.for of a value of this kind") unless s.is_a?(String)
    return Buffer.new(0).__sr_io_set(BufferMemory__sr.new(s.b, true), 0, s.bytesize, 129, :text) unless block_given?
    ro = s.frozen?
    m = BufferMemory__sr.new(s, false)
    b = Buffer.new(0).__sr_io_set(m, 0, s.bytesize, ro ? 129 : 1, :text)
    begin
      yield b
    ensure
      b.free
      m.leave unless ro
    end
  end
  # IO::Buffer.map。Array#map と同じ名前にすると、ほかの書き換えが見分けられない
  def self.__sr_io_map(file, size = nil, offset = 0, flags = 0)
    raise(TypeError, "expected IO or #fileno, #{Buffer.__sr_io_name(file)} given") if file.is_a?(String) || file.is_a?(Integer)
    __sr_out_of_model("IO::Buffer.map of a value of this kind") unless file.is_a?(IO)
    d = file.__sr_data
    whole = d.io.size
    raise(ArgumentError, "Invalid negative or zero file size!") if whole.zero?
    n = size.nil? ? whole : Buffer.__sr_io_count(size, "Size")
    raise(ArgumentError, "Size can't be zero!") if n.zero?
    raise(ArgumentError, "Size can't be larger than file size!") if n > whole
    __sr_out_of_model("an offset of this kind in IO::Buffer.map") unless offset.is_a?(Integer)
    raise(ArgumentError, "Offset can't be negative!") if offset.negative?
    raise(ArgumentError, "Offset too large!") if offset >= whole
    n = whole - offset if size.nil?
    raise(ArgumentError, "Offset too large!") if whole - offset < n
    k = Buffer.__sr_io_count(flags, "Flags") & 192
    raise(Errno::EINVAL, "io_buffer_map_file:mmap") unless (offset % 4096).zero?
    raise(Errno::EACCES, "io_buffer_map_file:mmap") if !file.__sr_reads? || (k.zero? && !file.__sr_writes?)
    m = BufferFile__sr.new(d, offset, n, (k & 64).zero?)
    Buffer.new(0).__sr_io_set(m, 0, n, k | ((k & 64).zero? ? 13 : 4), nil)
  end
  def __sr_io_memory = @memory
  def __sr_io_at = @at
  def __sr_io_root = @root
  # もとのバッファの中を、まだ指しているか
  def __sr_io_valid
    return true if @root.nil?
    return false if @memory.nil?
    # `==` は Comparable のものになる
    if @root.is_a?(Symbol)
      @memory.text
      return true
    end
    m = @root.__sr_io_memory
    return false if m.nil?
    __sr_out_of_model("a slice of an IO::Buffer that was allocated again") unless m.equal?(@memory)
    return false if @at + @size > @root.size
    __sr_out_of_model("a slice of an IO::Buffer whose memory may have moved") if @moves != m.moves
    true
  end
  def valid? = __sr_io_valid
  def __sr_io_reading
    raise(InvalidatedError, "Buffer has been invalidated!") unless __sr_io_valid
    @memory.nil? ? "" : @memory.text
  end
  def __sr_io_writing
    raise(AccessError, "Buffer is not writable!") if readonly?
    raise(InvalidatedError, "Buffer is invalid!") unless __sr_io_valid
  end
  # 確かめずに読むもの。CRuby は、なくなったメモリを読むことがある
  def __sr_io_bytes
    __sr_out_of_model("reading an IO::Buffer after its memory is gone") unless __sr_io_valid
    @memory.nil? ? "".b : @memory.text.byteslice(@at, @size).b
  end
  def __sr_io_put(at, x)
    @memory.put(@at + at, x) unless x.empty?
  end
  def __sr_io_range(at, n)
    raise(ArgumentError, "Specified offset+length is bigger than the buffer size!") if at + n > @size
  end
  def __sr_io_offset(v) = v.nil? ? 0 : Buffer.__sr_io_count(v, "Offset")
  # 長さを省くと、終わりまで
  def __sr_io_length(v, at)
    return Buffer.__sr_io_count(v, "Length") unless v.nil?
    raise(ArgumentError, "The given offset is bigger than the buffer size!") if at > @size
    @size - at
  end
  def size = @size
  def __sr_io_size = @size
  def null? = @memory.nil?
  def empty? = @size.zero?
  def external? = @flags & 1 != 0
  def internal? = @flags & 2 != 0
  def mapped? = @flags & 4 != 0
  def shared? = @flags & 8 != 0
  def locked? = @flags & 32 != 0
  def private? = @flags & 64 != 0
  def readonly? = @flags & 128 != 0
  # 例外で抜けると、かかったまま残る
  def locked
    raise(LockedError, "Buffer already locked!") if locked?
    @flags = @flags | 32
    x = yield self
    @flags = @flags & 223
    x
  end
  def free
    raise(LockedError, "Buffer is locked!") if locked?
    return self if @memory.nil?
    __sr_io_set(nil, 0, 0, 0, nil)
  end
  def transfer
    raise(LockedError, "Cannot transfer ownership of locked buffer!") if locked?
    b = Buffer.new(0).__sr_io_set(@memory, @at, @size, @flags, @root)
    b.__sr_io_moved(@moves)
    __sr_io_set(nil, 0, 0, @flags, nil)
    b
  end
  def __sr_io_moved(n)
    @moves = n
  end
  def slice(offset = nil, length = nil)
    at = __sr_io_offset(offset)
    n = __sr_io_length(length, at)
    __sr_io_range(at, n)
    b = Buffer.new(0).__sr_io_set(@memory, @at + at, n, @flags & 128, @root.nil? ? self : @root)
    b.__sr_io_moved(@moves) unless @root.nil?
    b
  end
  def resize(size)
    n = Buffer.__sr_io_count(size, "Size")
    raise(LockedError, "Cannot resize locked buffer!") if locked?
    if @memory.nil?
      __sr_io_allocate(n, Buffer.__sr_io_kind(n))
      return self
    end
    raise(AccessError, "Cannot resize external buffer!") if external?
    __sr_out_of_model("an IO::Buffer this large") if n > 16777216
    if (@flags & 6).zero?
      __sr_out_of_model("resizing a slice to 0") if n.zero?
      x = __sr_io_bytes
      __sr_io_allocate(n, Buffer.__sr_io_kind(n))
      __sr_io_put(0, x.byteslice(0, n))
    elsif n.zero?
      __sr_out_of_model("a failure of mremap") if mapped?
      free
    else
      @memory.resize(n)
      @size = n
    end
    self
  end
  # dup と clone（意味論では、この名前のメソッドを定義できない）
  def __sr_io_dup
    s = __sr_io_reading
    b = Buffer.new(@size)
    b.set_string(s.byteslice(@at, @size)) unless @size.zero?
    b
  end
  def self.__sr_io_type(t)
    raise(TypeError, "wrong argument type #{Buffer.__sr_io_name(t)} (expected Symbol)") if t.nil? || t.is_a?(String) || t.is_a?(Integer)
    __sr_out_of_model("a type of IO::Buffer that is not a Symbol") unless t.is_a?(Symbol)
    t
  end
  def self.__sr_io_width(t)
    case t
    when :U8, :S8 then 1
    when :u16, :U16, :s16, :S16 then 2
    when :u32, :U32, :s32, :S32, :f32, :F32 then 4
    when :u64, :U64, :s64, :S64, :f64, :F64 then 8
    when :u128, :U128, :s128, :S128 then 16
    else raise(ArgumentError, "Invalid type name!")
    end
  end
  def self.size_of(t)
    return __sr_io_width(__sr_io_type(t)) unless t.is_a?(Array)
    n = 0
    t.each { |x| n += __sr_io_width(__sr_io_type(x)) }
    n
  end
  def self.__sr_io_unpack(t, s)
    case t
    when :U8 then s.unpack1("C")
    when :S8 then s.unpack1("c")
    when :u16 then s.unpack1("S<")
    when :U16 then s.unpack1("S>")
    when :s16 then s.unpack1("s<")
    when :S16 then s.unpack1("s>")
    when :u32 then s.unpack1("L<")
    when :U32 then s.unpack1("L>")
    when :s32 then s.unpack1("l<")
    when :S32 then s.unpack1("l>")
    when :u64 then s.unpack1("Q<")
    when :U64 then s.unpack1("Q>")
    when :s64 then s.unpack1("q<")
    when :S64 then s.unpack1("q>")
    when :f32 then s.unpack1("e")
    when :F32 then s.unpack1("g")
    when :f64 then s.unpack1("E")
    when :F64 then s.unpack1("G")
    else __sr_out_of_model("128-bit integers of IO::Buffer")
    end
  end
  def self.__sr_io_pack(t, v)
    case t
    when :U8 then [__sr_io_uint(v)].pack("C")
    when :S8 then [__sr_io_int(v)].pack("c")
    when :u16 then [__sr_io_uint(v)].pack("S<")
    when :U16 then [__sr_io_uint(v)].pack("S>")
    when :s16 then [__sr_io_int(v)].pack("s<")
    when :S16 then [__sr_io_int(v)].pack("s>")
    when :u32 then [__sr_io_uint(v)].pack("L<")
    when :U32 then [__sr_io_uint(v)].pack("L>")
    when :s32 then [__sr_io_int(v)].pack("l<")
    when :S32 then [__sr_io_int(v)].pack("l>")
    when :u64 then [__sr_io_long(v, "unsigned long long", 64)].pack("Q<")
    when :U64 then [__sr_io_long(v, "unsigned long long", 64)].pack("Q>")
    when :s64 then [__sr_io_long(v, "long long", 63)].pack("q<")
    when :S64 then [__sr_io_long(v, "long long", 63)].pack("q>")
    when :f32 then [__sr_io_float(v)].pack("e")
    when :F32 then [__sr_io_float(v)].pack("g")
    when :f64 then [__sr_io_float(v)].pack("E")
    when :F64 then [__sr_io_float(v)].pack("G")
    else __sr_out_of_model("128-bit integers of IO::Buffer")
    end
  end
  # C の数にする。Float は 0 の側に丸める
  def self.__sr_io_whole(v)
    return v if v.is_a?(Integer)
    raise(TypeError, "no implicit conversion of String into Integer") if v.is_a?(String)
    __sr_out_of_model("a value of this kind in an IO::Buffer") unless v.is_a?(Float) && v.abs < 1000000000000000.0
    v.to_i
  end
  def self.__sr_io_uint(v)
    raise(TypeError, "no implicit conversion of nil into Integer") if v.nil?
    n = __sr_io_whole(v)
    __sr_out_of_model("the RangeError of an Integer this large") if n.bit_length > 63
    raise(RangeError, "integer #{n} too big to convert to 'unsigned int'") if n > 4294967295
    raise(RangeError, "integer #{n} too small to convert to 'unsigned int'") if n < -2147483648
    n
  end
  def self.__sr_io_int(v)
    raise(TypeError, "no implicit conversion from nil to integer") if v.nil?
    n = __sr_io_whole(v)
    __sr_out_of_model("the RangeError of an Integer this large") if n.bit_length > 63
    raise(RangeError, "integer #{n} too big to convert to 'int'") if n > 2147483647
    raise(RangeError, "integer #{n} too small to convert to 'int'") if n < -2147483648
    n
  end
  def self.__sr_io_long(v, name, bits)
    __sr_out_of_model("the TypeError of this value in a 64-bit integer") if v.nil? || v.is_a?(String)
    n = __sr_io_whole(v)
    __sr_out_of_model("the RangeError of a negative Integer this large") if n.negative? && n.bit_length > 63
    raise(RangeError, "bignum too big to convert into '#{name}'") if n.bit_length > bits
    n
  end
  def self.__sr_io_float(v)
    raise(TypeError, "no implicit conversion to float from nil") if v.nil?
    raise(TypeError, "no implicit conversion to float from string") if v.is_a?(String)
    __sr_out_of_model("a value of this kind in an IO::Buffer") unless v.is_a?(Float) || v.is_a?(Integer)
    v.to_f
  end
  def __sr_io_fits(t, at)
    n = Buffer.__sr_io_width(t)
    raise(ArgumentError, "Type extends beyond end of buffer! (offset=#{at} > size=#{@size})") if at + n > @size
    n
  end
  def __sr_io_get(s, t, at)
    n = __sr_io_fits(t, at)
    Buffer.__sr_io_unpack(t, s.byteslice(@at + at, n))
  end
  def get_value(type, offset)
    at = Buffer.__sr_io_count(offset, "Offset")
    s = __sr_io_reading
    __sr_io_get(s, Buffer.__sr_io_type(type), at)
  end
  def get_values(types, offset)
    at = Buffer.__sr_io_count(offset, "Offset")
    s = __sr_io_reading
    raise(ArgumentError, "Argument buffer_types should be an array!") unless types.is_a?(Array)
    out = []
    types.each do |t|
      out << __sr_io_get(s, Buffer.__sr_io_type(t), at)
      at += Buffer.__sr_io_width(t)
    end
    out
  end
  # 値を書いて、次の位置を返す
  def __sr_io_store(t, at, v)
    n = __sr_io_fits(t, at)
    x = Buffer.__sr_io_pack(t, v)
    __sr_io_put(at, x)
    at + n
  end
  def set_value(type, offset, value)
    at = Buffer.__sr_io_count(offset, "Offset")
    __sr_io_writing
    __sr_io_store(Buffer.__sr_io_type(type), at, value)
  end
  def set_values(types, offset, values)
    raise(ArgumentError, "Argument buffer_types should be an array!") unless types.is_a?(Array)
    raise(ArgumentError, "Argument values should be an array!") unless values.is_a?(Array)
    raise(ArgumentError, "Argument buffer_types and values should have the same length!") if types.size != values.size
    at = Buffer.__sr_io_count(offset, "Offset")
    __sr_io_writing
    types.each_with_index { |t, i| at = __sr_io_store(Buffer.__sr_io_type(t), at, values[i]) }
    at
  end
  def __sr_io_times(t, offset, count)
    at = offset == :__sr_unset ? 0 : Buffer.__sr_io_count(offset, "Offset")
    return [at, Buffer.__sr_io_count(count, "Count")] unless count == :__sr_unset
    raise(ArgumentError, "The given offset is bigger than the buffer size!") if at > @size
    [at, (@size - at) / Buffer.__sr_io_width(t)]
  end
  # ブロックの中でメモリが変わると、CRuby はなくなった所を読む
  def __sr_io_same(m)
    __sr_out_of_model("an IO::Buffer that is freed or resized in its own each") unless @memory.equal?(m) || (m.nil? && @memory.nil?)
  end
  def each(type = :U8, offset = :__sr_unset, count = :__sr_unset)
    __sr_out_of_model("IO::Buffer#each without a block") unless block_given?
    __sr_io_reading
    t = Buffer.__sr_io_type(type)
    at, n = __sr_io_times(t, offset, count)
    m = @memory
    k = @size
    n.times do
      __sr_io_same(m)
      __sr_out_of_model("an IO::Buffer that is freed or resized in its own each") if @size != k
      # ブロックが書いたものも見える
      yield at, __sr_io_get(__sr_io_reading, t, at)
      at += Buffer.__sr_io_width(t)
    end
    self
  end
  def each_byte(offset = :__sr_unset, count = :__sr_unset)
    __sr_out_of_model("IO::Buffer#each_byte without a block") unless block_given?
    __sr_io_reading
    at, n = __sr_io_times(:U8, offset, count)
    __sr_out_of_model("IO::Buffer#each_byte past the end") if at + n > @size
    m = @memory
    k = @size
    n.times do |i|
      __sr_io_same(m)
      __sr_out_of_model("an IO::Buffer that is freed or resized in its own each") if @size != k
      yield __sr_io_reading.getbyte(@at + at + i)
    end
    self
  end
  def values(type = :U8, offset = :__sr_unset, count = :__sr_unset)
    s = __sr_io_reading
    t = Buffer.__sr_io_type(type)
    at, n = __sr_io_times(t, offset, count)
    out = []
    n.times do
      out << __sr_io_get(s, t, at)
      at += Buffer.__sr_io_width(t)
    end
    out
  end
  # x の from バイト目から n バイトを写す
  def __sr_io_copy(x, offset, length, from)
    at = offset == :__sr_unset ? 0 : Buffer.__sr_io_count(offset, "Offset")
    k = from == :__sr_unset ? 0 : Buffer.__sr_io_count(from, "Offset")
    raise(ArgumentError, "The given source offset is bigger than the source itself!") if k > x.bytesize
    n = length.nil? ? x.bytesize - k : Buffer.__sr_io_count(length, "Length")
    __sr_io_writing
    __sr_io_range(at, n)
    raise(ArgumentError, "The computed source range exceeds the size of the source buffer!") if k + n > x.bytesize
    __sr_io_put(at, x.byteslice(k, n))
    n
  end
  def self.__sr_io_buffer(b)
    raise(TypeError, "wrong argument type #{Buffer.__sr_io_name(b)} (expected IO::Buffer)") if b.nil? || b.is_a?(String) || b.is_a?(Integer)
    __sr_out_of_model("an argument that is not an IO::Buffer") unless b.is_a?(Buffer)
    b
  end
  def copy(source, offset = :__sr_unset, length = nil, from = :__sr_unset)
    b = Buffer.__sr_io_buffer(source)
    b.__sr_io_reading
    __sr_io_copy(b.__sr_io_bytes, offset, length, from)
  end
  def set_string(source, offset = :__sr_unset, length = nil, from = :__sr_unset)
    raise(TypeError, "no implicit conversion of #{Buffer.__sr_io_name(source)} into String") if source.nil? || source.is_a?(Integer) || source.is_a?(Symbol)
    __sr_out_of_model("IO::Buffer#set_string of a value of this kind") unless source.is_a?(String)
    __sr_io_copy(source.b, offset, length, from)
  end
  def get_string(offset = nil, length = nil, encoding = :__sr_unset)
    at = __sr_io_offset(offset)
    n = __sr_io_length(length, at)
    s = __sr_io_reading
    __sr_io_range(at, n)
    x = s.byteslice(@at + at, n).b
    encoding == :__sr_unset ? x : x.force_encoding(encoding)
  end
  def clear(value = 0, offset = nil, length = nil)
    v = Buffer.__sr_io_uint(value)
    at = __sr_io_offset(offset)
    n = __sr_io_length(length, at)
    __sr_io_writing
    __sr_io_range(at, n)
    __sr_io_put(at, [v].pack("C") * n)
    self
  end
  # 大きさ、同じなら中身の順
  def <=>(other)
    a = __sr_io_reading
    c = Buffer.__sr_io_buffer(other)
    b = c.__sr_io_reading
    return @size < c.__sr_io_size ? -1 : 1 if @size != c.__sr_io_size
    r = a.byteslice(@at, @size).b <=> b.byteslice(c.__sr_io_at, c.__sr_io_size).b
    __sr_out_of_model("the size of the difference of two IO::Buffers") if $__sr_buffer_signs && r != 0
    r
  end
  def self.__sr_io_shown(v) = v.to_s(16).rjust(2, "0")
  def hexdump(offset = nil, length = nil, width = 16)
    at = __sr_io_offset(offset)
    n = __sr_io_length(length, at)
    w = Buffer.__sr_io_count(width, "Width")
    raise(ArgumentError, "Width must be at least 1!") if w.zero?
    __sr_io_range(at, n)
    return nil if @memory.nil? || !__sr_io_valid
    __sr_io_lines(at, at + n, w).join("\n")
  end
  def __sr_io_lines(at, to, w)
    s = @memory.text
    out = []
    while at < to
      hex = +""
      seen = +""
      w.times do |i|
        if at + i < to
          v = s.getbyte(@at + at + i)
          hex << " " << Buffer.__sr_io_shown(v)
          seen << (v > 31 && v < 127 ? v.chr : ".")
        else
          hex << "   "
        end
      end
      out << "0x#{at.to_s(16).rjust(8, "0")} #{hex} #{seen}"
      at += w
    end
    out
  end
  # 番地が出る
  def to_s
    __sr_out_of_model("the address of an IO::Buffer") unless @memory.nil?
    __sr_out_of_model("the text of an IO::Buffer after transfer or of its slice") unless @flags.zero? && @root.nil?
    "#<IO::Buffer 0x0000000000000000+0 NULL>"
  end
  def inspect = to_s
  # 2つの指す所が重なるか
  def __sr_io_overlaps(b)
    return false if @memory.nil? || b.null? || !@memory.equal?(b.__sr_io_memory)
    c = b.__sr_io_at
    c < @at ? @at < c + b.__sr_io_size : c < @at + @size
  end
  def __sr_io_mask(mask)
    b = Buffer.__sr_io_buffer(mask)
    raise(MaskError, "Zero-length mask given!") if b.empty?
    b
  end
  def __sr_io_mix(op, x, y)
    n = y.bytesize
    out = []
    x.bytes.each_with_index do |v, i|
      w = y.getbyte(i % n)
      out << (op == :and ? v & w : op == :or ? v | w : v ^ w)
    end
    out.pack("C*")
  end
  def __sr_io_mixed(op, mask)
    b = __sr_io_mask(mask)
    x = __sr_io_mix(op, __sr_io_bytes, b.__sr_io_bytes)
    c = Buffer.new(@size)
    c.set_string(x)
    c
  end
  def __sr_io_mix!(op, mask)
    b = __sr_io_mask(mask)
    raise(MaskError, "Mask overlaps source buffer!") if __sr_io_overlaps(b)
    __sr_io_writing
    __sr_io_put(0, __sr_io_mix(op, __sr_io_bytes, b.__sr_io_bytes))
    self
  end
  def &(mask) = __sr_io_mixed(:and, mask)
  def |(mask) = __sr_io_mixed(:or, mask)
  def ^(mask) = __sr_io_mixed(:xor, mask)
  def and!(mask) = __sr_io_mix!(:and, mask)
  def or!(mask) = __sr_io_mix!(:or, mask)
  def xor!(mask) = __sr_io_mix!(:xor, mask)
  def ~
    x = __sr_io_bytes
    b = Buffer.new(@size)
    b.set_string(x)
    b.not!
  end
  def not!
    __sr_io_writing
    __sr_io_put(0, __sr_io_bytes.bytes.map { |v| 255 - v }.pack("C*"))
    self
  end
end
