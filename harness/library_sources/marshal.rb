# `Marshal.dump`・`Marshal.load` を、spinelean の Ruby で書いたもの（CRuby 4.0.4 の marshal.c の w_object・r_object の順のとおり。
# docs/decisions/2026-12-25-marshal-objects.md）。MarshalPass（harness/source_rewrite_marshal.rb）が、使う定義だけをファイルの先頭に置く。
# 1行に1つの文だけを書く。クラスごとの部分（__sr_marshal_name・__sr_marshal_make・__sr_marshal_fill）は、MarshalPass がファイルのクラスから作る。
# 整数・Float のバイトは、意味論の Marshal で作る（__sr_marshal_leaf・__sr_marshal_unleaf。harness/ast.rb が `Marshal.dump`・`Marshal.load` と
# 同じに読む。`Marshal` と書くと、ほかの書き換えの段が、知らないところでオブジェクトを作りうるとみて止まる）。
# st は [書いたバイトの並び, 書いた Symbol, 書いたオブジェクト, 読み戻すだけか]
def __sr_marshal_dump(x, copied)
  st = [["\x04\b".b], [], [], copied]
  __sr_marshal_write(st, x)
  st[0].join
end
def __sr_marshal_long(n)
  __sr_marshal_leaf(n).byteslice(3, 9)
end
def __sr_marshal_bytes(s)
  __sr_marshal_long(s.bytesize) + s.b
end
def __sr_marshal_symbol(st, s)
  i = st[1].index(s)
  if i.nil?
    st[1] << s
    t = s.id2name
    __sr_out_of_model("marshal dump of a Symbol with this encoding") unless t.ascii_only? || t.encoding == Encoding::UTF_8
    st[0] << (t.ascii_only? ? "" : "I") + ":" + __sr_marshal_bytes(t)
    unless t.ascii_only?
      st[0] << "\x06"
      __sr_marshal_symbol(st, :E)
      st[0] << "T"
    end
  else
    st[0] << ";" + __sr_marshal_long(i)
  end
end
# 前に書いたオブジェクトなら、その番号を書いて true。そうでなければ番号を付けて false
def __sr_marshal_linked(st, x)
  i = st[2].index { |y| __sr_marshal_same(y, x, st[3]) }
  if i.nil?
    st[2] << [x]
    false
  else
    st[0] << "@" + __sr_marshal_long(i)
    true
  end
end
def __sr_marshal_same(y, x, copied)
  y = y[0]
  return y.is_a?(String) && y.bytesize == x.bytesize && y.b == x.b && y.equal?(x) if x.is_a?(String)
  if x.is_a?(Float)
    return false unless y.is_a?(Float) && (y == x && 1.0 / y == 1.0 / x || y.nan? && x.nan?)
    # この範囲の Float は、CRuby では値が同じなら同じオブジェクト
    return true if x == 0.0 && 1.0 / x > 0.0 || x.abs >= 1.7272337110188893e-77 && x.abs < 1.157920892373162e77
    copied || __sr_out_of_model("marshal dump of the same Float twice")
    return false
  end
  if x.is_a?(Numeric) || x.is_a?(Range)
    copied || y.is_a?(Float) || !(x.is_a?(Range) ? y.is_a?(Range) : y.is_a?(Numeric)) || y != x || __sr_out_of_model("marshal dump of the same value twice")
    return false
  end
  !y.is_a?(Numeric) && !y.is_a?(Range) && !y.is_a?(String) && y.equal?(x)
end
def __sr_marshal_write(st, x)
  if x.nil?
    st[0] << "0"
  elsif x.is_a?(TrueClass)
    st[0] << "T"
  elsif x.is_a?(FalseClass)
    st[0] << "F"
  elsif x.is_a?(Symbol)
    __sr_marshal_symbol(st, x)
  elsif x.is_a?(Integer)
    if x.bit_length <= 30
      st[0] << __sr_marshal_leaf(x).byteslice(2, 9)
    elsif x.bit_length <= 62
      # 番号は進むが、後で指されることはない
      st[2] << [nil]
      st[0] << __sr_marshal_leaf(x).byteslice(2, 99)
    elsif !__sr_marshal_linked(st, x)
      s = __sr_marshal_leaf(x)
      st[0] << s.byteslice(2, s.bytesize - 2)
    end
  elsif x.is_a?(Proc)
    raise(TypeError, "no _dump_data is defined for class Proc")
  elsif !__sr_marshal_linked(st, x)
    __sr_marshal_body(st, x)
  end
end
def __sr_marshal_body(st, x)
  if x.is_a?(Float)
    st[0] << __sr_marshal_leaf(x).byteslice(2, 99)
  elsif x.instance_of?(String)
    __sr_marshal_string(st, x)
  elsif x.instance_of?(Array)
    st[0] << "[" + __sr_marshal_long(x.size)
    x.each { |y| __sr_marshal_write(st, y) }
  elsif x.instance_of?(Hash)
    raise(TypeError, "can't dump hash with default proc") unless x.default_proc.nil?
    st[0] << (x.default.nil? ? "{" : "}") + __sr_marshal_long(x.size)
    x.each { |k, v|
      __sr_marshal_write(st, k)
      __sr_marshal_write(st, v)
    }
    __sr_marshal_write(st, x.default) unless x.default.nil?
  elsif x.instance_of?(Range)
    st[0] << "o"
    __sr_marshal_symbol(st, :Range)
    st[0] << "\b"
    __sr_marshal_symbol(st, :excl)
    __sr_marshal_write(st, x.exclude_end?)
    __sr_marshal_symbol(st, :begin)
    __sr_marshal_write(st, x.begin)
    __sr_marshal_symbol(st, :end)
    __sr_marshal_write(st, x.end)
  elsif x.is_a?(Rational)
    st[0] << "U"
    __sr_marshal_symbol(st, :Rational)
    __sr_marshal_write(st, [x.numerator, x.denominator])
  elsif x.is_a?(Complex)
    st[0] << "U"
    __sr_marshal_symbol(st, :Complex)
    __sr_marshal_write(st, [x.real, x.imaginary])
  else
    __sr_marshal_object(st, x)
  end
end
def __sr_marshal_string(st, x)
  if x.ascii_only?
    # ASCII だけの文字列がバイト列かどうかは、"\0" の表示で見分ける
    binary = (x + "\0").inspect.end_with?("x00\"")
  else
    binary = x.encoding == Encoding::BINARY
  end
  st[0] << (binary ? "" : "I") + "\"" + __sr_marshal_bytes(x)
  unless binary
    st[0] << "\x06"
    __sr_marshal_symbol(st, :E)
    st[0] << "T"
  end
end
# Struct と Data、ふつうのクラスのオブジェクト
def __sr_marshal_object(st, x)
  name = __sr_marshal_name(x)
  __sr_out_of_model("marshal dump of this value") if name.nil?
  record = x.is_a?(Struct) || x.is_a?(Data)
  st[0] << (record ? "S" : "o")
  __sr_marshal_symbol(st, name.to_sym)
  names = record ? __sr_marshal_members(name) : __sr_marshal_ivars(st, x)
  st[0] << __sr_marshal_long(names.size)
  names.each { |n|
    __sr_marshal_symbol(st, n)
    __sr_marshal_write(st, __sr_marshal_get(x, n, record))
  }
end
# ここから読む側。rd は [バイト列, 位置, 読んだ Symbol, 読んだオブジェクト]
def __sr_marshal_load(s)
  __sr_out_of_model("marshal load of a value that is not a String") unless s.is_a?(String)
  rd = [s.b, 0, [], []]
  major = __sr_marshal_byte(rd)
  minor = __sr_marshal_byte(rd)
  raise(TypeError, "incompatible marshal file format (can't be read)\n\tformat version 4.8 required; #{major}.#{minor} given") if major != 4 || minor > 8
  __sr_marshal_read(rd)
end
def __sr_marshal_byte(rd)
  b = rd[0].getbyte(rd[1])
  raise(ArgumentError, "marshal data too short") if b.nil?
  rd[1] += 1
  b
end
def __sr_marshal_take(rd, n)
  raise(ArgumentError, "negative string size (or size too big)") if n < 0
  raise(ArgumentError, "marshal data too short") if rd[1] + n > rd[0].bytesize
  rd[1] += n
  n == 0 ? "".b : rd[0].byteslice(rd[1] - n, n)
end
def __sr_marshal_count(rd)
  c = __sr_marshal_byte(rd)
  return 0 if c == 0
  return c - 5 if c > 4 && c < 128
  return c - 251 if c > 127 && c < 252
  size = c < 5 ? c : 256 - c
  __sr_out_of_model("marshal load of a huge length") if size > 4
  n = 0
  size.times { |i| n += __sr_marshal_byte(rd) << (8 * i) }
  c < 5 ? n : n - (1 << (8 * size))
end
# 名前。type は読んだ種類のバイト
def __sr_marshal_word(rd, type)
  if type == 59
    i = __sr_marshal_count(rd)
    s = i < 0 ? nil : rd[2][i]
    raise(ArgumentError, "bad symbol") if s.nil?
    return s
  end
  coded = type == 73
  type = __sr_marshal_byte(rd) if coded
  raise(ArgumentError, "dump format error for symbol(0x#{type.to_s(16)})") if type != 58
  t = __sr_marshal_take(rd, __sr_marshal_count(rd))
  at = rd[2].size
  rd[2] << nil
  if coded
    __sr_out_of_model("marshal load of a Symbol with this encoding") unless __sr_marshal_count(rd) == 1 && __sr_marshal_word(rd, __sr_marshal_byte(rd)) == :E && __sr_marshal_read(rd) == true
    t = t.force_encoding("UTF-8")
  elsif !t.ascii_only?
    __sr_out_of_model("marshal load of a byte Symbol")
  end
  rd[2][at] = t.to_sym
end
def __sr_marshal_read(rd)
  type = __sr_marshal_byte(rd)
  if type == 48
    nil
  elsif type == 84
    true
  elsif type == 70
    false
  elsif type == 105
    __sr_marshal_count(rd)
  elsif type == 58 || type == 59
    __sr_marshal_word(rd, type)
  elsif type == 64
    i = __sr_marshal_count(rd)
    x = i < 0 ? nil : rd[3][i]
    raise(ArgumentError, "dump format error (unlinked)") if x.nil?
    __sr_out_of_model("marshal load of a link to a value not made yet") if x.size == 0
    # 指されたことがある印
    x[1] = true
    x[0]
  elsif type == 73
    __sr_marshal_coded(rd)
  else
    at = rd[3].size
    rd[3] << []
    __sr_marshal_made(rd, type, rd[3][at])
  end
end
# `I`: 後ろにエンコーディングが付いた文字列か Symbol
def __sr_marshal_coded(rd)
  type = __sr_marshal_byte(rd)
  if type == 58
    rd[1] -= 1
    return __sr_marshal_word(rd, 73)
  end
  __sr_out_of_model("marshal load of a value with instance variables") if type != 34
  s = __sr_marshal_take(rd, __sr_marshal_count(rd))
  slot = [s]
  rd[3] << slot
  __sr_out_of_model("marshal load of a String with instance variables") unless __sr_marshal_count(rd) == 1 && __sr_marshal_word(rd, __sr_marshal_byte(rd)) == :E
  utf8 = __sr_marshal_read(rd)
  __sr_out_of_model("marshal load of a String with this encoding") unless utf8 == true || s.ascii_only?
  s.force_encoding("UTF-8")
end
# slot は、このオブジェクトを後で指すための入れ物
def __sr_marshal_made(rd, type, slot)
  if type == 34
    slot << __sr_marshal_take(rd, __sr_marshal_count(rd))
  elsif type == 102
    n = rd[1]
    __sr_marshal_take(rd, __sr_marshal_count(rd))
    slot << __sr_marshal_unleaf("\x04\bf".b + rd[0].byteslice(n, rd[1] - n))
  elsif type == 108
    # 符号のバイトは、"-" のほかはどれも正の数と読む
    below = __sr_marshal_byte(rd) == 45
    n = rd[1]
    __sr_marshal_take(rd, __sr_marshal_count(rd) * 2)
    slot << __sr_marshal_unleaf((below ? "\x04\bl-" : "\x04\bl+").b + rd[0].byteslice(n, rd[1] - n))
  elsif type == 91
    n = __sr_marshal_count(rd)
    raise(ArgumentError, "negative array size (or size too big)") if n < 0
    xs = []
    slot << xs
    n.times { xs.push(__sr_marshal_read(rd)) }
  elsif type == 123 || type == 125
    n = __sr_marshal_count(rd)
    __sr_out_of_model("marshal load of a negative length") if n < 0
    h = {}
    slot << h
    n.times {
      k = __sr_marshal_read(rd)
      h[k] = __sr_marshal_read(rd)
    }
    __sr_marshal_default(rd, slot) if type == 125
  elsif type == 85
    name = __sr_marshal_word(rd, __sr_marshal_byte(rd))
    __sr_out_of_model("marshal load of a value with marshal_load") unless name == :Rational || name == :Complex
    xs = __sr_marshal_read(rd)
    slot << (name == :Rational ? Rational(xs[0], xs[1]) : Complex(xs[0], xs[1]))
  elsif type == 111 || type == 83
    __sr_marshal_instance(rd, type, slot)
  elsif type == 47 || type == 67 || type == 77 || type == 99 || type == 100 || type == 101 || type == 109 || type == 117
    __sr_out_of_model("marshal load of this type")
  else
    raise(ArgumentError, "dump format error(0x#{type.to_s(16)})")
  end
  slot[0]
end
# 既定値のある Hash。String の既定値は、作るときに渡す（後から入れると、意味論では写しになる）
def __sr_marshal_default(rd, slot)
  d = __sr_marshal_read(rd)
  return slot[0].default = d unless d.is_a?(String)
  __sr_out_of_model("marshal load of a Hash that holds itself, with a String default") if slot.size > 1
  h = Hash.new(d)
  slot[0].each { |k, v| h[k] = v }
  slot[0] = h
end
def __sr_marshal_instance(rd, type, slot)
  name = __sr_marshal_word(rd, __sr_marshal_byte(rd)).id2name
  if name == "Range" && type == 111
    parts = {}
    __sr_marshal_count(rd).times {
      k = __sr_marshal_word(rd, __sr_marshal_byte(rd))
      parts[k] = __sr_marshal_read(rd)
    }
    __sr_out_of_model("marshal load of a Range of this form") unless parts.keys.sort == [:begin, :end, :excl]
    slot << (parts[:excl] ? parts[:begin]...parts[:end] : parts[:begin]..parts[:end])
  else
    __sr_out_of_model("marshal load of an instance of a class with an odd name") unless name.match?(/\A[A-Z][A-Za-z0-9_]*(?:::[A-Z][A-Za-z0-9_]*)*\z/)
    kind = __sr_marshal_kind(name)
    raise(ArgumentError, "undefined class/module #{name}") if kind == 0
    __sr_out_of_model("marshal load of an instance of this class") if kind == 1
    raise(ArgumentError, "dump format error") if kind > 2 && type == 111
    if kind == 2
      raise(TypeError, "class #{name} not a struct") if type == 83
      x = __sr_marshal_make(name, [])
      slot << x
      __sr_marshal_count(rd).times {
        k = __sr_marshal_word(rd, __sr_marshal_byte(rd))
        # CRuby は、変数の名前でない字の変数も持たせる
        __sr_out_of_model("marshal load of a value with an odd variable name") unless k.id2name.match?(/\A@[A-Za-z_][A-Za-z0-9_]*\z/)
        __sr_marshal_set(x, k, __sr_marshal_read(rd))
      }
    else
      __sr_marshal_record(rd, name, kind, slot)
    end
  end
end
# Struct（kind は 3）と Data（kind は 4）
def __sr_marshal_record(rd, name, kind, slot)
  members = __sr_marshal_members(name)
  n = __sr_marshal_count(rd)
  __sr_out_of_model("marshal load of a Struct of another size") if n != members.size
  s = kind == 3 ? __sr_marshal_make(name, []) : nil
  slot << s if kind == 3
  xs = []
  members.each_with_index { |m, i|
    k = __sr_marshal_word(rd, __sr_marshal_byte(rd))
    __sr_out_of_model("marshal load of a Struct with other members") if k != m
    v = __sr_marshal_read(rd)
    xs.push(v)
    s[i] = v if kind == 3
  }
  slot << __sr_marshal_make(name, xs) if kind == 4
end
