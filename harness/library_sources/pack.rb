# `Array#pack` を、spinelean の Ruby で書いたもの（CRuby 4.0.4 の pack.c の順のとおり。docs/decisions/2026-12-24-array-pack.md）。
# PackPass（harness/source_rewrite_pack.rb）が、`x.pack(f)` を `__sr_pack(x, f)` にし、使う定義だけをファイルの先頭に置く。1行に1つの文だけを書く。
# ポインタ（p・P）と、NaN を pack したときの符号と下の桁、変換を自分で定義した値は決めずに、意味論の対象外にする。
def __sr_pack(list, format)
  out = "".b
  __sr_pack_onto(out, list, format) == 2 ? out : out.force_encoding("UTF-8")
end
# `x.pack(f, buffer: b)`。b の後ろに足し、b を返す。途中で例外になっても、そこまでの分は b に残る
def __sr_pack_buffer(list, format, buffer)
  return __sr_pack(list, format) if buffer.nil?
  raise(TypeError, "buffer must be String, not #{buffer.class}") unless buffer.is_a?(String)
  buffer << ""
  # CRuby は buffer に直に足すので、要素に buffer 自身があると、途中まで足したものを読む
  __sr_out_of_model("pack of the buffer itself") if list.is_a?(Array) && list.any? { |x| x.equal?(buffer) }
  out = buffer.b
  kind = 2
  begin
    kind = __sr_pack_onto(out, list, format)
  ensure
    # 意味論は ASCII だけの文字列の encoding を答えないので（UTF-8 か US-ASCII か決まらない）、バイト列かどうかは "\0" の表示で見分ける
    binary = kind == 2 && (buffer.ascii_only? ? (buffer + "\0").inspect.end_with?("x00\"") : buffer.encoding == Encoding::BINARY)
    __sr_out_of_model("pack of non-ASCII bytes into an ASCII-only buffer") if kind == 2 && !binary && buffer.ascii_only? && !out.ascii_only?
    buffer.replace(out.force_encoding(binary ? "BINARY" : "UTF-8"))
  end
  buffer
end
# バイト列 out の後ろに足す。値は、できた文字列のエンコーディングの種類（2 はそのまま）
def __sr_pack_onto(out, list, format)
  __sr_out_of_model("pack of a value other than an Array") unless list.is_a?(Array)
  raise(TypeError, "no implicit conversion of #{__sr_pack_kind(format)} into String") unless format.is_a?(String)
  utf8 = 0
  at = 0
  pos = 0
  while pos < format.bytesize
    type = format.getbyte(pos)
    pos += 1
    if type == 35
      pos += 1 while pos < format.bytesize && format.getbyte(pos) != 10
    elsif type != 32 && (type < 9 || type > 13)
      little = 0
      native = false
      while pos < format.bytesize && __sr_pack_among(format.getbyte(pos), "_!<>")
        mark = format.getbyte(pos)
        raise(ArgumentError, "'#{mark.chr}' allowed only after types sSiIlLqQjJ") unless __sr_pack_among(type, "sSiIlLqQjJ")
        raise(RangeError, "Can't use both '<' and '>'") if __sr_pack_among(mark, "<>") && little != 0
        little = mark if __sr_pack_among(mark, "<>")
        native = true if __sr_pack_among(mark, "!_")
        pos += 1
      end
      star = pos < format.bytesize && format.getbyte(pos) == 42
      count = 1
      if star
        pos += 1
        count = __sr_pack_among(type, "@Xxu") ? 0 : __sr_pack_among(type, "PMm") ? 1 : list.size - at
      elsif pos < format.bytesize && format.getbyte(pos) >= 48 && format.getbyte(pos) <= 57
        count = 0
        while pos < format.bytesize && format.getbyte(pos) >= 48 && format.getbyte(pos) <= 57
          count = count * 10 + format.getbyte(pos) - 48
          __sr_out_of_model("pack with a huge count") if count > 1000000
          pos += 1
        end
      end
      if type == 85
        utf8 = 1 if utf8 == 0
      elsif type != 109 && type != 77 && type != 117
        utf8 = 2
      end
      if __sr_pack_among(type, "AaZBbHh")
        raise(ArgumentError, "too few arguments") if at >= list.size
        text = __sr_pack_text(list[at], true)
        at += 1
        if type == 65 || type == 97 || type == 90
          __sr_pack_padded(out, text, type, count, star)
        else
          __sr_pack_digits(out, text, type, star ? text.bytesize : count)
        end
      elsif type == 109 || type == 117
        raise(ArgumentError, "too few arguments") if at >= list.size
        text = __sr_pack_text(list[at], false)
        at += 1
        __sr_pack_lines(out, text.bytes, type, count)
      elsif type == 77
        raise(ArgumentError, "too few arguments") if at >= list.size
        __sr_pack_quoted(out, __sr_pack_shown(list[at]).bytes, count <= 1 ? 72 : count)
        at += 1
      elsif type == 120
        out << "\0".b * count
      elsif type == 88
        raise(ArgumentError, "X outside of string") if out.bytesize < count
        out.replace(out.byteslice(0, out.bytesize - count))
      elsif type == 64
        if count > out.bytesize
          out << "\0".b * (count - out.bytesize)
        else
          out.replace(out.byteslice(0, count))
        end
      elsif type == 37
        raise(ArgumentError, "% is not supported")
      elsif __sr_pack_among(type, "Pp")
        __sr_out_of_model("pack of a pointer")
      else
        size = __sr_pack_size(type, native, format)
        little = type == 78 || type == 110 || type == 71 || type == 103 ? 62 : 60 if little == 0
        while count > 0
          raise(ArgumentError, "too few arguments") if at >= list.size
          x = list[at]
          at += 1
          count -= 1
          if type == 85
            __sr_pack_character(out, __sr_pack_integer(x))
          elsif type == 119
            __sr_pack_ber(out, __sr_pack_integer(x))
          elsif __sr_pack_among(type, "DdFfEeGg")
            __sr_pack_float_bytes(out, __sr_pack_float(x), size, little == 60)
          else
            __sr_pack_bytes(out, __sr_pack_integer(x), size, little == 60)
          end
        end
      end
    end
  end
  utf8
end
# 配列の include? でなく、1文字ずつ調べる（配列を作ると、くり返し呼ぶプログラムで意味論の評価器が遅くなる）
def __sr_pack_among(code, names)
  i = 0
  while i < names.bytesize
    return true if names.getbyte(i) == code
    i += 1
  end
  false
end
def __sr_pack_size(type, native, format)
  return 1 if type == 67 || type == 99
  return 2 if type == 115 || type == 83 || type == 110 || type == 118
  return 4 if type == 105 || type == 73 || type == 78 || type == 86 || type == 70 || type == 102 || type == 101 || type == 103
  return native ? 8 : 4 if type == 108 || type == 76
  return 8 if __sr_pack_among(type, "qQjJDdEG")
  return 0 if type == 85 || type == 119
  __sr_out_of_model("pack with an unknown directive that is not printable") unless format.bytes.all? { |c| c >= 32 && c <= 126 && c != 34 && c != 92 }
  raise(ArgumentError, "unknown pack directive '#{type.chr}' in '#{format}'")
end
def __sr_pack_kind(x)
  __sr_out_of_model("pack of a value whose conversion the harness does not decide") unless x.nil? || x.is_a?(TrueClass) || x.is_a?(FalseClass) || x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational) || x.is_a?(Symbol) || x.is_a?(String) || x.is_a?(Array) || x.is_a?(Hash)
  x.nil? ? "nil" : x.is_a?(TrueClass) ? "true" : x.is_a?(FalseClass) ? "false" : x.class.name
end
def __sr_pack_text(x, empty)
  return "" if x.nil? && empty
  raise(TypeError, "no implicit conversion of #{__sr_pack_kind(x)} into String") unless x.is_a?(String)
  x.b
end
def __sr_pack_shown(x)
  return x.b if x.is_a?(String)
  __sr_out_of_model("pack(\"M\") of a value whose to_s the harness does not decide") unless x.nil? || x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Symbol)
  x.to_s.b
end
def __sr_pack_integer(x)
  return x if x.is_a?(Integer)
  return __sr_pack_whole(x) if x.is_a?(Float) && x.finite? && (x >= 9223372036854775808.0 || x < -9223372036854775808.0)
  return x.to_i if x.is_a?(Float) || x.is_a?(Rational)
  raise(TypeError, "no implicit conversion of #{__sr_pack_kind(x)} into Integer")
end
def __sr_pack_float(x)
  return x if x.is_a?(Float)
  return x.to_f if x.is_a?(Integer) || x.is_a?(Rational)
  raise(TypeError, "can't convert #{__sr_pack_kind(x)} into Float")
end
def __sr_pack_bytes(out, n, size, little)
  size.times { |i| out << ((n >> (little ? 8 * i : 8 * (size - 1 - i))) & 255) }
end
def __sr_pack_character(out, n)
  raise(RangeError, "bignum too big to convert into 'long'") if n < -9223372036854775808 || n > 9223372036854775807
  raise(RangeError, "pack(U): value out of range") if n < 0 || n > 2147483647
  if n < 128
    out << n
  else
    more = n < 2048 ? 1 : n < 65536 ? 2 : n < 2097152 ? 3 : n < 67108864 ? 4 : 5
    out << (((65280 >> (more + 1)) & 255) | (n >> (6 * more)))
    more.times { |i| out << (128 | ((n >> (6 * (more - 1 - i))) & 63)) }
  end
end
def __sr_pack_ber(out, n)
  raise(ArgumentError, "can't compress negative numbers") if n < 0
  codes = [n & 127]
  n = n >> 7
  while n > 0
    codes << ((n & 127) | 128)
    n = n >> 7
  end
  codes.reverse.each { |c| out << c }
end
def __sr_pack_float_bytes(out, x, size, little)
  __sr_out_of_model("pack of NaN") if x.nan?
  below = x < 0.0 || (x == 0.0 && 1.0 / x < 0.0)
  bits = size == 8 ? __sr_pack_double(x.abs) : __sr_pack_single(x.abs)
  size.times do |i|
    byte = (bits >> (little ? 8 * i : 8 * (size - 1 - i))) & 255
    byte |= 128 if below && i == (little ? size - 1 : 0)
    out << byte
  end
end
def __sr_pack_double(size)
  return 0 if size == 0.0
  return 9218868437227405312 if size.infinite?
  parts = Math.frexp(size)
  mantissa = (parts[0] * 9007199254740992.0).to_i
  power = parts[1] + 1022
  power <= 0 ? mantissa >> (1 - power) : ((power - 1) << 52) + mantissa
end
def __sr_pack_single(size)
  return 0 if size == 0.0
  return 2139095040 if size.infinite?
  parts = Math.frexp(size)
  mantissa = (parts[0] * 9007199254740992.0).to_i
  power = parts[1] + 126
  shift = power <= 0 ? 30 - power : 29
  short = mantissa >> shift
  left = mantissa - (short << shift)
  half = 1 << (shift - 1)
  short += 1 if left > half || (left == half && short.odd?)
  bits = power <= 0 ? short : ((power - 1) << 23) + short
  bits > 2139095040 ? 2139095040 : bits
end
def __sr_pack_padded(out, text, type, count, star)
  count = text.bytesize if star
  if text.bytesize >= count
    out << text.byteslice(0, count)
    out << 0 if star && type == 90
  else
    out << text
    out << (type == 65 ? " ".b : "\0".b) * (count - text.bytesize)
  end
end
def __sr_pack_digits(out, text, type, count)
  codes = text.bytes
  hex = type == 72 || type == 104
  per = hex ? 2 : 8
  bits = hex ? 4 : 1
  high = type == 72 || type == 66
  extra = count <= codes.size ? 0 : hex ? (count + 1) / 2 - (codes.size + 1) / 2 : (count - codes.size + 1) / 2
  codes = codes.take(count)
  codes.each_slice(per) do |part|
    byte = 0
    part.each_with_index do |c, i|
      digit = hex && ((c >= 65 && c <= 90) || (c >= 97 && c <= 122)) ? ((c & 15) + 9) & 15 : c & (hex ? 15 : 1)
      byte |= digit << (bits * (high ? per - 1 - i : i))
    end
    out << byte
  end
  out << "\0".b * extra
end
def __sr_pack_lines(out, codes, type, count)
  return __sr_pack_coded(out, codes, 109) if count == 0 && type == 109
  width = count <= 2 ? 45 : count > 63 && type == 117 ? 63 : count / 3 * 3
  codes.each_slice(width) do |part|
    out << (32 + part.size) if type == 117
    __sr_pack_coded(out, part, type)
    out << 10
  end
end
def __sr_pack_coded(out, codes, type)
  table = type == 117 ? "`!\"\#$%&'()*+,-./0123456789:;<=>?@ABCDEFGHIJKLMNOPQRSTUVWXYZ[\\]^_" : "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/"
  digits = table.bytes
  fill = type == 117 ? 96 : 61
  codes.each_slice(3) do |part|
    a = part[0]
    b = part.size > 1 ? part[1] : 0
    c = part.size > 2 ? part[2] : 0
    out << digits[a >> 2]
    out << digits[((a & 3) << 4) | (b >> 4)]
    out << (part.size > 1 ? digits[((b & 15) << 2) | (c >> 6)] : fill)
    out << (part.size > 2 ? digits[c & 63] : fill)
  end
end
def __sr_pack_quoted(out, codes, width)
  line = 0
  before = -1
  codes.each_with_index do |c, i|
    if c > 126 || (c < 32 && c != 10 && c != 9) || c == 61
      out << 61
      out << "0123456789ABCDEF".getbyte(c >> 4)
      out << "0123456789ABCDEF".getbyte(c & 15)
      line += 3
      before = -1
    elsif c == 10
      if before == 32 || before == 9
        out << 61
        out << 10
      end
      out << 10
      line = 0
      before = 10
    else
      out << c
      line += 1
      before = c
    end
    if line > width
      out << 61
      out << 10
      line = 0
      before = 10
    end
  end
  if line > 0
    out << 61
    out << 10
  end
end
# `s.unpack(f)`・`s.unpack1(f)`（one が true）。f は、8バイトの整数と Float だけの書式（ほかは意味論が持つ）
def __sr_unpack(s, format, one)
  __sr_out_of_model("unpack of a value other than a String") unless s.is_a?(String)
  values = []
  at = 0
  pos = 0
  while pos < format.bytesize
    type = format.getbyte(pos)
    pos += 1
    little = type != 71 && type != 103
    if pos < format.bytesize && __sr_pack_among(format.getbyte(pos), "<>")
      little = format.getbyte(pos) == 60
      pos += 1
    end
    size = __sr_pack_among(type, "eFfg") ? 4 : 8
    star = pos < format.bytesize && format.getbyte(pos) == 42
    count = star ? (s.bytesize - at) / size : 1
    if star
      pos += 1
    elsif pos < format.bytesize && format.getbyte(pos) >= 48 && format.getbyte(pos) <= 57
      count = 0
      while pos < format.bytesize && format.getbyte(pos) >= 48 && format.getbyte(pos) <= 57
        count = count * 10 + format.getbyte(pos) - 48
        __sr_out_of_model("unpack with a huge count") if count > 1000000
        pos += 1
      end
    end
    while count > 0
      count -= 1
      if s.bytesize - at < size
        values << nil unless one
      else
        value = __sr_unpack_number(s, at, type, size, little)
        return value if one
        values << value
        at += size
      end
    end
  end
  one ? nil : values
end
# 64 ビットに収まらない Float の整数の値（`to_i` は、Spinel では RangeError）
def __sr_pack_whole(x)
  parts = Math.frexp(x)
  __sr_exact_shift((parts[0] * 9007199254740992.0).to_i, parts[1] - 53)
end
def __sr_exact_shift(n, k) = n << k
def __sr_unpack_number(s, at, type, size, little)
  top = s.getbyte(little ? at + size - 1 : at)
  n = __sr_pack_among(type, "QJqj") ? (top >= 128 ? top - 256 : top) : top & 127
  (size - 1).times { |i| n = n * 256 + s.getbyte(little ? at + size - 2 - i : at + 1 + i) }
  if __sr_pack_among(type, "QJ") && n < 0 then n + __sr_exact_shift(1, 64)
  elsif __sr_pack_among(type, "QJqj") then n
  elsif size == 8 then __sr_unpack_float(top >= 128, n >> 52, n & 4503599627370495, 2047, 1075, 4503599627370496)
  else __sr_unpack_float(top >= 128, n >> 23, n & 8388607, 255, 150, 8388608)
  end
end
def __sr_unpack_float(below, power, digits, top, bias, one)
  return Float::NAN if power == top && digits > 0
  size = 0.0
  if power == top
    size = Float::INFINITY
  else
    mantissa = power == 0 ? digits.to_f : (digits + one).to_f
    exponent = power == 0 ? 1 - bias : power - bias
    size = Math.ldexp(mantissa, exponent)
  end
  below ? -size : size
end
