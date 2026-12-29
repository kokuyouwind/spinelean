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
    # M・m だけの pack は、buffer の全体を US-ASCII にする。UTF-8 と見え方が違うものは決めない
    __sr_out_of_model("pack that turns the buffer into US-ASCII") if kind == 0 && out.bytes.any? { |b| b > 126 || (b < 32 && (b < 7 || 13 < b) && b != 27) }
    buffer.replace(out.force_encoding(binary ? "BINARY" : "UTF-8"))
  end
  buffer
end
# バイト列 out の後ろに足す。値は、できた文字列のエンコーディングの種類（2 はそのまま）
def __sr_pack_onto(out, list, format)
  __sr_pack_lacks(list) unless list.is_a?(Array)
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
        raise(ArgumentError, "'#{mark.chr}' allowed only after types sSiIlLqQjJ") unless type == 0 || __sr_pack_among(type, "sSiIlLqQjJ")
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
          __sr_out_of_model("pack with a huge count") if count > (__sr_pack_among(type, "mMu") ? 100000000000000 : 1000000)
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
  raise(ArgumentError, "unknown pack directive '#{__sr_pack_directive(type)}' in '#{__sr_pack_format_shown(format)}'")
end
def __sr_pack_kind(x)
  __sr_out_of_model("pack of a value whose conversion the harness does not decide") unless __sr_pack_plain || x.nil? || x.is_a?(TrueClass) || x.is_a?(FalseClass) || x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational) || x.is_a?(Symbol) || x.is_a?(String) || x.is_a?(Array) || x.is_a?(Hash)
  x.nil? ? "nil" : x.is_a?(TrueClass) ? "true" : x.is_a?(FalseClass) ? "false" : x.class.name
end
# pack を持たない値
def __sr_pack_lacks(x)
  __sr_out_of_model("pack of a value other than an Array") if !__sr_pack_plain || x.class.name == "Class" || x.class.name == "Module"
  raise(NoMethodError, "undefined method 'pack' for #{x.nil? ? "nil" : x.is_a?(TrueClass) ? "true" : x.is_a?(FalseClass) ? "false" : "an instance of #{x.class.name}"}")
end
def __sr_pack_text(x, empty)
  return "" if x.nil? && empty
  raise(TypeError, "no implicit conversion of #{__sr_pack_kind(x)} into String") unless x.is_a?(String)
  x.b
end
def __sr_pack_shown(x)
  return x.b if x.is_a?(String)
  x.to_s.b
end
def __sr_pack_integer(x)
  return x if x.is_a?(Integer)
  return __sr_pack_huge(x) if x.is_a?(Float) && x.finite? && x.abs >= 9223372036854775808.0
  return x.to_i if x.is_a?(Float) || x.is_a?(Rational)
  raise(TypeError, "no implicit conversion of #{__sr_pack_kind(x)} into Integer")
end
# 2**63 以上の Float の整数の部分。意味論は Float から int64 を超える整数を作らないので、バイトから作る
def __sr_pack_huge(x)
  size = x.abs
  parts = Math.frexp(size)
  mantissa = (parts[0] * 9007199254740992.0).to_i
  shift = parts[1] - 53
  low = mantissa << (shift % 8)
  n = __sr_unpack_natural([0] * (shift / 8) + (0..7).map { |i| (low >> (8 * i)) & 255 })
  x < 0.0 ? -n : n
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
  # 4バイトの NaN はいつも同じビットになる。8バイトのほうは元の値の符号と下の桁が残り、意味論はそれを持たない
  __sr_out_of_model("pack of NaN") if x.nan? && size == 8
  return [0, 0, 192, 127].each_with_index { |_, i| out << [0, 0, 192, 127][little ? i : 3 - i] } if x.nan?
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
# `s.unpack(f)`・`s.unpack1(f)`（one が true）。offset は読み始める位置
def __sr_unpack_all(s, format, one, offset)
  __sr_out_of_model("unpack of a value other than a String") unless s.is_a?(String)
  raise(RangeError, "bignum too big to convert into 'long'") if offset.is_a?(Integer) && (offset < -9223372036854775808 || offset > 9223372036854775807)
  raise(TypeError, "no implicit conversion of #{__sr_pack_kind(format)} into String") unless format.is_a?(String)
  __sr_out_of_model("unpack with an offset that is not an Integer") unless offset.is_a?(Integer)
  raise(ArgumentError, "offset can't be negative") if offset < 0
  raise(ArgumentError, "offset outside of string") if offset > s.bytesize
  values = []
  at = offset
  pos = 0
  while pos < format.bytesize
    type = format.getbyte(pos)
    pos += 1
    if type == 35
      pos += 1 while pos < format.bytesize && format.getbyte(pos) != 10
    elsif type != 32 && (type < 9 || type > 13)
      endian = 0
      native = false
      while pos < format.bytesize && __sr_pack_among(format.getbyte(pos), "_!<>")
        mark = format.getbyte(pos)
        raise(ArgumentError, "'#{mark.chr}' allowed only after types sSiIlLqQjJ") unless type == 0 || __sr_pack_among(type, "sSiIlLqQjJ")
        raise(RangeError, "Can't use both '<' and '>'") if __sr_pack_among(mark, "<>") && endian != 0
        endian = mark if __sr_pack_among(mark, "<>")
        native = true if __sr_pack_among(mark, "!_")
        pos += 1
      end
      left = s.bytesize - at
      star = pos < format.bytesize && format.getbyte(pos) == 42
      count = star ? left : type == 64 && pos < format.bytesize ? 0 : 1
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
      if type == 64
        raise(ArgumentError, "@ outside of string") if count > s.bytesize
        at = count
      elsif type == 88
        raise(ArgumentError, "X outside of string") if count > at
        at -= count
      elsif type == 120
        raise(ArgumentError, "x outside of string") if count > left
        at += count
      elsif type == 37
        raise(ArgumentError, "% is not supported")
      elsif __sr_pack_among(type, "aAZbBhHmMu")
        got = type == 97 || type == 65 || type == 90 ? __sr_unpack_text(s, at, type, count, star) : type == 109 ? __sr_unpack_base64(s, at, count) : type == 77 ? __sr_unpack_quoted(s, at) : type == 117 ? __sr_unpack_lines(s, at) : __sr_unpack_digits(s, at, type, count, star)
        return got[0] if one
        values.push(got[0])
        at = got[1]
      elsif type == 119 || type == 85
        while count > 0 && at < s.bytesize
          got = type == 85 ? __sr_unpack_character(s, at) : __sr_unpack_ber(s, at)
          at = got[1]
          count = 0 if got[0].nil?
          unless got[0].nil?
            return got[0] if one
            values.push(got[0])
            count -= 1
          end
        end
      elsif __sr_pack_among(type, "Pp")
        # ポインタが 0 なら nil。ほかの値は、指す先の文字列
        count = left / 8 if type == 112 && count > left / 8
        count = left >= 8 ? 1 : 0 if type == 80
        while count > 0
          __sr_out_of_model("unpack of a pointer") unless s.byteslice(at, 8).bytes.all? { |c| c == 0 }
          return nil if one
          values.push(nil)
          at += 8
          count -= 1
        end
      else
        size = __sr_unpack_size(type, native, format)
        little = endian == 0 ? !__sr_pack_among(type, "nNgG") : endian == 60
        short = count > left / size && !star ? count - left / size : 0
        count = left / size if count > left / size
        while count > 0
          value = __sr_unpack_number(s, at, type, size, little)
          return value if one
          values.push(value)
          at += size
          count -= 1
        end
        short.times { values.push(nil) } unless one
      end
    end
  end
  one ? nil : values
end
def __sr_unpack_size(type, native, format)
  return 1 if type == 67 || type == 99
  return 2 if __sr_pack_among(type, "sSnv")
  return 4 if __sr_pack_among(type, "iINVFfeg")
  return native ? 8 : 4 if type == 108 || type == 76
  return 8 if __sr_pack_among(type, "qQjJDdEG")
  raise(ArgumentError, "unknown unpack directive '#{__sr_pack_directive(type)}' in '#{__sr_pack_format_shown(format)}'")
end
# 知らない指示の文字と、例外の文の中の書式（rb_str_quote_unprintable）
def __sr_pack_directive(type)
  type >= 32 && type <= 126 ? type.chr : "\\x" + "0123456789abcdef"[type >> 4] + "0123456789abcdef"[type & 15]
end
def __sr_pack_format_shown(format)
  return format if format.bytes.all? { |c| c >= 32 && c <= 126 }
  binary = format.ascii_only? ? (format + "\0").inspect.end_with?("x00\"") : format.encoding == Encoding::BINARY
  plain = !binary && format.valid_encoding? && format.each_char.all? { |c| c.ascii_only? ? c.ord >= 32 && c.ord <= 126 : c.inspect == "\"" + c + "\"" }
  return format if plain
  digits = "0123456789ABCDEF"
  binary ? format.bytes.map { |c| __sr_pack_escaped(c, "\\x" + digits[c >> 4] + digits[c & 15]) }.join : format.each_char.map { |c| __sr_pack_char_shown(c, digits) }.join
end
def __sr_pack_char_shown(c, digits)
  return c.bytes.map { |b| "\\x" + digits[b >> 4] + digits[b & 15] }.join unless c.valid_encoding?
  n = c.ord
  __sr_out_of_model("unpack with an unknown directive in a format with a character beyond U+FFFF") if n > 65535
  __sr_pack_escaped(n, "\\u" + digits[n >> 12] + digits[(n >> 8) & 15] + digits[(n >> 4) & 15] + digits[n & 15])
end
def __sr_pack_escaped(n, other)
  return n.chr if n >= 32 && n <= 126
  return "\\c?" if n == 127
  return "\\0" if n == 0
  return "\\" + "abtnvfr"[n - 7] if n >= 7 && n <= 13
  n == 27 ? "\\e" : other
end
def __sr_unpack_bytes(s, at, size)
  size == 0 ? "".b : s.b.byteslice(at, size)
end
def __sr_unpack_text(s, at, type, count, star)
  left = s.bytesize - at
  count = left if count > left
  size = count
  if type == 65
    size -= 1 while size > 0 && (s.getbyte(at + size - 1) == 32 || s.getbyte(at + size - 1) == 0)
  elsif type == 90
    size = 0
    size += 1 while size < count && s.getbyte(at + size) != 0
    count = size < left ? size + 1 : size if star
  end
  [__sr_unpack_bytes(s, at, size), at + count]
end
def __sr_unpack_digits(s, at, type, count, star)
  hex = type == 72 || type == 104
  per = hex ? 2 : 8
  left = s.bytesize - at
  count = left * per if star || count > left * per
  high = type == 72 || type == 66
  used = (count + per - 1) / per
  parts = s.byteslice(at, used).to_s.bytes.map do |c|
    if hex
      high ? "0123456789abcdef"[c >> 4] + "0123456789abcdef"[c & 15] : "0123456789abcdef"[c & 15] + "0123456789abcdef"[c >> 4]
    else
      (0..7).map { |i| ((c >> (high ? 7 - i : i)) & 1) == 1 ? "1" : "0" }.join
    end
  end
  [count == 0 ? "" : parts.join.byteslice(0, count), at + used]
end
def __sr_unpack_joined(codes)
  out = "".b
  codes.each { |c| out << (c & 255) }
  out
end
def __sr_unpack_digit(code)
  return -1 if code.nil?
  return code - 65 if code >= 65 && code <= 90
  return code - 71 if code >= 97 && code <= 122
  return code + 4 if code >= 48 && code <= 57
  code == 43 ? 62 : code == 47 ? 63 : -1
end
def __sr_unpack_base64(s, at, count)
  return __sr_unpack_strict(s, at) if count == 0
  digits = []
  out = []
  stop = false
  while !stop && at < s.bytesize
    code = s.getbyte(at)
    at += 1
    digit = __sr_unpack_digit(code)
    # 組の3つ目からは、`=` で終わる
    if code == 61 && digits.size > 1
      stop = true
      at -= 1
    end
    digits.push(digit) if digit >= 0
    if digits.size == 4
      out.push((digits[0] << 2) | (digits[1] >> 4), (digits[1] << 4) | (digits[2] >> 2), (digits[2] << 6) | digits[3])
      digits = []
    end
  end
  out.push((digits[0] << 2) | (digits[1] >> 4)) if digits.size > 1
  out.push((digits[1] << 4) | (digits[2] >> 2)) if digits.size > 2
  [__sr_unpack_joined(out), at]
end
def __sr_unpack_strict(s, at)
  out = []
  size = s.bytesize - at
  raise(ArgumentError, "invalid base64") if size % 4 != 0
  last = size / 4 - 1
  used = s.bytesize
  (0..last).each do |i|
    a = __sr_unpack_digit(s.getbyte(at + 4 * i))
    b = __sr_unpack_digit(s.getbyte(at + 4 * i + 1))
    c = __sr_unpack_digit(s.getbyte(at + 4 * i + 2))
    d = __sr_unpack_digit(s.getbyte(at + 4 * i + 3))
    ending = i == last && s.getbyte(at + 4 * i + 3) == 61
    raise(ArgumentError, "invalid base64") if a < 0 || b < 0 || (d < 0 && !ending) || (c < 0 && !(ending && s.getbyte(at + 4 * i + 2) == 61))
    out.push((a << 2) | (b >> 4))
    raise(ArgumentError, "invalid base64") if (c < 0 && (b & 15) != 0) || (c >= 0 && d < 0 && (c & 3) != 0)
    out.push((b << 4) | (c >> 2)) if c >= 0
    out.push((c << 6) | d) if d >= 0
    # 終わりの `=` は読まない
    used -= c < 0 ? 2 : 1 if d < 0
  end
  [__sr_unpack_joined(out), used]
end
def __sr_unpack_hex(code)
  return -1 if code.nil?
  return code - 48 if code >= 48 && code <= 57
  return code - 55 if code >= 65 && code <= 70
  code >= 97 && code <= 102 ? code - 87 : -1
end
def __sr_unpack_quoted(s, at)
  out = []
  kept = at
  stop = false
  while !stop && at < s.bytesize
    if s.getbyte(at) == 61
      at += 1
      if at == s.bytesize
        stop = true
      else
        at += 1 if at + 1 < s.bytesize && s.getbyte(at) == 13 && s.getbyte(at + 1) == 10
        if s.getbyte(at) != 10
          a = __sr_unpack_hex(s.getbyte(at))
          b = a < 0 ? -1 : __sr_unpack_hex(s.getbyte(at + 1))
          at += 1 unless a < 0
          stop = b < 0
          out.push((a << 4) | b) unless stop
        end
      end
    else
      out.push(s.getbyte(at))
    end
    unless stop
      at += 1
      kept = at
    end
  end
  # CRuby は、途中でやめたときの残りに ASCII でないバイトがあっても、ASCII だけの文字列という印をつける
  __sr_out_of_model("unpack(\"M\") of broken bytes") if kept < s.bytesize && out.all? { |c| c < 128 } && !s.byteslice(kept, s.bytesize - kept).b.ascii_only?
  [__sr_unpack_joined(out + (kept < s.bytesize ? s.byteslice(kept, s.bytesize - kept).bytes : [])), at]
end
def __sr_unpack_sixth(s, at)
  code = at < s.bytesize ? s.getbyte(at) : 0
  code >= 32 && code < 97 ? (code - 32) & 63 : -1
end
def __sr_unpack_lines(s, at)
  most = (s.bytesize - at) * 3 / 4
  out = []
  while at < s.bytesize && s.getbyte(at) > 32 && s.getbyte(at) < 97
    size = (s.getbyte(at) - 32) & 63
    at += 1
    size = most - out.size if out.size + size > most
    while size > 0
      sixths = [0, 0, 0, 0]
      4.times do |i|
        n = __sr_unpack_sixth(s, at)
        sixths[i] = n < 0 ? 0 : n
        at += 1 unless n < 0
      end
      part = [(sixths[0] << 2) | (sixths[1] >> 4), (sixths[1] << 4) | (sixths[2] >> 2), (sixths[2] << 6) | sixths[3]]
      part.take(size).each { |c| out.push(c) }
      size -= 3
    end
    at += 1 if at < s.bytesize && s.getbyte(at) != 13 && s.getbyte(at) != 10
    at += 1 if at < s.bytesize && s.getbyte(at) == 13
    at += 1 if at < s.bytesize && s.getbyte(at) == 10
  end
  [__sr_unpack_joined(out), at]
end
def __sr_unpack_character(s, at)
  n = s.getbyte(at)
  return [n, at + 1] if n < 128
  raise(ArgumentError, "malformed UTF-8 character") if n < 192 || n > 253
  size = n < 224 ? 2 : n < 240 ? 3 : n < 248 ? 4 : n < 252 ? 5 : 6
  left = s.bytesize - at
  raise(ArgumentError, "malformed UTF-8 character (expected #{size} bytes, given #{left} bytes)") if size > left
  n = n & (127 >> size)
  (1...size).each do |i|
    c = s.getbyte(at + i)
    raise(ArgumentError, "malformed UTF-8 character") if c < 128 || c > 191
    n = (n << 6) | (c & 63)
  end
  raise(ArgumentError, "redundant UTF-8 sequence") if n < [0, 0, 128, 2048, 65536, 2097152, 67108864][size]
  [n, at + size]
end
# 7ビットずつの整数。終わりのバイトがなければ nil
def __sr_unpack_ber(s, at)
  sevens = []
  code = 128
  while code > 127 && at < s.bytesize
    code = s.getbyte(at)
    at += 1
    sevens.push(code & 127)
  end
  return [nil, at] if code > 127
  # 下の桁から8ビットずつにする
  bytes = []
  held = 0
  bits = 0
  sevens.reverse.each do |x|
    held |= x << bits
    bits += 7
    if bits > 7
      bytes.push(held & 255)
      held = held >> 8
      bits -= 8
    end
  end
  bytes.push(held)
  [__sr_unpack_natural(bytes), at]
end
# 下の桁から並べたバイトの整数。int64 を超えうるものは、意味論の Marshal に読ませる（harness/ast.rb の __sr_marshal_unleaf）
def __sr_unpack_natural(bytes)
  bytes.pop while bytes.size > 1 && bytes[bytes.size - 1] == 0
  if bytes.size < 8
    n = 0
    bytes.reverse.each { |b| n = n * 256 + b }
    n
  else
    bytes.push(0) if bytes.size.odd?
    __sr_out_of_model("unpack of a huge Integer") if bytes.size > 240
    __sr_marshal_unleaf("\x04\bl+".b + __sr_unpack_joined([bytes.size / 2 + 5] + bytes))
  end
end
def __sr_unpack_number(s, at, type, size, little)
  codes = (0...size).map { |i| s.getbyte(little ? at + i : at + size - 1 - i) }
  top = codes[size - 1]
  return __sr_unpack_float_of(codes, top, size) if __sr_pack_among(type, "eEfFdDgG")
  return __sr_unpack_natural(codes) if top < 128 || !__sr_pack_among(type, "csilqj")
  n = top - 256
  codes.pop
  codes.reverse.each { |b| n = n * 256 + b }
  n
end
def __sr_unpack_float_of(codes, top, size)
  n = top & 127
  codes.pop
  codes.reverse.each { |b| n = n * 256 + b }
  size == 8 ? __sr_unpack_float(top >= 128, n >> 52, n & 4503599627370495, 2047, 1075, 4503599627370496) : __sr_unpack_float(top >= 128, n >> 23, n & 8388607, 255, 150, 8388608)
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
