# `format`・`sprintf`・`printf`・`String#%` を、spinelean の Ruby で書いたもの（CRuby 4.0.4 の sprintf.c と missing/dtoa.c の順のとおり。
# docs/decisions/2026-12-25-format-directives.md）。FormatPass（harness/source_rewrite_format.rb）が、`format(f, x)` を `__sr_format(f, [x])` にし、
# 使う定義だけをファイルの先頭に置く。1行に1つの文だけを書く。
# st は [引数の配列, posarg, nextarg]。posarg は sprintf.c と同じで、正なら番号のない引数を読んだ、-1 は `1$`、-2 は `<name>` を読んだ
def __sr_format(format, args)
  raise(TypeError, "no implicit conversion of #{__sr_format_kind(format)} into String") unless format.is_a?(String)
  cs = format.chars
  st = [args, 0, 1]
  # 引数の to_s が書式を書き換えても、はじめの文面で読む
  format = "#{format}"
  out = ""
  i = 0
  while i < cs.size
    t = i
    t += 1 while t < cs.size && cs[t] != "%"
    raise(ArgumentError, "incomplete format specifier; use %% (double %) instead") if t + 1 == cs.size
    out += format[i, t - i]
    i = t
    if t < cs.size
      made, i = __sr_format_one(cs, t + 1, st, format)
      out += made
    end
  end
  out
end
# 書式も含めた引数の配列を渡す形（`format(*xs)`）
def __sr_format_all(xs)
  raise(ArgumentError, "too few arguments") if xs.empty?
  __sr_format(xs[0], xs.drop(1))
end
# `%` の後ろの i から指示子を1つ読み、[作った文字列, 次の位置] を返す
def __sr_format_one(cs, i, st, format)
  sharp = false
  minus = false
  plus = false
  zero = false
  space = false
  width = nil
  prec = nil
  dotted = false
  given = false
  value = nil
  name = nil
  while true
    c = i < cs.size ? cs[i] : ""
    if c == "#" || c == "-" || c == "+" || c == "0" || c == " "
      raise(ArgumentError, "flag after width") unless width.nil?
      raise(ArgumentError, "flag after precision") if dotted
      sharp = true if c == "#"
      minus = true if c == "-"
      plus = true if c == "+"
      zero = true if c == "0"
      space = true if c == " "
      i += 1
    elsif c >= "1" && c <= "9"
      n, i = __sr_format_digits(cs, i, "width")
      if cs[i] == "$"
        raise(ArgumentError, "value given twice - #{n}$") if given
        value = __sr_format_numbered(st, n)
        given = true
        i += 1
      else
        raise(ArgumentError, "width given twice") unless width.nil?
        raise(ArgumentError, "width after precision") if dotted
        width = n
      end
    elsif c == "<" || c == "{"
      t = i
      t += 1 while t < cs.size && cs[t] != (c == "<" ? ">" : "}")
      raise(ArgumentError, "malformed name - unmatched parenthesis") if t >= cs.size
      text = format[i, t - i + 1]
      raise(ArgumentError, "named#{text} after <#{name}>") unless name.nil?
      raise(ArgumentError, "named#{text} after unnumbered(#{st[1]})") if st[1] > 0
      raise(ArgumentError, "named#{text} after numbered") if st[1] == -1
      st[1] = -2
      raise(ArgumentError, "one hash required") if st[0].size != 1 || !st[0][0].is_a?(Hash)
      name = format[i + 1, t - i - 1]
      value = __sr_format_named(st[0][0], name.to_sym, text)
      given = true
      i = t + 1
      return [__sr_format_pad("#{value}", minus, width, prec), i] if c == "{"
    elsif c == "*"
      raise(ArgumentError, "width given twice") unless width.nil?
      raise(ArgumentError, "width after precision") if dotted
      width, i = __sr_format_star(st, cs, i, "width")
      minus = true if width < 0
      width = -width if width < 0
    elsif c == "."
      raise(ArgumentError, "precision given twice") if dotted
      dotted = true
      i += 1
      if i < cs.size && cs[i] == "*"
        prec, i = __sr_format_star(st, cs, i, "prec")
        prec = nil if prec < 0
      else
        prec, i = __sr_format_digits(cs, i, "precision")
      end
    elsif c == "%"
      raise(ArgumentError, "invalid format character - %") if sharp || minus || plus || zero || space || dotted || !width.nil?
      return ["%", i + 1]
    elsif %w[c s p d i u o x X b B f e E g G a A].include?(c)
      __sr_out_of_model("format with a huge width or precision") if !width.nil? && width > 100000 || !prec.nil? && prec > 100000
      value = __sr_format_next(st) unless given
      if c == "s"
        made = __sr_format_pad("#{value}", minus, width, prec)
      elsif c == "p"
        made = __sr_format_pad(value.inspect, minus, width, prec)
      elsif c == "c"
        made = __sr_format_char(value, format)
        # 正しくない3バイトの文字も、幅では1文字と数える
        blank = width.nil? ? 0 : width - (made == "" ? 0 : 1)
        blank = blank > 0 ? " " * blank : ""
        made = minus ? made + blank : blank + made
      elsif %w[d i u o x X b B].include?(c)
        made = __sr_format_int(c, __sr_format_integer(value), [sharp, minus, plus, zero, space], width, prec)
      elsif c == "f" && (value.is_a?(Integer) || value.is_a?(Rational))
        made = __sr_format_exact(value, [sharp, minus, plus, zero, space], width, prec.nil? ? 6 : prec)
      else
        made = __sr_format_float(c, value.is_a?(Float) ? value : Float(value), [sharp, minus, plus, zero, space], width, prec)
      end
      return [made, i + 1]
    else
      raise(ArgumentError, c >= " " && c <= "~" ? "malformed format string - %#{c}" : "malformed format string")
    end
  end
end
def __sr_format_kind(value)
  value.nil? ? "nil" : value.is_a?(TrueClass) ? "true" : value.is_a?(FalseClass) ? "false" : value.class.to_s
end
# 10進の数字を読み、[値, 次の位置] を返す。what は大きすぎるときの文の言葉
def __sr_format_digits(cs, i, what)
  n = 0
  while i < cs.size && cs[i] >= "0" && cs[i] <= "9"
    n = n * 10 + cs[i].to_i
    raise(ArgumentError, "#{what} too big") if n > 2147483647
    i += 1
  end
  raise(ArgumentError, "malformed format string - %*[0-9]") if i >= cs.size
  [n, i]
end
# 番号のない、次の引数
def __sr_format_next(st)
  raise(ArgumentError, "unnumbered(#{st[2]}) mixed with numbered") if st[1] == -1
  raise(ArgumentError, "unnumbered(#{st[2]}) mixed with named") if st[1] == -2
  st[1] = st[2]
  st[2] += 1
  raise(ArgumentError, "too few arguments") if st[1] > st[0].size
  st[0][st[1] - 1]
end
# `n$` の引数
def __sr_format_numbered(st, n)
  raise(ArgumentError, "numbered(#{n}) after unnumbered(#{st[1]})") if st[1] > 0
  raise(ArgumentError, "numbered(#{n}) after named") if st[1] == -2
  raise(ArgumentError, "invalid index - #{n}$") if n < 1
  st[1] = -1
  raise(ArgumentError, "too few arguments") if n > st[0].size
  st[0][n - 1]
end
def __sr_format_named(h, key, text)
  value = h[key]
  raise(KeyError, "key#{text} not found") if value.nil? && !h.key?(key)
  value
end
# i の `*` か `*n$` を読み、[値, 次の位置] を返す
def __sr_format_star(st, cs, i, what)
  n, t = __sr_format_digits(cs, i + 1, what)
  return [__sr_format_narrow(__sr_format_numbered(st, n)), t + 1] if cs[t] == "$"
  [__sr_format_narrow(__sr_format_next(st)), i + 1]
end
# C の int にする（NUM2INT）
def __sr_format_narrow(value)
  raise(TypeError, "no implicit conversion from nil to integer") if value.nil?
  if value.is_a?(Float)
    raise(RangeError, "float #{__sr_format_float("g", value, [false, false, false, false, false], nil, 10)} out of range of integer") unless value < 9223372036854775808.0 && value > -9223372036854775809.0
    value = value.to_i
  end
  __sr_out_of_model("format with an object as an int") unless value.is_a?(Integer) || value.is_a?(TrueClass) || value.is_a?(FalseClass) || value.is_a?(Symbol) || value.is_a?(String) || value.is_a?(Array) || value.is_a?(Hash)
  raise(TypeError, "no implicit conversion of #{__sr_format_kind(value)} into Integer") unless value.is_a?(Integer)
  raise(RangeError, "bignum too big to convert into 'long'") if value.bit_length > 63
  raise(RangeError, "integer #{value} too #{value < 0 ? "small" : "big"} to convert to 'int'") if value > 2147483647 || value < -2147483648
  value
end
# `%d`・`%x` などに渡した値の整数
def __sr_format_integer(value)
  return value if value.is_a?(Integer)
  value.is_a?(Float) ? value.to_i : Integer(value)
end
# `%c` の1文字
def __sr_format_char(value, format)
  return value[0, 1].to_s if value.is_a?(String)
  n = __sr_format_narrow(value)
  raise(ArgumentError, "invalid character") if n < 0 || n > 1114111
  # バイト列の書式に足すと、文字でなくバイトになる
  __sr_out_of_model("format %c with a byte String") if n >= 128 && (format + "\0").inspect.end_with?("x00\"")
  # サロゲートの番号は、CRuby は UTF-8 として正しくない3バイトにする
  return (237.chr + (n / 64 % 64 + 128).chr + (n % 64 + 128).chr).force_encoding("UTF-8") if n >= 55296 && n <= 57343
  n < 128 ? "\u0000\u0001\u0002\u0003\u0004\u0005\u0006\u0007\u0008\u0009\u000A\u000B\u000C\u000D\u000E\u000F\u0010\u0011\u0012\u0013\u0014\u0015\u0016\u0017\u0018\u0019\u001A\u001B\u001C\u001D\u001E\u001F\u0020\u0021\u0022\u0023\u0024\u0025\u0026\u0027\u0028\u0029\u002A\u002B\u002C\u002D\u002E\u002F\u0030\u0031\u0032\u0033\u0034\u0035\u0036\u0037\u0038\u0039\u003A\u003B\u003C\u003D\u003E\u003F\u0040\u0041\u0042\u0043\u0044\u0045\u0046\u0047\u0048\u0049\u004A\u004B\u004C\u004D\u004E\u004F\u0050\u0051\u0052\u0053\u0054\u0055\u0056\u0057\u0058\u0059\u005A\u005B\u005C\u005D\u005E\u005F\u0060\u0061\u0062\u0063\u0064\u0065\u0066\u0067\u0068\u0069\u006A\u006B\u006C\u006D\u006E\u006F\u0070\u0071\u0072\u0073\u0074\u0075\u0076\u0077\u0078\u0079\u007A\u007B\u007C\u007D\u007E\u007F"[n] : n.chr("UTF-8")
end
# 文字列を、精度で切り、幅まで空白を足す
def __sr_format_pad(text, minus, width, prec)
  text = text[0, prec] if !prec.nil? && prec < text.size
  return text if width.nil? || width <= text.size
  minus ? text + " " * (width - text.size) : " " * (width - text.size) + text
end
# 符号 mark と本体を、幅まで空白か 0 で埋める。flags は [#, -, +, 0, 空白]
def __sr_format_field(mark, body, flags, width)
  n = width.nil? ? 0 : width - mark.size - body.size
  return mark + body if n <= 0
  return mark + body + " " * n if flags[1]
  flags[3] ? mark + "0" * n + body : " " * n + mark + body
end
def __sr_format_int(c, v, flags, width, prec)
  base = c == "x" || c == "X" ? 16 : c == "o" ? 8 : c == "b" || c == "B" ? 2 : 10
  dots = v < 0 && base != 10 && !flags[2] && !flags[4]
  mark = dots ? "" : v < 0 ? "-" : flags[2] ? "+" : flags[4] ? " " : ""
  if dots
    # 2の補数。-v - 1 の桁を1つずつ裏返したもので、はじめの桁が、2進の 1・8進の 7・16進の f になる、いちばん短い並び
    s = (-1 - v).to_s(base).tr("0123456789abcdef"[0, base], "fedcba9876543210"[16 - base, base])
    top = base == 16 ? "f" : base == 8 ? "7" : "1"
    s = s[1, s.size - 1] while s.size > 1 && s[0] == top && s[1] == top
    s = top + s unless s[0] == top
  else
    s = v.to_s(base).delete("-")
  end
  s = s.upcase if c == "X"
  prefix = !flags[0] || base == 10 ? "" : c == "o" ? "0" : "0" + c
  w = (width.nil? ? -1 : width) - mark.size
  q = prec.nil? ? -1 : prec
  if dots
    w -= 2
    q -= 2
  end
  if prefix == "0"
    if dots
      prefix = ""
    elsif s == "0"
      s = ""
      q -= 1 unless prec.nil?
    elsif !prec.nil? && q > s.size
      prefix = ""
    end
  elsif s == "0"
    prefix = ""
  end
  w -= prefix.size
  if flags[3] && !flags[1] && prec.nil?
    q = w
    w = 0
  else
    s = "" if prefix == "" && q == 0 && s == "0"
    q = s.size if q < s.size
    w -= q
  end
  fill = q > s.size ? (dots ? (c == "X" ? "F" : base == 16 ? "f" : base == 8 ? "7" : "1") : "0") * (q - s.size) : ""
  body = mark + prefix + (dots ? ".." : "") + fill + s
  return body if w <= 0
  flags[1] ? body + " " * w : " " * w + body
end
# Integer と Rational の `%f`。Float にせずに、値そのものの桁を並べる
def __sr_format_exact(v, flags, width, prec)
  mark = v < 0 ? "-" : flags[2] ? "+" : flags[4] ? " " : ""
  if v.is_a?(Integer)
    s = v.to_s.delete("-") + "0" * prec
  else
    den = v.denominator
    __sr_out_of_model("format %f of a Rational with a huge denominator") if den.bit_length > 59
    rest = v.numerator.abs
    s = (rest / den).to_s
    prec.times {
      rest = rest % den * 10
      s += (rest / den).to_s
    }
    s = s.succ if rest % den + den / 2 >= den
  end
  s = "0" * (prec + 1 - s.size) + s if s.size <= prec
  s = s[0, s.size - prec] + "." + s[s.size - prec, prec] if prec > 0
  __sr_format_field(mark, s, flags, width)
end
def __sr_format_float(c, x, flags, width, prec)
  minus = x < 0.0 || x == 0.0 && 1.0 / x < 0.0
  mark = minus ? "-" : flags[2] ? "+" : flags[4] ? " " : ""
  return __sr_format_pad(mark + (x.nan? ? "NaN" : "Inf"), flags[1], width, nil) if x.nan? || x.infinite?
  x = x.abs
  if c == "a" || c == "A"
    body = __sr_format_hex(x, flags[0], prec)
    return __sr_format_field(mark + (c == "a" ? "0x" : "0X"), c == "a" ? body : body.upcase, flags, width)
  end
  p = prec.nil? ? 6 : prec
  # ds は末尾の 0 を除いた数字の並び。値は 0.ds × 10**k
  ds, k = x == 0.0 ? ["0", 1] : __sr_format_dtoa(x, c == "f" ? p : c == "e" || c == "E" ? p + 1 : p == 0 ? 1 : p, c == "f")
  if c == "f"
    whole = k > 0 ? ds[0, k] + "0" * (k > ds.size ? k - ds.size : 0) : "0"
    frac = k > 0 ? (ds.size > k ? ds[k, ds.size - k] : "") : "0" * -k + ds
    frac = "" if x == 0.0
    return __sr_format_field(mark, whole + (p > 0 || flags[0] ? "." : "") + frac + "0" * (p - frac.size), flags, width)
  end
  if c == "e" || c == "E"
    ds += "0" * (p + 1 - ds.size)
  elsif flags[0] && ds.size < p
    ds += "0" * (p - ds.size)
  end
  if c == "e" || c == "E" || k <= -4 || k > p && k > 1
    e = k - 1
    body = ds[0, 1] + (ds.size > 1 || flags[0] ? "." : "") + ds[1, ds.size - 1]
    body += (c == "E" || c == "G" ? "E" : "e") + (e < 0 ? "-" : "+") + (e.abs < 10 ? "0" : "") + e.abs.to_s
  elsif k <= 0
    body = "0." + "0" * -k + ds
  elsif k >= ds.size
    body = ds + "0" * (k - ds.size) + (flags[0] ? "." : "")
  else
    body = ds[0, k] + "." + ds[k, ds.size - k]
  end
  __sr_format_field(mark, body, flags, width)
end
# `%a` の、`0x` より後ろ（小文字）
def __sr_format_hex(x, sharp, prec)
  dot = sharp || !prec.nil? && prec > 0
  return "0" + (dot ? "." : "") + "0" * (prec.nil? ? 0 : prec) + "p+0" if x == 0.0
  one, e = __sr_format_scale(x)
  m = (one * 4503599627370496.0).to_i
  if !prec.nil? && prec < 14
    # 13桁のときも、CRuby の倍精度の計算が最後の1ビットを丸める
    cut = prec == 13 ? 1 : 52 - 4 * prec
    low = m % (1 << cut)
    m >>= cut
    m += 1 if low * 2 > 1 << cut || low * 2 == 1 << cut && m.odd?
    if m.bit_length > 53 - cut
      m >>= 1
      e += 1
    end
    m <<= 1 if prec == 13
    s = m.to_s(16)
  else
    s = m.to_s(16)
    s = s[0, s.size - 1] while prec.nil? && s.end_with?("0")
    s += "0" * (prec - 13) unless prec.nil?
  end
  s[0, 1] + (s.size > 1 || dot ? "." : "") + s[1, s.size - 1] + "p" + (e < 0 ? "-" : "+") + e.abs.to_s
end
# 正の x の10進の数字。fixed なら小数点以下 n 桁、そうでなければ n 桁に丸める（dtoa のモード3と2）。[末尾の 0 を除いた数字, k]
def __sr_format_dtoa(x, n, fixed)
  quick = __sr_format_quick(x, n, fixed)
  return quick if quick.is_a?(Array)
  # 値そのものの桁を全部並べる
  if x < 2.2250738585072014e-308
    # 小数点以下 300 桁までなら、10 のべきを掛けても 1/2 に届かないので 0 になる
    return ["", 0] if fixed && n < 300
    __sr_out_of_model("format of a subnormal Float")
  end
  places = x >= 1.0 ? 60 : 1074
  ds = format("%.#{places}f", x).delete(".")
  zeros = 0
  zeros += 1 while ds[zeros] == "0"
  ds = ds[zeros, ds.size - zeros]
  k = ds.size - places
  n += k if fixed
  return ["", 0] if n < 0
  rest = ds[n, ds.size - n].to_s
  ds = ds[0, n]
  tie = rest.start_with?("5") && rest.delete("0") == "5"
  up = quick != :half && (tie ? n > 0 && ds[n - 1].to_i.odd? : rest >= "5")
  # 近道が「ちょうど半分」とみなした後は、CRuby は末尾の 0 を残すことがある（`%g` で 0 がそのまま出る）
  return [ds, k] if quick == :half && rest >= "5" && (!tie || k <= 15 && x == x.floor.to_f)
  if up
    ds = n == 0 ? "1" : ds.succ
    k += 1 if ds.size > n
  end
  ds == "" ? ["", 0] : [__sr_format_strip(ds), k]
end
def __sr_format_strip(ds)
  n = ds.size
  n -= 1 while n > 1 && ds[n - 1] == "0"
  ds[0, n]
end
# dtoa の近道（倍精度の計算で 14 桁まで作る）。決まれば [数字, k]、「ちょうど半分」とみなして切り上げないなら :half、決まらなければ nil
def __sr_format_quick(x, n, fixed)
  one, i = __sr_format_scale(x)
  one = (one * 2147483648.0).floor.to_f / 2147483648.0 if i < -1022
  t = (one - 1.5) * 0.289529654602168 + 0.1760912590558 + i * 0.301029995663981
  k = t.to_i
  k -= 1 if t < 0.0 && t != k.to_f
  check = k < 0 || k > 22
  k -= 1 if !check && x < __sr_format_ten(k)
  ilim = fixed ? n + k + 1 : n
  return nil if ilim <= 0 || ilim > 14
  big = [1e16, 1e32, 1e64, 1e128, 1e256]
  d = x
  eps = 2
  j = k.abs / 16
  if k > 0
    if j >= 16
      j -= 16
      d /= 1e256
      eps += 1
    end
    ds = __sr_format_ten(k % 16)
    big.each_with_index { |y, h|
      if (j >> h).odd?
        eps += 1
        ds *= y
      end
    }
    d /= ds
  elsif k < 0
    d *= __sr_format_ten(-k % 16)
    big.each_with_index { |y, h|
      if (j >> h).odd?
        eps += 1
        d *= y
      end
    }
  end
  if check && d < 1.0
    ilim -= 1 if fixed
    return nil if ilim <= 0
    k -= 1
    d *= 10.0
    eps += 1
  end
  eps = (eps * d + 7.0) * 2.220446049250313e-16 * __sr_format_ten(ilim - 1)
  q = 0
  i = 1
  while true
    digit = d.to_i
    d -= digit.to_f
    q = q * 10 + digit
    break if d == 0.0 || i == ilim
    i += 1
    d *= 10.0
  end
  q += 1 if d > 0.5 + eps || d >= 0.5 - eps && digit.odd?
  return :half if d >= 0.5 - eps && d <= 0.5 + eps && digit.even?
  s = q.to_s
  [__sr_format_strip(s), k + 1 + s.size - i]
end
# 正の x を、[1 以上 2 未満の仮数, 2の指数] に分ける
def __sr_format_scale(x)
  powers = [[512, 1.3407807929942597e154], [512, 1.3407807929942597e154], [256, 1.157920892373162e77], [128, 3.402823669209385e38], [64, 18446744073709551616.0], [32, 4294967296.0], [16, 65536.0], [8, 256.0], [4, 16.0], [2, 4.0], [1, 2.0]]
  e = 0
  powers.each { |k, y|
    if x >= y
      x /= y
      e += k
    end
  }
  powers.each { |k, y|
    if x < 1.0 && x * y < 2.0
      x *= y
      e -= k
    end
  }
  [x, e]
end
def __sr_format_ten(k)
  [1.0, 1e1, 1e2, 1e3, 1e4, 1e5, 1e6, 1e7, 1e8, 1e9, 1e10, 1e11, 1e12, 1e13, 1e14, 1e15, 1e16, 1e17, 1e18, 1e19, 1e20, 1e21, 1e22][k]
end
