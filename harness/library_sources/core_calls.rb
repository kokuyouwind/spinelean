# 意味論が持たない、組み込みのクラスのメソッドを spinelean の Ruby で書いたもの（docs/decisions/2026-12-27-core-calls.md）。
# 意味論が決めない値は `__sr_out_of_model` で止める。1行に1つの文だけを書く。

# 変換のメソッド（to_ary など）を持たないとわかる、組み込みの値か
def __sr_built_plain?(x) = x.nil? || true == x || false == x || x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(String) || x.is_a?(Symbol) || x.is_a?(Array) || x.is_a?(Hash) || x.is_a?(Range) || x.is_a?(Rational) || x.is_a?(Complex)
def __sr_built_name(x) = x.nil? ? "nil" : true == x ? "true" : false == x ? "false" : x.class.to_s

def __sr_try_array(x) = x.is_a?(Array) ? x : nil
def __sr_try_hash(x) = x.is_a?(Hash) ? x : nil
def __sr_try_string(x) = x.is_a?(String) ? x : nil

def __sr_try_array_of(x)
  return x if x.is_a?(Array)
  __sr_out_of_model("Array.try_convert of an object that may answer to_ary") unless __sr_built_plain?(x)
  nil
end

def __sr_try_hash_of(x)
  return x if x.is_a?(Hash)
  __sr_out_of_model("Hash.try_convert of an object that may answer to_hash") unless __sr_built_plain?(x)
  nil
end

def __sr_try_string_of(x)
  return x if x.is_a?(String)
  __sr_out_of_model("String.try_convert of an object that may answer to_str") unless __sr_built_plain?(x)
  nil
end

def __sr_try_regexp(x)
  return x if Regexp === x
  return nil unless x.respond_to?(:to_regexp)
  r = x.to_regexp
  raise(TypeError, "can't convert #{x.class} to Regexp (#{x.class}#to_regexp gives #{r.class})") unless r.nil? || Regexp === r
  r
end

# to_ary・to_hash を定義したファイルの `Hash[x]`
def __sr_hash_pairs(x)
  return {}.merge(x) if x.is_a?(Hash)
  __sr_out_of_model("Hash[] of a value other than a Hash or an Array") unless x.is_a?(Array)
  h = {}
  i = 0
  while i < x.size
    e = x[i]
    __sr_out_of_model("Hash[] of an object that may answer to_ary") unless __sr_built_plain?(e)
    raise(ArgumentError, "wrong element type #{__sr_built_name(e)} at #{i} (expected array)") unless e.is_a?(Array)
    raise(ArgumentError, "invalid number of elements (#{e.size} for 1..2)") unless e.size == 1 || e.size == 2
    h[e[0]] = e[1]
    i += 1
  end
  h
end

# Integer.sqrt。整数でなければ先に to_int で整数にする
def __sr_int_sqrt(x)
  return __sr_int_root(x) if x.is_a?(Integer)
  return __sr_int_root(x.to_i) if x.is_a?(Float) || x.is_a?(Rational)
  __sr_out_of_model("Integer.sqrt of this value") if !__sr_built_plain?(x) || x.is_a?(Complex)
  raise(TypeError, "no implicit conversion of #{__sr_built_name(x)} into Integer")
end

def __sr_int_root(n)
  raise(Math::DomainError, "Numerical argument is out of domain - \"isqrt\"") if n < 0
  x = n
  y = (n + 1) / 2
  while y < x
    x = y
    y = (x + n / x) / 2
  end
  x
end

# 数の部分になるか。CRuby の nucomp_real_check
def __sr_real(x)
  return x if x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational)
  return x.real if x.is_a?(Complex) && x.imaginary == 0
  __sr_out_of_model("a part of a Complex from this value") unless __sr_built_plain?(x)
  raise(TypeError, "not a real")
end

def __sr_complex_rect(a, b)
  r = __sr_real(a)
  i = __sr_real(b)
  Complex(r, i)
end

# CRuby の f_complex_polar_real。π・π/2・π/4 だけは、cos と sin を使わない
def __sr_complex_polar(a, b)
  x = __sr_real(a)
  y = __sr_real(b)
  return Complex(x, 0.0) if x == 0 || y == 0
  return Complex(x * Math.cos(y), x * Math.sin(y)) unless y.is_a?(Float)
  return Complex(-x, 0.0) if y == Math::PI
  return Complex(0.0, x) if y == Math::PI / 2
  Complex(x * Math.cos(y), x * Math.sin(y))
end

# Random.urandom に渡す数。大きな数はメモリの量で結果が変わるので、対象外にする
def __sr_random_size(n)
  return n unless n.is_a?(Integer) || n.is_a?(Float)
  raise(RangeError, "bignum too big to convert into 'unsigned long'") if n.is_a?(Integer) && (n >= 18446744073709551616 || n <= -18446744073709551616)
  __sr_out_of_model("Random.urandom of this size") if n > 2147483647 || n < -2147483648
  n
end

# 名前のある括弧があれば、名前のない括弧は値を取らない。
# 後ろの参照・部分式の呼び出し・`(?~`・先読みの中の括弧などがあれば線形にならない。読み取れない書き方は対象外にする
def __sr_linear(x)
  s = Regexp === x ? x.source : x
  unless s.is_a?(String)
    __sr_out_of_model("Regexp.linear_time? of this value") unless __sr_built_plain?(s)
    raise(TypeError, "no implicit conversion of #{__sr_built_name(s)} into String")
  end
  __sr_out_of_model("Regexp.linear_time? of an extended regular expression") if Regexp === x && x.options.odd? == false && x.options / 2 % 2 == 1
  __sr_out_of_model("Regexp.linear_time? of a String that needs a check") unless Regexp === x || !Regexp.new(s).nil?
  __sr_linear_text(s.chars)
end

def __sr_linear_text(cs)
  __sr_out_of_model("Regexp.linear_time? of this pattern") if cs.include?("&") && cs.join.include?("&&")
  text = cs.join
  named = text.gsub("(?<=", "").gsub("(?<!", "").include?("(?<")
  __sr_out_of_model("Regexp.linear_time? of this pattern") if named && (text.include?("\\(?") || text.include?("["))
  closes = []
  around = ""
  square = 0
  last = ""
  grouped = false
  i = 0
  while i < cs.size
    c = cs[i]
    d = cs[i + 1]
    if c == "\\"
      if square == 0
        return false if d == "k" || d == "g"
        if "123456789".include?(d)
          __sr_out_of_model("Regexp.linear_time? of this pattern") if d != "1" || "0123456789".include?(cs[i + 2] || "x") || !cs.include?("(")
          return false
        end
        __sr_out_of_model("Regexp.linear_time? of this pattern") unless "wWdDsSbBAzZhHntrfv0./-+*?()[]{}|^$\\".include?(d)
      end
      i += 1
      last = "a"
    elsif square > 0
      square += 1 if c == "["
      square -= 1 if c == "]"
      last = "a"
    elsif c == "["
      square = 1
    elsif c == "("
      kind = named ? ":" : "("
      if d == "?"
        e = cs[i + 2]
        f = cs[i + 3]
        kind = e == "<" && (f == "=" || f == "!") ? "<" : e == "<" ? "(" : e == ":" || e == "=" || e == "!" || e == ">" ? e : "?"
        kind = "=" if kind == "!"
        return false if e == "~"
        __sr_out_of_model("Regexp.linear_time? of this pattern") if kind == "?"
        i += kind == "<" ? 3 : 2
      end
      if around != "" && kind != ":"
        # 先読みの中の先読みと後読みは、線形のまま。後読みの中と、`(?>…)` の中の後読みと、3重の入れ子は、対象外にする
        __sr_out_of_model("Regexp.linear_time? of this pattern") if around.size > 1 || around == "<" || around == ">" && kind == "<"
        return false if around == ">" || kind == "(" || kind == ">"
      end
      around += kind if kind != ":" && kind != "("
      closes.push(kind)
      last = ""
    elsif c == ")"
      kind = closes.pop
      around = around[0, around.size - 1] if kind != ":" && kind != "("
      last = "g"
    elsif c == "*" || c == "+" || c == "?" || c == "{"
      __sr_out_of_model("Regexp.linear_time? of this pattern") if last == "q" && !(c == "?" || c == "+") || last == "r"
      # `x++` は `(?>x+)` と同じ
      __sr_out_of_model("Regexp.linear_time? of this pattern") if last == "q" && c == "+" && (around != "" || grouped)
      grouped = last == "g" if last != "q"
      last = last == "q" ? "r" : "q"
      if c == "{"
        j = i + 1
        j += 1 while j < cs.size && "0123456789,".include?(cs[j])
        __sr_out_of_model("Regexp.linear_time? of this pattern") unless cs[j] == "}" && j > i + 1
        # 括弧の中の `x{2}` は、並べて書いたのと同じになり、外の繰り返しと重なると線形でなくなる
        __sr_out_of_model("Regexp.linear_time? of this pattern") unless closes.empty?
        last = "r"
        i = j
      end
      # `(?=b*a)` の `b*` は、後ろの文字によって `(?>b*)` と同じになり、先読みの中では線形でなくなる
      __sr_out_of_model("Regexp.linear_time? of this pattern") if around != "" && c != "?" && !(cs[i + 1] == ")" && closes.last != ":")
    else
      last = "a"
    end
    i += 1
  end
  true
end

# 知られている名前の Encoding。意味論にあるのは UTF-8・US-ASCII・ASCII-8BIT だけ
def __sr_encoding_names = %w[big5 big5-hkscs big5-hkscs:2008 big5-uao cesu-8 cp1250 cp1251 cp1252 cp1253 cp1254 cp1255 cp1256 cp1257 cp1258 cp437 cp50220 cp50221 cp51932 cp65000 cp720 cp737 cp775 cp850 cp852 cp855 cp857 cp860 cp861 cp862 cp863 cp864 cp865 cp866 cp869 cp874 cp878 cp932 cp936 cp949 cp950 cp951 cswindows31j ebcdic-cp-us emacs-mule euc-cn euc-jis-2004 euc-jisx0213 euc-jp euc-jp-ms euc-kr euc-tw euccn eucjp eucjp-ms euckr euctw gb12345 gb18030 gb1988 gb2312 gbk ibm037 ibm437 ibm720 ibm737 ibm775 ibm850 ibm852 ibm855 ibm857 ibm860 ibm861 ibm862 ibm863 ibm864 ibm865 ibm866 ibm869 iso-2022-jp iso-2022-jp-2 iso-2022-jp-kddi iso-8859-1 iso-8859-10 iso-8859-11 iso-8859-13 iso-8859-14 iso-8859-15 iso-8859-16 iso-8859-2 iso-8859-3 iso-8859-4 iso-8859-5 iso-8859-6 iso-8859-7 iso-8859-8 iso-8859-9 iso2022-jp iso2022-jp2 iso8859-1 iso8859-10 iso8859-11 iso8859-13 iso8859-14 iso8859-15 iso8859-16 iso8859-2 iso8859-3 iso8859-4 iso8859-5 iso8859-6 iso8859-7 iso8859-8 iso8859-9 koi8-r koi8-u maccenteuro maccroatian maccyrillic macgreek maciceland macjapan macjapanese macroman macromania macthai macturkish macukraine pck shift_jis sjis sjis-docomo sjis-kddi sjis-softbank stateless-iso-2022-jp stateless-iso-2022-jp-kddi tis-620 ucs-2be ucs-4be ucs-4le utf-16 utf-16be utf-16le utf-32 utf-32be utf-32le utf-7 utf-8-hfs utf-8-mac utf8-docomo utf8-kddi utf8-mac utf8-softbank windows-1250 windows-1251 windows-1252 windows-1253 windows-1254 windows-1255 windows-1256 windows-1257 windows-1258 windows-31j windows-874]

def __sr_find_encoding(x)
  return x if x.class.to_s == "Encoding"
  __sr_out_of_model("Encoding.find of this value") unless __sr_built_plain?(x)
  raise(TypeError, "no implicit conversion of #{__sr_built_name(x)} into String") unless x.is_a?(String)
  s = x.downcase
  return Encoding::UTF_8 if s == "utf-8" || s == "cp65001" || s == "locale" || s == "external" || s == "filesystem"
  return Encoding::US_ASCII if s == "us-ascii" || s == "ascii" || s == "ansi_x3.4-1968" || s == "646"
  return Encoding::ASCII_8BIT if s == "ascii-8bit" || s == "binary"
  return nil if s == "internal"
  __sr_out_of_model("an encoding other than UTF-8, US-ASCII and ASCII-8BIT") if __sr_encoding_names.include?(s)
  raise(ArgumentError, "unknown encoding name - #{x}")
end

def __sr_warning_key(k)
  raise(TypeError, "wrong argument type #{__sr_built_name(k)} (expected Symbol)") unless k.is_a?(Symbol)
  raise(ArgumentError, "string contains null byte") if k.to_s.include?("\0")
  raise(ArgumentError, "unknown category: #{k}") unless $__sr_warnings.key?(k)
  k
end

def __sr_warning(k) = $__sr_warnings[__sr_warning_key(k)]

def __sr_warning_set(k, v)
  $__sr_warnings[__sr_warning_key(k)] = v ? true : false
  v
end

# `pp x` が、幅に関係なく `p x` と同じ1行になるとわかる値なら x。CRuby は 80 桁に収まらない列挙を何行かに分け、改行のある String は行ごとに分ける
def __sr_shown(x)
  __sr_out_of_model("pp of this value") unless __sr_flat?(x)
  __sr_out_of_model("pp of a value that may not fit in one line") if (x.is_a?(Array) || x.is_a?(Hash)) && x.inspect.size > 78
  x
end

def __sr_all_shown(xs)
  xs.each { |x| __sr_shown(x) }
  xs
end

def __sr_flat?(x)
  return true if x.nil? || true == x || false == x || x.class == Integer || x.class == Float || x.class == Symbol
  return !x.include?("\n") if x.class == String
  return x.all? { |y| __sr_flat?(y) } if x.class == Array
  return x.all? { |k, v| __sr_flat?(k) && __sr_flat?(v) } if x.class == Hash
  false
end
