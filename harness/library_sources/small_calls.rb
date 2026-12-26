# 意味論が持たない、組み込みの小さなメソッドを spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-small-forms.md）。
# 意味論が決めない値は `__sr_out_of_model` で止める。1行に1つの文だけを書く。
def __sr_no_method(name, x) = raise(NoMethodError, "undefined method '#{name}' for #{x.nil? ? "nil" : x.is_a?(TrueClass) ? "true" : x.is_a?(FalseClass) ? "false" : %w[Class Module].index(x.class.to_s) ? "#{x.class.to_s.downcase} #{x}" : "an instance of #{x.class}"}")

# xs は引数の並び。CRuby は、範囲をはみ出した長さを切りつめ、位置が文字の途中なら IndexError にする
def __sr_bytesplice(s, xs)
  __sr_no_method("bytesplice", s) unless s.is_a?(String)
  n = xs.size
  raise(ArgumentError, "wrong number of arguments (given #{n}, expected 2..5)") if n < 2 || n > 5
  raise(ArgumentError, "wrong number of arguments (given #{n}, expected 2, 3, or 5)") if n == 4
  if n == 2 || (n == 3 && !xs[0].is_a?(Integer))
    v = xs[1]
    at = __sr_splice_range(xs[0], s.bytesize)
    __sr_splice_text(v)
    from = n == 2 ? [0, v.bytesize] : __sr_splice_range(xs[2], v.bytesize)
  else
    v = xs[2]
    __sr_out_of_model("bytesplice with a position that is not an Integer") unless xs[0].is_a?(Integer) && xs[1].is_a?(Integer)
    at = [__sr_splice_long(xs[0]), __sr_splice_long(xs[1])]
    __sr_splice_text(v)
    __sr_out_of_model("bytesplice with a position that is not an Integer") unless n == 3 || (xs[3].is_a?(Integer) && xs[4].is_a?(Integer))
    from = n == 3 ? [0, v.bytesize] : [__sr_splice_long(xs[3]), __sr_splice_long(xs[4])]
  end
  i = __sr_splice_at(s, at)
  j = __sr_splice_at(v, from)
  s.replace(s.byteslice(0, i[0]) + v.byteslice(j[0], j[1]) + s.byteslice(i[0] + i[1], s.bytesize))
  s
end

def __sr_splice_text(v)
  __sr_out_of_model("bytesplice of a value that is not a String") unless v.is_a?(String)
end

def __sr_splice_long(x)
  raise(RangeError, "bignum too big to convert into 'long'") if x > 9223372036854775807 || x < -9223372036854775807 - 1
  x
end

# 先頭から 2**63-1 まで（端を含む）の範囲は、CRuby では長さ 0 になる（端に 1 を足すときに桁があふれる。先頭が 1 以上なら終わりまで）
def __sr_splice_range(r, size)
  __sr_out_of_model("bytesplice with a value that is not a Range of Integers") unless r.is_a?(Range) && (r.begin.nil? || r.begin.is_a?(Integer)) && (r.end.nil? || r.end.is_a?(Integer))
  i = r.begin.nil? ? 0 : __sr_splice_long(r.begin)
  j = r.end.nil? ? size : __sr_splice_long(r.end)
  i += size if i < 0
  raise(RangeError, "#{r.inspect} out of range") if i < 0 || i > size
  return [0, 0] if i == 0 && j == 9223372036854775807 && !r.exclude_end?
  j += size if j < 0
  j = size if j > size
  j += 1 unless r.end.nil? || r.exclude_end?
  j = size if j > size
  [i, j < i ? 0 : j - i]
end

def __sr_splice_at(s, at)
  i = at[0]
  n = at[1]
  size = s.bytesize
  raise(IndexError, "negative length #{n}") if n < 0
  raise(IndexError, "index #{i} out of string") if i > size || i < -size
  i += size if i < 0
  n = size - i if n > size - i
  __sr_out_of_model("bytesplice of a String that is not valid UTF-8") unless s.ascii_only? || (s.encoding == Encoding::UTF_8 && s.valid_encoding?)
  raise(IndexError, "offset #{i} does not land on character boundary") unless s.byteslice(0, i).valid_encoding?
  raise(IndexError, "offset #{i + n} does not land on character boundary") unless s.byteslice(0, i + n).valid_encoding?
  [i, n]
end

def __sr_range(a, b, x) = x ? (a...b) : (a..b)

def __sr_hash(x)
  return {} if x.nil? || (x.is_a?(Array) && x.empty?)
  return x if x.is_a?(Hash)
  if x.respond_to?(:to_hash)
    h = x.to_hash
    raise(TypeError, "can't convert #{x.class} to Hash (#{x.class}#to_hash gives #{h.class})") unless h.nil? || h.is_a?(Hash)
    return h unless h.nil?
  end
  raise(TypeError, "can't convert #{x.class} into Hash")
end

# `dump` が作る形だけを戻す。ほかの形（CRuby が例外にするもの）と、ASCII でないバイト（元の文字列のエンコーディングで結果が変わる）は決めない
def __sr_undump(s)
  __sr_no_method("undump", s) unless s.is_a?(String)
  __sr_out_of_model("undump of a String that is not ASCII") unless s.ascii_only?
  __sr_out_of_model("undump of a String that is not made by dump") unless s.match?(/\A"(?:[^"\\]|\\[abtnvfre"\\#]|\\x[0-9A-F]{2}|\\u[0-9A-F]{4}|\\u\{[0-9A-F]+\})*"\z/)
  __sr_out_of_model("undump of a byte that is not ASCII") if s.match?(/\\x[89A-F]/)
  out = +""
  s[1..-2].scan(/\\x([0-9A-F]{2})|\\u\{?([0-9A-F]+)\}?|\\(.)|([^\\]+)/m) do |x, u, c, t|
    if x then out << x.to_i(16).chr
    elsif u then out << u.to_i(16).chr("UTF-8")
    elsif c then out << (c == "a" ? "\a" : c == "b" ? "\b" : c == "t" ? "\t" : c == "n" ? "\n" : c == "v" ? "\v" : c == "f" ? "\f" : c == "r" ? "\r" : c == "e" ? "\e" : c)
    else out << t
    end
  end
  out
end

# `each_pair` のブロックなしの形の、組の並び
def __sr_pairs(x)
  return x.members.zip(x.to_a) if x.is_a?(Struct)
  __sr_no_method("each_pair", x) unless x.is_a?(Hash)
  x.to_a
end

def __sr_clusters(x)
  __sr_no_method("each_grapheme_cluster", x) unless x.is_a?(String)
  x.grapheme_clusters
end

# `a.chain(b, …).to_a`
def __sr_chain(a, xs)
  __sr_no_method("chain", a) unless a.is_a?(Array) || a.is_a?(Hash) || a.is_a?(Range) || a.is_a?(Set) || a.is_a?(Enumerator) || a.is_a?(Enumerable)
  out = []
  [a, *xs].each do |x|
    __sr_no_method("each", x) unless x.is_a?(Array) || x.is_a?(Hash) || x.is_a?(Range) || x.is_a?(Set) || x.is_a?(Enumerator) || x.is_a?(Enumerable)
    out.concat(x.to_a)
  end
  out
end
