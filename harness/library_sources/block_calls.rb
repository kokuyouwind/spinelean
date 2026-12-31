# ブロックを渡す組み込みの呼び出しのうち、意味論に形がないものを spinelean の Ruby で書いたもの（docs/decisions/2026-12-27-block-forms.md）。
# 意味論が決めない値は `__sr_out_of_model` で止める。1行に1つの文だけを書く。

# `&b` の b。Proc と nil のほかは、呼び方が文面から決まらない
def __sr_block_value(b)
  return b if b.nil? || b.is_a?(Proc)
  return b.to_proc if b.is_a?(Method)
  __sr_out_of_model("a block argument that is not a Proc")
end

# `Array.new(*as, &b)`
def __sr_array_by(as, f)
  b = __sr_block_value(f)
  raise(ArgumentError, "wrong number of arguments (given #{as.size}, expected 0..2)") if as.size > 2
  return [] if as.size == 0
  n = as[0]
  return as.size == 1 ? Array.new(n) : Array.new(__sr_array_size(n), as[1]) if b.nil?
  return Array.new(n) if as.size == 1 && n.is_a?(Array)
  m = __sr_array_size(n)
  Array.new(m) { |i| b.call(i) }
end

# 2つ目の引数がある `Array.new(n, v) { … }` の n。配列は写さない
def __sr_array_size(n)
  raise(TypeError, "no implicit conversion of Array into Integer") if n.is_a?(Array)
  n
end

# `Hash.new(&b)`
def __sr_hash_by(f)
  b = __sr_block_value(f)
  __sr_h = Hash.new
  __sr_h.default_proc = b unless b.nil?
  __sr_h
end

# `Hash.new(capacity: n)` の n。大きさの見積もりで、中身には出ない
def __sr_block_capacity(n)
  __sr_out_of_model("Hash.new with this capacity") unless n.is_a?(Integer) && n < 1048576 && n > -1048576
  nil
end

def __sr_hash_count(n) = raise(ArgumentError, "wrong number of arguments (given #{n}, expected #{n == 1 ? 0 : "0..1"})")

# `Hash.new(*as, &b)`
def __sr_hash_of_count(as, f)
  b = __sr_block_value(f)
  __sr_out_of_model("Hash.new with a Hash after *x") if as.last.is_a?(Hash)
  return __sr_hash_by(b) if as.size == 0
  return Hash.new(as[0]) if b.nil? && as.size == 1
  return __sr_hash_count(as.size) unless b.nil?
  raise(ArgumentError, "wrong number of arguments (given #{as.size}, expected 0..1)")
end

# `proc(&b)`・`Proc.new(&b)`。渡した Proc そのもの
def __sr_proc_of(f)
  b = __sr_block_value(f)
  raise(ArgumentError, "tried to create Proc object without a block") if b.nil?
  b
end

# `loop(&b)`
def __sr_loop_by(f)
  b = __sr_block_value(f)
  __sr_out_of_model("loop without a block") if b.nil?
  loop { b.call }
end

# `s.scrub { |x| … }`。正しくないバイトの並びの1つずつを、ブロックに渡す
def __sr_scrub(s)
  return s.scrub unless s.is_a?(String)
  return s.dup if s.valid_encoding?
  __sr_out_of_model("String#scrub with a block of a String other than UTF-8") unless s.encoding == Encoding::UTF_8
  bs = s.bytes
  out = +""
  i = 0
  from = 0
  while i < bs.size
    n = __sr_scrub_length(bs, i)
    if n > 0
      i += n
    else
      out << s.byteslice(from, i - from)
      v = yield(s.byteslice(i, 0 - n))
      raise(TypeError, "no implicit conversion of #{v.nil? ? "nil" : v.is_a?(TrueClass) ? "true" : v.is_a?(FalseClass) ? "false" : v.class} into String") unless v.is_a?(String)
      __sr_out_of_model("String#scrub with a replacement other than UTF-8") unless v.ascii_only? || v.encoding == Encoding::UTF_8
      raise(ArgumentError, "replacement must be valid byte sequence '#{v.inspect}'") unless v.valid_encoding?
      out << v
      i -= n
      from = i
    end
  end
  out << s.byteslice(from, bs.size - from)
  out
end

# `s.scrub(r) { … }`。r が nil でなければ例外
def __sr_scrub_both(s, r)
  raise(ArgumentError, "both of block and replacement given") if s.is_a?(String) && !r.nil?
end

# bs の i から始まる正しい文字の長さ。正しくなければ、まとめて直すバイトの数に負の印をつけたもの
def __sr_scrub_length(bs, i)
  b = bs[i]
  return 1 if b < 128
  need = b < 194 ? 0 : b < 224 ? 1 : b < 240 ? 2 : b < 245 ? 3 : 0
  return -1 if need == 0
  low = b == 224 ? 160 : b == 240 ? 144 : 128
  high = b == 237 ? 159 : b == 244 ? 143 : 191
  k = 1
  while k <= need
    c = bs[i + k]
    return 0 - k if c.nil? || c < low || c > high
    low = 128
    high = 191
    k += 1
  end
  need + 1
end

# `s.scrub! { |x| … }`
def __sr_scrub_self(s)
  return s.scrub! unless s.is_a?(String)
  return s if s.valid_encoding?
  v = __sr_scrub(s) { |x| yield(x) }
  s.replace(v)
end
