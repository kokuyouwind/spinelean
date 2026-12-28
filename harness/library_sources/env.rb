# ENV の代わりのオブジェクトのクラスを、spinelean の Ruby で書いたもの（docs/decisions/2026-12-25-env-object.md）。
# 名前と値は、起動したときの環境変数の Hash（__sr_env）に、凍らせた写しで持つ。1行に1つの文だけを書く。
class Env__sr
  include Enumerable
  def __sr_library = nil
  # String への変換。ふつうのクラスの to_str は呼ばず、to_str の定義があるファイルでは対象外で止める
  def __sr_string(x)
    return x if x.is_a?(String)
    raise(TypeError, "no implicit conversion of #{x.inspect} into String") if x.nil? || x.is_a?(TrueClass) || x.is_a?(FalseClass)
    raise(TypeError, "no implicit conversion of #{x.class} into String") if x.is_a?(Numeric) || x.is_a?(Symbol) || x.is_a?(Array) || x.is_a?(Hash) || x.is_a?(Range)
    __sr_env_unknown(x, "String")
  end
  def __sr_env_unknown(x, name) = __sr_out_of_model("ENV with this kind of argument")
  def __sr_name(x)
    s = __sr_string(x)
    raise(ArgumentError, "bad environment variable name: contains null byte") if s.include?("\0")
    __sr_out_of_model("an ENV name that is not in UTF-8") unless s.ascii_only? || s.encoding == Encoding::UTF_8
    s
  end
  def __sr_put(k, v)
    if v.nil?
      __sr_env.delete(__sr_name(k))
      return nil
    end
    n = __sr_string(k)
    s = __sr_string(v)
    __sr_name(n)
    raise(ArgumentError, "bad environment variable value: contains null byte") if s.include?("\0")
    __sr_out_of_model("setenv that fails with Errno::EINVAL") if n.empty? || n.include?("=")
    __sr_out_of_model("an ENV value that is not in UTF-8") unless s.ascii_only? || s.encoding == Encoding::UTF_8
    __sr_env[(+"#{n}").freeze] = (+"#{s}").freeze
    v
  end
  def __sr_hash(x)
    return x if x.is_a?(Hash)
    return x.to_h if x.equal?(self)
    raise(TypeError, "no implicit conversion of #{x.inspect} into Hash") if x.nil? || x.is_a?(TrueClass) || x.is_a?(FalseClass)
    raise(TypeError, "no implicit conversion of #{x.class} into Hash") if x.is_a?(Numeric) || x.is_a?(Symbol) || x.is_a?(Array) || x.is_a?(String) || x.is_a?(Range)
    __sr_env_unknown(x, "Hash")
  end
  def __sr_pairs = __sr_env.map { |k, v| [k, v] }
  def [](k) = __sr_env[__sr_name(k)]
  def []=(k, v)
    __sr_put(k, v)
  end
  def store(k, v) = __sr_put(k, v)
  def fetch(k, d = (none = true; nil))
    n = __sr_name(k)
    return __sr_env[n] if __sr_env.key?(n)
    return yield(k) if block_given?
    raise(KeyError, "key not found: #{n.inspect}") if none
    d
  end
  def key?(k) = __sr_env.key?(__sr_name(k))
  def has_key?(k) = __sr_env.key?(__sr_name(k))
  def include?(k) = __sr_env.key?(__sr_name(k))
  def member?(k) = __sr_env.key?(__sr_name(k))
  # value? と rassoc は、String に変換できないものに nil を返す
  def __sr_env_other(v)
    return nil if v.nil? || v.is_a?(Numeric) || v.is_a?(Symbol) || v.is_a?(TrueClass) || v.is_a?(FalseClass) || v.is_a?(Array) || v.is_a?(Hash)
    __sr_out_of_model("ENV with this kind of argument")
  end
  def value?(v)
    return __sr_env_other(v) unless v.is_a?(String)
    __sr_env.value?(v)
  end
  def has_value?(v) = value?(v)
  def key(v) = __sr_env.key(__sr_string(v))
  def assoc(k)
    n = __sr_name(k)
    __sr_env.key?(n) ? [n, __sr_env[n]] : nil
  end
  def rassoc(v)
    return __sr_env_other(v) unless v.is_a?(String)
    k = __sr_env.key(v)
    k.nil? ? nil : [+"#{k}", v]
  end
  def delete(k)
    n = __sr_name(k)
    return __sr_env.delete(n) if __sr_env.key?(n)
    block_given? ? yield(k) : nil
  end
  def keys = __sr_env.keys
  def values = __sr_env.values
  def values_at(*ks) = ks.map { |k| __sr_env[__sr_name(k)] }
  def slice(*ks)
    h = {}
    ks.each do |k|
      n = __sr_name(k)
      h[k] = __sr_env[n] if __sr_env.key?(n)
    end
    h
  end
  def except(*ks)
    h = __sr_env.merge({})
    ks.each { |k| h.delete(k) }
    h
  end
  def size = __sr_env.size
  def length = __sr_env.size
  def empty? = __sr_env.empty?
  def to_h
    return __sr_env.merge({}) unless block_given?
    ps = __sr_pairs.map { |x| yield(x[0], x[1]) }
    ps.each { |x| __sr_out_of_model("ENV.to_h with a block that does not return a pair") unless x.is_a?(Array) && x.size == 2 }
    ps.to_h
  end
  def to_a = __sr_pairs
  def to_s = "ENV"
  def inspect = __sr_env.inspect
  def grep(x) = block_given? ? __sr_pairs.grep(x) { |y| yield(y) } : __sr_pairs.grep(x)
  def grep_v(x) = block_given? ? __sr_pairs.grep_v(x) { |y| yield(y) } : __sr_pairs.grep_v(x)
  def invert = __sr_env.invert
  def rehash = nil
  def each
    __sr_out_of_model("ENV.each without a block") unless block_given?
    __sr_pairs.each { |x| yield(x) }
    self
  end
  def each_pair
    __sr_out_of_model("ENV.each_pair without a block") unless block_given?
    __sr_pairs.each { |x| yield(x) }
    self
  end
  def each_key
    __sr_out_of_model("ENV.each_key without a block") unless block_given?
    __sr_env.keys.each { |k| yield(k) }
    self
  end
  def each_value
    __sr_out_of_model("ENV.each_value without a block") unless block_given?
    __sr_env.values.each { |v| yield(v) }
    self
  end
  def __sr_kept(given)
    __sr_out_of_model("an ENV method without its block") unless given
    h = {}
    __sr_env.keys.each do |k|
      v = __sr_env[k]
      h[k] = v if !v.nil? && yield(k, v)
    end
    h
  end
  def select = __sr_kept(block_given?) { |k, v| yield(k, v) }
  def filter = __sr_kept(block_given?) { |k, v| yield(k, v) }
  def reject
    __sr_out_of_model("ENV.reject without a block") unless block_given?
    h = {}
    __sr_pairs.each { |x| h[x[0]] = x[1] unless yield(x[0], x[1]) }
    h
  end
  def __sr_removed(given)
    __sr_out_of_model("an ENV method without its block") unless given
    n = 0
    __sr_env.keys.each do |k|
      v = __sr_env[k]
      if !v.nil? && yield(k, v)
        __sr_env.delete(k)
        n += 1
      end
    end
    n
  end
  def delete_if
    __sr_removed(block_given?) { |k, v| yield(k, v) }
    self
  end
  def reject! = __sr_removed(block_given?) { |k, v| yield(k, v) }.zero? ? nil : self
  def keep_if
    __sr_removed(block_given?) { |k, v| !yield(k, v) }
    self
  end
  def select! = __sr_removed(block_given?) { |k, v| !yield(k, v) }.zero? ? nil : self
  def filter! = __sr_removed(block_given?) { |k, v| !yield(k, v) }.zero? ? nil : self
  def shift
    return nil if __sr_env.empty?
    k = __sr_env.keys[0]
    [k, __sr_env.delete(k)]
  end
  def clear
    __sr_env.keys.each { |k| __sr_env.delete(k) }
    self
  end
  def replace(x)
    h = __sr_hash(x)
    old = __sr_env.keys
    h.keys.each do |k|
      __sr_name(k)
      __sr_put(k, h[k])
      old.delete(k)
    end
    old.each { |k| __sr_env.delete(k) }
    self
  end
  def __sr_update(*hs)
    hs.each do |x|
      h = __sr_hash(x)
      h.keys.each do |k|
        v = h[k]
        if block_given?
          n = __sr_name(k)
          v = yield(k, __sr_env[n], v) if __sr_env.key?(n)
        end
        __sr_put(k, v)
      end
    end
    self
  end
  def update(*hs) = block_given? ? __sr_update(*hs) { |k, o, n| yield(k, o, n) } : __sr_update(*hs)
  def merge!(*hs) = block_given? ? __sr_update(*hs) { |k, o, n| yield(k, o, n) } : __sr_update(*hs)
end
