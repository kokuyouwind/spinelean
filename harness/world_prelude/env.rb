# ENV（新しい読み方の前置き）。名前と値の読み書きは harness/library_sources/env.rb の定義を使い、ここには、CRuby と同じ例外の中身と、
# そこにないメソッドだけを書く。`__w_env` は、起動したときの環境変数の Hash
class << ENV
  def fetch(k, d = (none = true; nil))
    n = __w_name(k)
    return __w_env[n] if __w_env.key?(n)
    return yield(k) if block_given?
    raise(KeyError.new("key not found: #{n.inspect}", receiver: self, key: n)) if none
    d
  end
  def to_hash = to_h
  def dup = raise(TypeError, "Cannot dup ENV, use ENV.to_h to get a copy of ENV as a hash")
  def clone(freeze: nil)
    raise(ArgumentError, "unexpected value for freeze: #{freeze.class}") unless freeze.nil? || freeze == true || freeze == false
    raise(TypeError, "Cannot clone ENV, use ENV.to_h to get a copy of ENV as a hash")
  end
  def freeze = raise(TypeError, "cannot freeze ENV")
end
