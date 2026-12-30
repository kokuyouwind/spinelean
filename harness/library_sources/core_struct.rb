# `Struct` の代わりに、Struct のクラスの親に使うクラス（docs/decisions/2026-12-25-struct-classes.md）。メンバーの値は、
# StructBasePass（harness/source_rewrite_struct_bases.rb）がクラスごとに作る `__sr_get`・`__sr_put` が、インスタンス変数に読み書きする。
# 使うメソッドだけをファイルの先頭に入れる。1行に1つの文だけを書く。
class Struct__sr_base
  include Enumerable
  def __sr_names = []
  def __sr_labels = []
  def __sr_slot(k) = nil
  def __sr_all = []
  def __sr_get(i) = i
  def __sr_put(i, v) = v
  def __sr_fill(v) = v
  def __sr_keyed = nil
  def __sr_fill_keys(v, k)
    raise ArgumentError, "wrong number of arguments (given #{v.size + (k.empty? ? 0 : 1)}, expected 0)" unless v.empty?
    n = __sr_names.size
    at = {}
    k.each_key do |x|
      i = x.is_a?(Integer) && x < n && x >= -n ? x % n : nil
      i = __sr_slot(x.to_sym) if x.is_a?(Symbol) || x.is_a?(String)
      __sr_out_of_model("a member of a Struct by a value that is not a number or a name") unless x.is_a?(Integer) || x.is_a?(Symbol) || x.is_a?(String)
      at[x] = i
    end
    bad = k.keys.select { |x| at[x].nil? }
    # CRuby は文を C の文字列として作るので、名前に NUL があればその前で切れる
    raise ArgumentError, "unknown keywords: #{bad.join(", ").split("\0")[0]}" unless bad.empty?
    vs = __sr_names.map { |x| nil }
    k.each_key { |x| vs[at[x]] = k[x] }
    __sr_fill(vs)
  end
  def initialize(*v)
    raise ArgumentError, "struct size differs" if v.size > __sr_names.size
    __sr_fill(v)
  end
  def __sr_index(i)
    if i.is_a?(Symbol) || i.is_a?(String)
      k = __sr_slot(i.to_sym)
      raise NameError, "no member '#{i}' in struct" if k.nil?
      return k
    end
    i = i.to_i if i.is_a?(Float)
    __sr_out_of_model("a member of a Struct by a value that is not a number or a name") unless i.is_a?(Integer)
    __sr_out_of_model("a member of a Struct by a number beyond 64 bits") if i > 9223372036854775807 || i < -9223372036854775808
    n = __sr_names.size
    raise IndexError, "offset #{i} too large for struct(size:#{n})" if i >= n
    raise IndexError, "offset #{i} too small for struct(size:#{n})" if i < -n
    i < 0 ? i + n : i
  end
  def [](i) = __sr_get(__sr_index(i))
  def []=(i, v)
    __sr_put(__sr_index(i), v)
  end
  def __sr_ref(i) = __sr_get(__sr_index(i))
  def __sr_set(i, v) = __sr_put(__sr_index(i), v)
  def members = __sr_names
  def values = __sr_all
  def deconstruct = __sr_all
  def size = __sr_names.size
  def length = __sr_names.size
  def each
    return __sr_to_enum_core(self, :each, __sr_names.size) unless block_given?
    i = 0
    while i < __sr_names.size
      yield __sr_get(i)
      i += 1
    end
    self
  end
  def each_pair
    return __sr_to_enum_core(self, :each_pair, __sr_names.size) unless block_given?
    i = 0
    while i < __sr_names.size
      yield [__sr_names[i], __sr_get(i)]
      i += 1
    end
    self
  end
  def select
    return __sr_to_enum_core(self, :select, __sr_names.size) unless block_given?
    r = []
    i = 0
    while i < __sr_names.size
      x = __sr_get(i)
      r << x if yield x
      i += 1
    end
    r
  end
  def filter
    return __sr_to_enum_core(self, :filter, __sr_names.size) unless block_given?
    r = []
    i = 0
    while i < __sr_names.size
      x = __sr_get(i)
      r << x if yield x
      i += 1
    end
    r
  end
  def to_h
    h = {}
    i = 0
    while i < __sr_names.size
      if block_given?
        r = yield(__sr_names[i], __sr_get(i))
        raise TypeError, "wrong element type #{r.class} (expected array)" unless r.is_a?(Array)
        raise ArgumentError, "element has wrong array length (expected 2, was #{r.size})" if r.size != 2
        h[r[0]] = r[1]
      else
        h[__sr_names[i]] = __sr_get(i)
      end
      i += 1
    end
    h
  end
  def deconstruct_keys(ks)
    h = {}
    return __sr_names.zip(__sr_all).to_h if ks.nil?
    raise TypeError, "wrong argument type #{ks.class} (expected Array or nil)" unless ks.is_a?(Array)
    return h if ks.size > __sr_names.size
    ks.each do |k|
      at = k.is_a?(Integer) && k < __sr_names.size && k >= -__sr_names.size ? k % __sr_names.size : nil
      at = __sr_slot(k.to_sym) if k.is_a?(Symbol) || k.is_a?(String)
      __sr_out_of_model("deconstruct_keys with a key that is not a number or a name") unless k.is_a?(Integer) || k.is_a?(Symbol) || k.is_a?(String)
      return h if at.nil?
      h[k] = __sr_get(at)
    end
    h
  end
  def values_at(*is)
    is.map do |i|
      __sr_out_of_model("values_at of a Struct with a Range") unless i.is_a?(Integer)
      __sr_get(__sr_index(i))
    end
  end
  def dig(k, *ks)
    n = __sr_names.size
    k = k.to_i if k.is_a?(Float)
    __sr_out_of_model("a member of a Struct by a number beyond 64 bits") if k.is_a?(Integer) && (k > 9223372036854775807 || k < -9223372036854775808)
    return nil if (k.is_a?(Symbol) || k.is_a?(String)) && __sr_slot(k.to_sym).nil?
    v = k.is_a?(Integer) && (k >= n || k < -n) ? nil : __sr_get(__sr_index(k))
    return v if ks.empty? || v.nil?
    raise TypeError, "#{v.class} does not have #dig method" if v.is_a?(Integer) || v.is_a?(String) || v.is_a?(Symbol) || v.is_a?(Float) || v.is_a?(Range) || v.is_a?(Proc) || v.is_a?(TrueClass) || v.is_a?(FalseClass)
    __sr_out_of_model("dig of a Struct with more than three keys") if ks.size > 2
    ks.size == 1 ? v.dig(ks[0]) : v.dig(ks[0], ks[1])
  end
  def ==(o)
    return true if self.equal?(o)
    o.class == self.class && __sr_all == o.__sr_all
  end
  def eql?(o)
    return true if self.equal?(o)
    o.class == self.class && __sr_all.eql?(o.__sr_all)
  end
  def hash = [self.class.to_s, __sr_all].hash
  def inspect = __sr_inspect
  def to_s = __sr_inspect
  def __sr_title = "#<struct #{self.class.to_s}"
  def __sr_inspect
    if $__sr_showing.any? { |x| x.equal?(self) }
      return __sr_title + ":...>" if __sr_title.start_with?("#<struct ")
      __sr_out_of_model("a Struct without a name in itself")
    end
    $__sr_showing << self
    begin
      __sr_fields
    ensure
      $__sr_showing.pop
    end
  end
  def __sr_fields
    s = __sr_title
    i = 0
    while i < __sr_names.size
      s += i > 0 ? ", " : " "
      t = __sr_get(i).inspect
      __sr_out_of_model("inspect that does not return a String") unless t.is_a?(String)
      s += __sr_labels[i] + "=" + t
      i += 1
    end
    s + ">"
  end
end
