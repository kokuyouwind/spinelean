# Struct（試作の読み方の前置き）
class Struct
  include Enumerable
  def self.new(*a, keyword_init: nil, **k, &b)
    return super(*a, **k, &b) unless equal?(Struct)
    raise ArgumentError, "wrong number of arguments (given 0, expected 1+)" if a.empty?
    a.shift if a[0].nil?
    a.each { |n| raise TypeError, "#{n.inspect} is not a symbol nor a string" unless n.is_a?(Symbol) }
    c = Class.new(self)
    c.instance_variable_set(:@__w_members, a)
    c.instance_variable_set(:@__w_keyword, keyword_init)
    a.each do |n|
      c.define_method(n) { instance_variable_get(:@__w_values)[n] }
      c.define_method("#{n}=".to_sym) { |v| __w_set(n, v) }
    end
    c.class_eval(&b) if b
    c
  end
  class << self
    alias [] new
  end
  def self.members = __w_find(:@__w_members).dup
  def self.keyword_init? = __w_find(:@__w_keyword)
  def self.__w_find(n)
    c = self
    c = c.superclass until c.instance_variable_defined?(n)
    c.instance_variable_get(n)
  end
  def initialize(*a, **k)
    names = self.class.__w_find(:@__w_members)
    kw = self.class.__w_find(:@__w_keyword)
    h = {}
    names.each { |n| h[n] = nil }
    k = a.shift if kw && k.empty? && a.length == 1 && a[0].is_a?(Hash)
    if kw || (kw.nil? && a.empty? && !k.empty?)
      raise ArgumentError, "wrong number of arguments (given #{a.length}, expected 0)" unless a.empty?
      bad = k.keys - names
      raise ArgumentError, "unknown keywords: #{bad.join(", ")}" unless bad.empty?
      k.each { |n, v| h[n] = v }
    else
      a += [k] unless k.empty?
      raise ArgumentError, "struct size differs" if a.length > names.length
      a.each_with_index { |v, i| h[names[i]] = v }
    end
    @__w_values = h
  end
  def initialize_copy(o) = (@__w_values = o.instance_variable_get(:@__w_values).dup; self)
  def __w_set(n, v)
    raise FrozenError, "can't modify frozen #{self.class}: #{inspect}" if frozen?
    @__w_values ||= members.to_h { |x| [x, nil] }
    @__w_values[n] = v
  end
  def __w_name(i)
    return i.to_sym.then { |n| @__w_values.key?(n) ? n : raise(NameError, "no member '#{n}' in struct") } if i.is_a?(Symbol) || i.is_a?(String)
    n = @__w_values.length
    raise IndexError, "offset #{i} too large for struct(size:#{n})" if i >= n
    raise IndexError, "offset #{i} too small for struct(size:#{n})" if i < -n
    @__w_values.keys[i]
  end
  def members = self.class.__w_find(:@__w_members).dup
  def to_a = @__w_values.values
  def deconstruct = @__w_values.values
  def values = @__w_values.values
  def size = @__w_values.length
  def length = @__w_values.length
  def [](i) = @__w_values[__w_name(i)]
  def []=(i, v)
    __w_set(__w_name(i), v)
  end
  def each = (return to_enum unless block_given?; @__w_values.values.each { |v| yield v }; self)
  def each_pair = (return to_enum unless block_given?; @__w_values.each { |k, v| yield k, v }; self)
  def to_h(&b) = b ? @__w_values.to_h(&b) : @__w_values.dup
  def deconstruct_keys(ks) = ks ? @__w_values.slice(*ks) : @__w_values.dup
  def values_at(*a) = to_a.values_at(*a)
  def dig(k, *r) = (v = self[k]; r.empty? || v.nil? ? v : v.dig(*r))
  def ==(o) = equal?(o) || (o.class == self.class && to_a == o.to_a)
  def __w_show
    n = self.class.name
    "#<struct #{n ? n + " " : ""}#{@__w_values.map { |k, v| "#{k}=#{v.inspect}" }.join(", ")}>"
  end
  def inspect = __w_show
  def to_s = __w_show
end
