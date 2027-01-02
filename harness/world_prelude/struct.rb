# Struct（試作の読み方の前置き）
class Struct
  include Enumerable
  # 組み込みの `Class#new`。`Struct.new` が作ったクラスの `new` と `[]` が使う
  class << self
    alias __w_new new
  end
  def self.new(*a, keyword_init: nil, **k, &b)
    named = a.empty? || a[0].is_a?(Symbol) ? nil : a.shift
    a = __w_names(a)
    raise TypeError, "no implicit conversion of #{named.class} into String" unless named.nil? || named.is_a?(String)
    raise NameError.new("identifier #{named} needs to be constant", named, receiver: self) unless named.nil? || named.match?(/\A[A-Z]/)
    c = Class.new(self)
    c.instance_variable_set(:@__w_members, a)
    c.instance_variable_set(:@__w_keyword, keyword_init && true)
    class << c
      def new(*a, **k, &b) = __w_new(*a, **k, &b)
      alias [] new
      def members = __w_find(:@__w_members).dup
      def inspect = __w_keyword_shown? ? "#{super}(keyword_init: true)" : super
      def keyword_init? = __w_find(:@__w_keyword)
    end
    # Struct を継承したクラスの `new` でさらに作ったクラスでは、上のクラスのメンバーは位置で読み書きする
    a.each_with_index do |n, i|
      c.define_method(n) { __w_values.key?(n) ? __w_values[n] : __w_values.values[i] }
      c.define_method("#{n}=".to_sym) { |v| __w_set(__w_values.key?(n) ? n : __w_values.keys[i], v) }
    end
    const_set(named.to_sym, c) if named
    c.class_eval(&b) if b
    c
  end
  def self.__w_names(a)
    a = a.map do |n|
      raise TypeError, "#{n.inspect} is not a symbol nor a string" unless n.is_a?(Symbol) || n.is_a?(String)
      n.to_sym
    end
    __w_stop("a member named like a method the prelude uses") if a.any? { |n| %i[class hash freeze frozen? members to_h to_a values length inspect is_a? equal? instance_variable_get instance_variable_set respond_to? dup].include?(n) }
    a.each_with_index { |n, i| raise ArgumentError, "duplicate member: #{n}" if a.index(n) != i }
    a
  end
  def self.__w_keyword_shown? = __w_find(:@__w_keyword) == true
  def self.__w_find(n)
    c = self
    c = c.superclass until c.instance_variable_defined?(n)
    c.instance_variable_get(n)
  end
  def __w_sized? = false
  def initialize(*a, **k)
    names = self.class.__w_find(:@__w_members)
    kw = self.class.__w_find(:@__w_keyword)
    h = {}
    names.each { |n| h[n] = nil }
    k = a.shift if kw && k.empty? && a.length == 1 && a[0].is_a?(Hash)
    if kw || (kw.nil? && a.empty? && !k.empty?)
      raise ArgumentError, "wrong number of arguments (given #{a.length + (k.empty? ? 0 : 1)}, expected 0)" unless a.empty?
      k = k.to_h { |n, v| [n.is_a?(String) ? n.to_sym : n, v] }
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
  def initialize_copy(o) = (@__w_values = o.__w_values.dup; self)
  # 自分の `initialize` が `super` を呼ばなければ、値はどれも nil
  def __w_values = @__w_values || self.class.__w_find(:@__w_members).to_h { |n| [n, nil] }
  def __w_set(n, v)
    raise FrozenError, "can't modify frozen #{self.class}: #{inspect}" if frozen?
    @__w_values ||= __w_values
    @__w_values[n] = v
  end
  def __w_name(i)
    return i.to_sym.then { |n| __w_values.key?(n) ? n : raise(NameError.new("no member '#{n}' in struct", i, receiver: self)) } if i.is_a?(Symbol) || i.is_a?(String)
    raise TypeError, "no implicit conversion from nil to integer" if i.nil?
    raise RangeError, "float #{i.nan? ? "NaN" : i > 0 ? "Inf" : "-Inf"} out of range of integer" if i.is_a?(Float) && !i.finite?
    i = i.to_i if i.is_a?(Float)
    i = i.to_int if !i.is_a?(Integer) && i.respond_to?(:to_int)
    raise TypeError, "no implicit conversion of #{true.equal?(i) || false.equal?(i) ? i : i.class} into Integer" unless i.is_a?(Integer)
    raise RangeError, "integer #{i} too #{i > 0 ? "big" : "small"} to convert to 'int'" if i.abs > 2147483647 && i.abs < 9223372036854775807 && i != -2147483648
    raise RangeError, "bignum too big to convert into 'long'" if i.abs >= 9223372036854775807
    n = __w_values.length
    raise IndexError, "offset #{i} too large for struct(size:#{n})" if i >= n
    raise IndexError, "offset #{i} too small for struct(size:#{n})" if i < -n
    __w_values.keys[i]
  end
  def members = self.class.__w_find(:@__w_members).dup
  def to_a = __w_values.values
  def deconstruct = __w_values.values
  def values = __w_values.values
  def size = __w_values.length
  def length = __w_values.length
  def [](i) = __w_values[__w_name(i)]
  def []=(i, v)
    __w_set(__w_name(i), v)
  end
  def each = (return to_enum unless block_given?; __w_values.keys.each { |k| yield __w_values[k] }; self)
  # `each` を定義し直しても、値を直接見る
  def select = (return to_enum(:select) unless block_given?; r = []; __w_values.keys.each { |k| v = __w_values[k]; r << v if yield v }; r)
  def filter = (return to_enum(:filter) unless block_given?; r = []; __w_values.keys.each { |k| v = __w_values[k]; r << v if yield v }; r)
  def each_pair = (return to_enum(:each_pair) unless block_given?; __w_values.keys.each { |k| yield [k, __w_values[k]] }; self)
  def to_h(&b) = b ? __w_values.to_h(&b) : __w_values.dup
  def deconstruct_keys(ks)
    return __w_values.dup if ks.nil?
    raise TypeError, "wrong argument type #{ks.class} (expected Array or nil)" unless ks.is_a?(Array)
    h = {}
    return h if ks.length > __w_values.length
    ks.each do |k|
      raise TypeError, "no implicit conversion from nil to integer" if k.nil?
      raise TypeError, "no implicit conversion of #{true.equal?(k) || false.equal?(k) ? k.inspect : k.class} into Integer" unless k.is_a?(Symbol) || k.is_a?(String) || k.is_a?(Integer)
      return h unless k.is_a?(Integer) ? k >= -__w_values.length && k < __w_values.length : __w_values.key?(k.to_sym)
      h[k] = k.is_a?(Integer) ? __w_values.values[k] : __w_values[k.to_sym]
    end
    h
  end
  def values_at(*a)
    a.each do |i|
      __w_stop("values_at of a large Range") if i.is_a?(Range) && [i.begin, i.end].any? { |x| x.is_a?(Integer) && x.abs > 2**62 }
      next if i.is_a?(Range)
      raise TypeError, "no implicit conversion of #{i.class} into Integer" if i.is_a?(Symbol) || i.is_a?(String)
      __w_name(i.to_i) if i.is_a?(Integer) || i.is_a?(Float)
    end
    a.flat_map { |i| i.is_a?(Range) && i.begin.is_a?(Integer) && i.begin < -__w_values.length ? raise(RangeError, "#{i} out of range") : __w_values.values.values_at(i) }
  end
  def dig(k, *r)
    v = if k.is_a?(Symbol) || k.is_a?(String) then __w_values[k.to_sym]
        elsif k.is_a?(Integer) || k.is_a?(Float) then __w_values.values[k]
        else self[k]
        end
    return v if r.empty? || v.nil?
    raise TypeError, "#{v.class} does not have #dig method" unless v.respond_to?(:dig)
    v.dig(*r)
  end
  def eql?(o) = equal?(o) || (o.class == self.class && __w_values.values.eql?(o.__w_values.values))
  def hash = __w_values.values.hash
  def ==(o) = equal?(o) || (o.class == self.class && __w_values.values == o.__w_values.values)
  def __w_show
    n = self.class.name
    return "#<struct #{n}>" if __w_values.empty?
    "#<struct #{n ? n + " " : ""}#{__w_values.map { |k, v| "#{k.match?(/\A[[:alpha:]_][[:alnum:]_]*\z/) ? k : k.inspect}=#{v.inspect}" }.join(", ")}>"
  end
  def inspect = __w_show
  def to_s = __w_show
end
