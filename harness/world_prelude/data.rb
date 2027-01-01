# Data（試作の読み方の前置き）
class Data
  # 組み込みの `Class#new`。`Data.define` が作ったクラスの `new` と `[]` だけが使い、`Data` は `new` を持たない
  class << self
    alias __w_new new
    undef_method :new
  end
  def self.define(*a, &b)
    a = a.map do |n|
      raise TypeError, "#{n.inspect} is not a symbol nor a string" unless n.is_a?(Symbol) || n.is_a?(String)
      n.to_sym
    end
    a.each { |n| raise ArgumentError, "invalid data member: #{n}" if n.to_s.end_with?("=") }
    a.each_with_index { |n, i| raise ArgumentError, "duplicate member: #{n}" if a.index(n) != i }
    c = Class.new(self)
    c.instance_variable_set(:@__w_members, a)
    class << c
      def new(*a, **k, &b) = __w_make(*a, **k, &b)
      alias [] new
      def members = __w_find(:@__w_members).dup
      def inspect = super
    end
    a.each { |n| c.define_method(n) { __w_values[n] } }
    c.class_eval(&b) if b
    c
  end
  def self.__w_make(*x, **k, &b)
    return __w_new(**k, &b) if x.empty?
    ns = __w_find(:@__w_members)
    raise ArgumentError, "wrong number of arguments (given #{x.length + 1}, expected 0)" unless k.empty?
    raise ArgumentError, "wrong number of arguments (given #{x.length}, expected #{ns.empty? ? 0 : "0..#{ns.length}"})" if x.length > ns.length
    x.each_with_index { |v, i| k[ns[i]] = v }
    __w_new(**k, &b)
  end
  def self.__w_find(n)
    c = self
    c = c.superclass until c.instance_variable_defined?(n)
    c.instance_variable_get(n)
  end
  def self.__w_keys(k)
    return k if k.keys.all?(Symbol)
    k.to_h do |n, v|
      raise TypeError, "#{n.inspect} is not a symbol nor a string" unless n.is_a?(Symbol) || n.is_a?(String)
      [n.to_sym, v]
    end
  end
  def initialize(**k)
    names = self.class.__w_find(:@__w_members)
    given = k
    k = self.class.__w_keys(k)
    miss = names - k.keys
    raise ArgumentError, "missing keyword#{miss.length > 1 ? "s" : ""}: #{miss.map(&:inspect).join(", ")}" unless miss.empty?
    bad = given.keys.reject { |n| names.include?(n.to_sym) }
    raise ArgumentError, "unknown keyword#{bad.length > 1 ? "s" : ""}: #{bad.map(&:inspect).join(", ")}" unless bad.empty?
    h = {}
    names.each { |n| h[n] = k[n] }
    @__w_values = h
    freeze
  end
  # 自分の `initialize` が `super` を呼ばなければ、値はどれも nil
  def __w_values = @__w_values || self.class.__w_find(:@__w_members).to_h { |n| [n, nil] }
  def members = __w_values.keys
  def to_h(&b) = b ? __w_values.to_h(&b) : __w_values.dup
  def deconstruct_keys(ks)
    return __w_values.dup if ks.nil?
    raise TypeError, "wrong argument type #{ks.class} (expected Array or nil)" unless ks.is_a?(Array)
    h = {}
    return h if ks.length > __w_values.length
    ks.each do |k|
      raise TypeError, "#{k.inspect} is not a symbol nor a string" unless k.is_a?(Symbol) || k.is_a?(String)
      return h unless __w_values.key?(k.to_sym)
      h[k] = __w_values[k.to_sym]
    end
    h
  end
  def deconstruct = __w_values.values
  def with(**k)
    return self if k.empty?
    self.class.__w_new(**__w_values.merge(k))
  end
  def eql?(o) = equal?(o) || (o.class == self.class && __w_values.eql?(o.__w_values))
  def hash = __w_values.hash
  def ==(o) = equal?(o) || (o.class == self.class && __w_values == o.__w_values)
  def __w_show
    n = self.class.name
    return "#<data #{n}>" if __w_values.empty?
    "#<data #{n ? n + " " : ""}#{__w_values.map { |k, v| "#{k.match?(/\A[[:alpha:]_][[:alnum:]_]*\z/) ? k : k.inspect}=#{v.inspect}" }.join(", ")}>"
  end
  def inspect = __w_show
  def to_s = __w_show
end
