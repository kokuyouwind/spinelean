# Data（試作の読み方の前置き）
class Data
  def self.define(*a, &b)
    c = Class.new(self)
    c.instance_variable_set(:@__w_members, a)
    a.each { |n| c.define_method(n) { instance_variable_get(:@__w_values)[n] } }
    c.define_singleton_method(:new) do |*x, **k|
      unless x.empty?
        ns = __w_find(:@__w_members)
        raise ArgumentError, "wrong number of arguments (given #{x.length}, expected #{ns.empty? ? 0 : "0..#{ns.length}"})" if x.length > ns.length
        x.each_with_index { |v, i| k[ns[i]] = v }
      end
      super(**k)
    end
    c.class_eval(&b) if b
    c
  end
  def self.[](*a, **k) = new(*a, **k)
  def self.members = __w_find(:@__w_members).dup
  def self.__w_find(n)
    c = self
    c = c.superclass until c.instance_variable_defined?(n)
    c.instance_variable_get(n)
  end
  def initialize(**k)
    names = self.class.__w_find(:@__w_members)
    miss = names - k.keys
    raise ArgumentError, "missing keyword#{miss.length > 1 ? "s" : ""}: #{miss.map(&:inspect).join(", ")}" unless miss.empty?
    bad = k.keys - names
    raise ArgumentError, "unknown keyword#{bad.length > 1 ? "s" : ""}: #{bad.map(&:inspect).join(", ")}" unless bad.empty?
    h = {}
    names.each { |n| h[n] = k[n] }
    @__w_values = h
    freeze
  end
  def members = @__w_values.keys
  def to_h(&b) = b ? @__w_values.to_h(&b) : @__w_values.dup
  def deconstruct_keys(ks) = ks ? @__w_values.slice(*ks) : @__w_values.dup
  def with(**k) = k.empty? ? self : (raise ArgumentError, "wrong number of arguments (given 1, expected 0)" unless k.keys.all?(Symbol); self.class.new(**@__w_values.merge(k)))
  def ==(o) = equal?(o) || (o.class == self.class && to_h == o.to_h)
  def __w_show
    n = self.class.name
    "#<data #{n ? n + " " : ""}#{@__w_values.map { |k, v| "#{k}=#{v.inspect}" }.join(", ")}>"
  end
  def inspect = __w_show
  def to_s = __w_show
end
