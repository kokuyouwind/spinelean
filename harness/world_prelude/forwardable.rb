# Forwardable（試作の読み方の前置き）
module Forwardable
  def def_instance_delegator(target, name, as = name)
    if target.is_a?(Module)
      define_method(as) { |*a, **k, &b| target.__send__(name, *a, **k, &b) }
      return as.to_sym
    end
    define_method(as) do |*a, **k, &b|
      o = self
      target.to_s.split(".").each { |t| o = t.start_with?("@") ? o.instance_variable_get(t) : o.__send__(t) }
      o.__send__(name, *a, **k, &b)
    end
    as.to_sym
  end
  def def_instance_delegators(target, *names) = names.each { |n| def_instance_delegator(target, n) unless [:__send__, :__id__].include?(n.to_sym) }
  def def_delegator(*a) = def_instance_delegator(*a)
  def def_delegators(*a) = def_instance_delegators(*a)
  def instance_delegate(h) = h.each { |ns, target| (ns.is_a?(Array) ? ns : [ns]).each { |n| def_instance_delegator(target, n) } }
  def delegate(h) = instance_delegate(h)
end
