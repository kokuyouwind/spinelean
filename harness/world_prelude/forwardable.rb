# Forwardable（試作の読み方の前置き）
module Forwardable
  def def_instance_delegator(target, name, as = name)
    define_method(as) do |*a, **k, &b|
      o = target.to_s.start_with?("@") ? instance_variable_get(target) : __send__(target)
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
