# Forwardable（試作の読み方の前置き）
module Forwardable
  def def_instance_delegator(target, name, as = name)
    if target.is_a?(Module)
      define_method(as) { |*a, **k, &b| target.__send__(name, *a, **k, &b) }
      return as.to_sym
    end
    ts = target.to_s.split(".")
    ts.each_with_index { |t, i| __w_stop("a delegation to an expression") unless t.match?(i == 0 ? /\A@?[a-z_][A-Za-z0-9_]*[?!]?\z/ : /\A[a-z_][A-Za-z0-9_]*[?!]?\z/) && !%w[nil true false super yield].include?(ts[0]) }
    define_method(as) do |*a, **k, &b|
      o = self
      ts.each_with_index do |t, i|
        next if i == 0 && t == "self"
        o = t.start_with?("@") ? o.instance_variable_get(t) : i == 0 || ts[0, i] == ["self"] ? o.__send__(t) : o.public_send(t)
      end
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
