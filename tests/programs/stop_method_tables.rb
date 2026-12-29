# `method_defined?` などの答え。呼ばれないメソッドの中の `send(name)`・`module_eval` と、`"#{name}="` の send は、表を変えない
class Proto
  def self.param(name) = module_eval("def #{name} = 1")
end

class Gadget < Proto
  attr_accessor :size
  def poke(name, value) = __send__(name, value)
  def fill(name) = send("#{name}=", 3)
  def label = "own" unless method_defined?(:label)
end

g = Gadget.new
g.fill(:size)
p g.size, g.label, g.instance_variable_get(:@size)
p Gadget.method_defined?(:label), Gadget.method_defined?(:nope)
p Gadget.instance_methods(false).sort
