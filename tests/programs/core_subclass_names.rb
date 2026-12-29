# 組み込みを継承したクラスの name、キーワードで渡す Hash、変数の instance_eval（docs/decisions/2026-12-30-core-reopen-more.md）

class Param < String
  attr_accessor :name
end

a = Param.new("1")
a.name = "id"
p a, a.name, a.class.name

class Store < Hash
  def initialize(source)
    super()
    source.each_pair { |k, v| self[k.to_s] = v }
  end
end

s = Store.new(a: 1, b: (puts "seen"; 2))
p s, s.instance_eval { size }, s.instance_eval { keys }
p Store.new({ "x" => 3 })
