# `==` を定義したオブジェクトを配列に入れて比べる。仕様の対象（docs/decisions/2026-12-27-object-identity.md）
class Label
  attr_reader :id

  def initialize(id)
    @id = id
  end

  def ==(other)
    other.is_a?(Label) && id == other.id
  end
end

def same_labels?(a, b)
  [a] == [b]
end

p same_labels?(Label.new(3), Label.new(3))
p same_labels?(Label.new(3), Label.new(4))
one = Label.new(5)
p same_labels?(one, one)
p [[Label.new(1), 10], [Label.new(2), 20]].assoc(Label.new(2))[1]
