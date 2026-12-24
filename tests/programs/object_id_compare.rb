# `object_id` を、同じオブジェクトかを比べるためだけに使う形（docs/decisions/2026-12-25-small-forms.md）
class Node
  attr_accessor :to
  def initialize = @to = nil
end

def cycle?(node)
  seen = {}
  until node.nil?
    return true if seen[node.object_id]
    seen[node.object_id] = true
    node = node.to
  end
  false
end

a = Node.new
b = Node.new
a.to = b
p cycle?(a)
b.to = a
p cycle?(a)
x = +"s"
y = x
p x.object_id == y.object_id, x.object_id == x.dup.object_id
p [x, y, a].map(&:object_id).uniq.size, x.object_id.is_a?(Integer), nil.object_id
