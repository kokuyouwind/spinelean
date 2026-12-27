# object_id どうしの比較（docs/decisions/2026-12-27-reflection-calls.md）
class Node
  attr_accessor :link
end

a = Node.new
b = Node.new
a.link = b
p a.object_id == b.object_id, a.link.object_id == b.object_id

id = a.object_id
a = b
p a.object_id == id, a.object_id == b.object_id

xs = [1, 2]
ys = xs
p xs.object_id == ys.object_id, xs.object_id == xs.dup.object_id

# 動かなかった代入の変数は nil で、nil の番号とは違う
none = nil
seen = none.object_id if xs.empty?
puts seen == none.object_id ? "same" : "different"
