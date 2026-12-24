# 要素の == を呼ぶ配列のメソッド
class Item
  attr_reader :id, :note

  def initialize(id, note)
    @id = id
    @note = note
  end

  def ==(other) = other.is_a?(Item) && @id == other.id
end

def search(list, x)
  p list.include?(x), list.index(x), list.rindex(x), list.count(x)
end

def pairs
  a = Item.new(1, "one")
  b = Item.new(2, "two")
  table = [[a, 10], [b, 20]]
  p table.assoc(Item.new(2, "")).last, table.assoc(Item.new(3, ""))
  p [[10, a], [20, b]].rassoc(Item.new(1, "")).first
end

def remove(list)
  puts list.delete(Item.new(1, "")).note
  p list.size, list.delete(Item.new(1, ""))
end

list = [Item.new(1, "first"), Item.new(2, "second"), Item.new(1, "third")]
search(list, Item.new(1, "x"))
search(list, Item.new(5, "x"))
pairs
remove(list)
p Item.new(1, "a") == Item.new(1, "b"), Item.new(1, "a") != Item.new(1, "b"), Item.new(1, "a") == 1
