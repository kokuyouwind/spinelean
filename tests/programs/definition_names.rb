# メソッドの定義のしかたの読み方（docs/decisions/2026-12-28-definition-names.md）

# alias で付けた演算子を、名前を計算して呼ぶ
class Bag
  attr_reader :items

  def initialize(*items) = @items = items

  def add(item)
    @items += [item]
    self
  end
  alias << add

  def put(index, item) = [:put, index, item]
  alias_method :[]=, :put

  def merge(other) = Bag.new(*@items, *other.items)
  alias_method "+", "merge"
end

bag = Bag.new(1)
bag << 2 << 3
p bag.items
%i[<< add].each { |name| bag.public_send(name, name) }
p bag.items, (bag + Bag.new(4)).items
p((bag[0] = :kept), bag.__send__(:[]=, 0, 5))


# トップレベルの public
def label(prefix = "<") = "#{prefix}#{self.class}"
public :label

p 1.label, nil.label("*"), bag.label
