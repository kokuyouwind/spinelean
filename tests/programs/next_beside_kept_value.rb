# lean-out-of-model: cruby spinel
# `each` が渡した配列を持ち続け、受け取った側がそれを変える形。止まった Fiber は同じ配列を見るが、初めから回し直す意味論が作るのは
# 別の配列なので、対象外で止める（docs/decisions/2026-12-29-blockless-enumerable.md）
class Basket
  include Enumerable

  def each
    items = []
    yield items
    yield items.size
  end
end

e = Basket.new.to_enum
p e.next
p e.next
e = Basket.new.to_enum
e.next << :apple
p e.next
