# update のブロックに渡るキーは、表にあるほう。トップレベルに同じ名前のメソッドがあっても、Hash の update を呼ぶ
# （docs/decisions/2026-12-27-merge-block-mutation.md）
def update(h, other, &blk)
  h.merge!(other, &blk)
end

a = [1]
b = [1]
h = { a => 1 }
h.update({ b => 2 }) { |k, _, v| p k.equal?(a), k.equal?(b); v }
update(h, { b => 3 }) { |k, old, v| p k.equal?(a), k.equal?(b); old + v }
p h, h.keys[0].equal?(a)

# 比べ方に入らない中身が違うキーでも、ブロックに渡るのは表にあるほう
class Seat
  attr_reader :row, :owner

  def initialize(row, owner)
    @row = row
    @owner = owner
  end

  def hash = row.hash
  def eql?(other) = row == other.row
end

seats = { Seat.new(1, :mine) => 1 }
late = { Seat.new(1, :yours) => 2 }
p seats.merge(late) { |k, _, _| k.owner }.values
seats.update(late) { |k, _, _| k.owner }
p seats.values, seats.keys.map(&:owner)
