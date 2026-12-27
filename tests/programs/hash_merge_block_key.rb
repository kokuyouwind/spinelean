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
