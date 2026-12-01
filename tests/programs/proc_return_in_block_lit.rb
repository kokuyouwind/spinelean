# lean-out-of-model: spinel
# 段階16: &blk に渡すブロックの中で作った proc の return は、ブロックを書いたメソッドから戻る（CRuby と Spinel で同じ）。
# Lean の Spinel モードは、Proc の本体の中で作る proc の return を対象外にする（proc_return_nested.rb の差があるため）。
# &blk に渡すブロックと `proc { }` は意味論では同じ Proc なので、こちらも対象外になる
def apply(x, &b)
  b.call(x) + 1
end
def in_block_lit
  apply(1) { |y| p = proc { return y + 90 }; p.call }
  4
end
puts in_block_lit

