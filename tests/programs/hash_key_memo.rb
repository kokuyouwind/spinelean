# 座標の Hash をキーにした覚え書き。キーは書いた順によらない
def remember(memo, x, y, v)
  memo.store({ x: x, y: y }, v)
  memo[{ y: y, x: x }]
end

memo = {}
puts remember(memo, 1, 2, "a")
puts remember(memo, 2, 1, "b")
puts remember(memo, 1, 2, "c")
p memo
