# Proc を呼ぶときのブロックの break（docs/decisions/2026-12-29-block-shapes.md）
def each_twice(action) = action.call(2) { |x| break x * 10 if x > 2; x }
p each_twice(proc { |v, &k| k.call(v) }), each_twice(proc { |v, &k| k.call(v + 1); :end })

def nested(action, depth)
  return action.call(0) { break :bottom } if depth == 0
  [nested(action, depth - 1), action.call(depth) { |x| break x, depth }]
end
p nested(proc { |v, &k| k.call(v) }, 2)
