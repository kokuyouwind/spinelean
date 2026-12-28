# ブロックつきの sum は、足せない値が出たところで例外になり、後のブロックを呼ばない
def tried
  p yield
rescue TypeError => e
  puts e.message
end
tried { [1, 2].sum { |x| p x; [x] } }
tried { [1, 2].sum(0.5) { |x| p x; nil } }
tried { (1..3).sum { |x| p x; x == 2 ? {x => x} : x } }
tried { {a: 1, b: 2}.sum { |k, v| p k; k == :a ? v : "s" } }
tried { [[1], 2].sum }
