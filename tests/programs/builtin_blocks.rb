# ブロックを取る組み込みのメソッド（docs/decisions/2026-12-24-builtin-blocks.md）
def note(x)
  puts "note #{x.inspect}"
  x
end

# ブロックを使わないメソッドに渡したブロックは動かない
h = { a: 1 }
p h.store(:b, note(2)) { raise "not called" }
p [3, 4, 5].slice(1, 2) { |x| x * 2 }
p "abc".start_with?("a") { :unused }
p "abc".upcase { :unused }

# merge のブロックは、両方にあるキーでだけ動く
stock = { apple: 3, pear: 1 }
more = [{ apple: 2 }, { fig: 7, pear: 4 }]
p stock.merge(*more) { |_, old, new| old + new }
p stock.update({ pear: 9 }) { |key, old, new| note(key); old > new ? old : new }
p stock.merge({ apple: 1 }) { break :stopped }
p stock.merge { raise "not called" }

# 既定値とブロックの両方を渡すと、既定値は評価するだけ
p stock.fetch(:apple) { |key| note(key) }
p stock.fetch(:plum) { |key| note(key) }

# 値を見て抜ける then と tap
p 5.then { |x| break :big if x > 3; x }
p [7, 8].then { |a, b| b - a }
p [7, 8].tap { |a, b| puts a + b }

# 名前を書いた send
p [3, 1, 2].send(:sort_by) { |x| -x }
p [1, 2, 3].send(:each_with_object, []) { |x, out| out << x * x }
