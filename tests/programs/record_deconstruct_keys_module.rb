# include したモジュールの deconstruct_keys・deconstruct が、組み込みのものより先に呼ばれる（docs/decisions/2026-12-24-heap-objects.md）
module M
  def deconstruct_keys(keys) = { x: 99 }
end
S = Struct.new(:x) { include M }
p S.new(1).deconstruct_keys(nil)

module N
  def deconstruct = [7]
  def deconstruct_keys(keys) = { x: 99 }
end
D = Data.define(:x) { include N }
p D.new(1).deconstruct_keys(nil)
case D.new(1)
in { x: } then p x
end
