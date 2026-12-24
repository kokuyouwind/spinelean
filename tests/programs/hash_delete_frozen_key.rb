# spinel-refuses: Hash のキーと違うクラスの値を渡すブロックつきの delete を Spinel が断る
# 凍った Hash の delete は、ブロックがあっても、キーの hash を呼ぶ前に FrozenError（docs/decisions/2026-12-24-eval-small-fixes.md）
class Key
  def hash = raise("hash called")
  def eql?(o) = true
end

h = { 1 => 2 }.freeze
begin
  h.delete(Key.new)
rescue => e
  p e.class
end
begin
  h.delete(Key.new) { puts "not called" }
rescue => e
  p e.class
end
