# クラスを定義する前に動く is_a?・case・クラスの値（NameError。docs/decisions/2026-12-24-binary-keys-symbols.md）
def a(v)
  case v
  in Later then 1
  in [LM => x] then 3
  else 2
  end
end
p((a(1) rescue $!.message))
module LM; end
class Later; include LM; end
p a(1), a(Later.new)
def b(v) = [v.is_a?(LN), v.is_a?(LS)]
p((b(1) rescue $!.message))
LS = Struct.new(:q)
p((b(1) rescue $!.message))
module LN; end
p b(LS.new(1))
def c(v) = (print("x"); v).is_a?(LZ)
c(2) rescue puts "NE"
class LZ; def me = self.is_a?(LZ); end
p LZ.new.me, c(3)
def value = Early
def same(v) = Early === v
p((value rescue $!.message), (same(1) rescue $!.message))
class Early; end
p value, same(Early.new), same(1)
