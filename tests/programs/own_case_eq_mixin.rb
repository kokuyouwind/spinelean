# モジュールに書いた `===` を include したクラスが使う形（docs/decisions/2026-12-24-array-pack.md）

module M
  def ===(x) = true
end
class C
  include M
end
p(C.new === 1)

module Both
  def ===(x) = true
  def self.===(x) = false
end
class D
  include Both
end
p(D.new === 1, Both === D.new)
