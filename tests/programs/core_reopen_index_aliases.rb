# 別々の組み込みのクラスの `[]` を、別名に取ってから置き換える（docs/decisions/2026-12-30-core-reopen-more.md）

class Array
  alias_method :plain_at, :[]
  def [](i) = plain_at(i) || :none
end

class Hash
  alias_method :plain_at, :[]
  def [](k) = plain_at(k) || :missing
end

xs = [1, nil]
h = { a: 1 }
p xs[0], xs[1], h[:a], h[:b], "abc"[1], xs.first
