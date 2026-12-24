# クラスの関数として定義した `===` を持つクラスを、any?・all?・one?・none? に渡す形（docs/decisions/2026-12-24-array-pack.md）
# spinel-bug: reports/2026-12-24-any-class-own-case-eq.md
# Spinel は、自作の `===` を呼ばずに、要素がそのクラスのものかだけを見る

class Even
  def self.===(x) = x.is_a?(Integer) && x.even?
end

p [1, 3, 4].any?(Even), [2, 4].all?(Even), [1, 2].one?(Even), [2].none?(Even)
