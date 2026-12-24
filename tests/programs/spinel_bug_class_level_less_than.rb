# spinel-bug: reports/2026-12-24-class-level-less-than.md
# クラスと数が混ざる変数の `<` が、クラスの `def self.<` を呼ばず TypeError になる。
class Level
  def self.<(other) = [:level, other]
end

[Level, 4].each { |k| p k < 5 }
