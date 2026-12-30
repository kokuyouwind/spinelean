# ブロックに渡す値の数が文面からわからない Enumerator（docs/decisions/2026-12-30-block-and-file-stops.md）

class Picks
  def initialize(h) = @h = h
  def table = [@h, 1].first
  def select(*args, &block)
    return to_enum(:select) unless block_given?
    table.tap { |h| h.select!(*args, &block) }
  end
end

b = Picks.new({ "a" => 1, "b" => 5 })
p b.select.class
p b.select { |k, v| v > 3 }
