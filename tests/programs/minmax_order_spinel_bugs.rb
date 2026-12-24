# spinel-bug: reports/2026-12-24-min-order-depends-on-program.md
# minmax が `<=>` を呼ぶ順（docs/decisions/2026-12-24-eval-small-fixes.md）。CRuby 4.0.4 は max を先に計算する
class Noisy
  attr_reader :n
  def initialize(n) = @n = n
  def <=>(o)
    puts "#{n} <=> #{o.n}"
    n <=> o.n
  end
end

xs = [Noisy.new(2), Noisy.new(1), Noisy.new(3)]
puts xs.min.n
p xs.minmax.map { |v| v.n }
puts [*xs].min.n
