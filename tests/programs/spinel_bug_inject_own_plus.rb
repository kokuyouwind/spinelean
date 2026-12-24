# spinel-bug: reports/2026-12-24-inject-own-plus.md
# 整数を渡す `+` の呼び出しもあるプログラムで、`inject(:+)` が自作の `+` を呼ばない。
class Money
  attr_reader :yen
  def initialize(yen) = @yen = yen
  def +(other) = Money.new(@yen + (other.is_a?(Money) ? other.yen : other))
end

wallet = Money.new(2)
wallet += 1
p wallet.yen
p [Money.new(1), Money.new(2), 3].inject(:+).yen
