# 下書き: `Integer#==` の右辺が Comparable のオブジェクトのとき、右辺の `==` を呼ばない

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階43（module の関数と include Comparable）の差分テストを書いたときに見つけた。
> テスト: `tests/programs/comparable_spinel_bugs.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T14（Comparable の端の違い）。

---

## `Integer#==` with a Comparable object on the right does not call the object's `==`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
class V
  include Comparable
  attr_reader :n
  def initialize(n)
    @n = n
  end
  def <=>(other)
    puts "called"
    other.is_a?(V) ? @n <=> other.n : 0
  end
end
puts 1 == V.new(1)
# CRuby:  called
#         true
# Spinel: false
```

CRuby's `Integer#==` (`num_equal`) calls `y == x` when `y` is not a Numeric, so `Comparable#==` and the user's `<=>` run.
Spinel returns `false` without calling them. `1 != V.new(1)` differs in the same way (it is `!(1 == V.new(1))`).
