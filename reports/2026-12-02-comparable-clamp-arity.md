# 下書き: `Comparable#clamp` に引数を3つ渡すと ArgumentError でなく NoMethodError になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階43（module の関数と include Comparable）の差分テストを書いたときに見つけた。
> テスト: `tests/programs/comparable_spinel_bugs.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T14（Comparable の端の違い）。

---

## `clamp` with the wrong number of arguments on a user Comparable class raises NoMethodError

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
class V
  include Comparable
  attr_reader :n
  def initialize(n)
    @n = n
  end
  def <=>(other)
    @n <=> other.n
  end
end
puts "start"
begin
  V.new(1).clamp(V.new(0), V.new(2), V.new(3))
rescue ArgumentError => e
  puts e.message
end
# CRuby:  start
#         wrong number of arguments (given 3, expected 1..2)
# Spinel: start
#         undefined method 'clamp' for an instance of V (NoMethodError)   (exit 1)
```

`clamp` with no arguments behaves the same way (CRuby: `wrong number of arguments (given 0, expected 1..2)`).
Two-argument `clamp` works. This is likely the arity gate described at the top of `builtins/comparable.rb`
(a call whose argument count does not match the Ruby definition falls back to the old C emitter, which has no user-class case).
