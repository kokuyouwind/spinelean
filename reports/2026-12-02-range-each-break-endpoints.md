# 下書き: `break` を含む `(a..b).each` で、Range の両端の式が2回・右から評価される

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階35 のランダム差分テスト（`harness/fuzz.rb --builtins --seed 503 --count 300` の 15 番。
> 縮小後は `((3)...(p(m1(0)) % 4)).each do |i| break if false; puts(i) end` で `p` の出力が2回出た）。
> 段階34 のメソッドとは関係なく、以前からある挙動。
> 束: T8・優先度: B

---

## Range endpoints are evaluated right to left, and twice when the block has `break`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
(p(1)..p(2)).each { |i| break if false }
# CRuby: 1 2    Spinel: 2 1 2 1

(p(1)..p(2)).each { |i| next if false }
# CRuby: 1 2    Spinel: 2 1

x = (p(1)..p(3)).each { |i| break if i == 2; puts i }
# CRuby: 1 3 1    Spinel: 3 1 1
```

Ruby evaluates the begin of a Range literal before its end, once. Spinel evaluates the end first
(like the call-argument order issue, reports/2026-11-29-call-argument-evaluation-order.md), and when
the block contains `break` and the loop finishes without breaking, it evaluates both endpoints again
(perhaps to build the Range returned by `each`). Side effects and errors in the endpoints happen twice.
