# 下書き: Float が絡む終わりのない `step` にブロックを渡すと TypeError か違う値になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階84（2026-12-04）で、終わりのない `step` を意味論に入れ、CRuby と Spinel で比べた
> （`harness/arith_seq_check.rb` のランダムな差分テスト）。
> テスト: `tests/programs/spinel_bug_float_step_endless_block.rb`。
> 一覧: `reports/README.md` の束 T26。

---

## Endless `step` with a Float and a block raises TypeError or stops at once

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p(1.step(nil, 0.5) { |x| break x if x > 2 })
# CRuby:  2.5
# Spinel: can't convert nil into Float (TypeError)

p(1.0.step(nil, 2) { |x| break x if x > 2 })
# CRuby:  3.0
# Spinel: can't convert nil into Float (TypeError)

p(1.0.step { |x| break x if x > 2 })
# CRuby:  3.0
# Spinel: 1.0
```

Without a block the same sequences work (`1.step(nil, 0.5).first(3)` is `[1.0, 1.5, 2.0]` in both), and so does the endless
Integer form with a block (`5.step { |x| break x if x >= 7 }`). CRuby's `num_step` turns a nil limit into `±Float::INFINITY`
(by the sign of the step) before calling `ruby_float_step`; Spinel seems to convert the nil limit to Float directly. The last
example returns the receiver without yielding.
