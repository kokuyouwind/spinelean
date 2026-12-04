# 下書き: `step(by: s)`（`to:` なし）が TypeError になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階84（2026-12-04）で、キーワード引数の `step` と終わりのない `step` を意味論に入れ、
> CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_step_by_only.rb`。
> 一覧: `reports/README.md` の束 T26。

---

## `Integer#step(by: s)` without `to:` raises TypeError

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p 1.step(by: 3).first(4)
# CRuby:  [1, 4, 7, 10]
# Spinel: no implicit conversion of Hash into Integer (TypeError)

r = 1.step(by: 2) { |i| break i * 10 if i > 6 }
p r
# CRuby:  70
# Spinel: no implicit conversion of Hash into Integer (TypeError)
```

`by:` together with `to:` works (`1.step(by: 2, to: 9).to_a` is `[1, 3, 5, 7, 9]` in both), and so do the endless forms
without keywords (`1.step.first(3)`, `1.step(nil, 2).first(3)`, `5.step { |i| break i if i > 7 }`). Only the keyword
`by:` alone seems to be taken as a positional Hash argument (the limit).

The same happens with a Float step (`1.step(by: 0.5).first(3)`; CRuby: `[1.0, 1.5, 2.0]`) and with `by: 0` and a block
(CRuby raises ArgumentError "step can't be 0"; Spinel raises TypeError).
