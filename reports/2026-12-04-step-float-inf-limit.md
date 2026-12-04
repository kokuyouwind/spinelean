# 下書き: 終わりが Float の無限大の `Integer#step` が Float を渡す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階84（2026-12-04）で、終わりのない `step` を意味論に入れ、CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_step_float_inf_limit.rb`。
> 一覧: `reports/README.md` の束 T26。

---

## `Integer#step` with an infinite Float limit yields Floats

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p 1.step(1.0 / 0, 2) { |x| break x if x > 4 }
# CRuby:  5
# Spinel: 5.0
```

When the receiver and the step are Integers and the limit is `Float::INFINITY` (or `-Float::INFINITY` with a negative
step), CRuby's `num_step` treats the loop as endless and yields Integers (`1, 3, 5, ...`), the same as `1.step(nil, 2)`.
Spinel yields Floats (`1.0, 3.0, 5.0, ...`), as for an ordinary Float limit. With a finite Float limit both yield Floats
(`1.step(5.0, 2).to_a` is `[1.0, 3.0, 5.0]`), so only the infinite limit differs.
