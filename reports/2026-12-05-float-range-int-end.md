# 下書き: 始まりが Float で終わりが Integer の Range を変数に入れると、終わりが Float になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階97（2026-12-05）で、Float の Range を意味論に入れて CRuby と Spinel を比べた。
> テスト: `tests/programs/spinel_bug_float_range_end.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T28。

---

## A Range with a Float begin and an Integer end turns its end into a Float once stored in a variable

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
q = 0.5..3
p q.end
p q.last
p q.max
p q.end + 1
# CRuby:  3
#         3
#         3
#         4
# Spinel: 3.0
#         3.0
#         3.0
#         4.0
```

CRuby keeps each end as it was written (`(0.5..3).end.class` is Integer). Spinel keeps the Integer when the Range literal is
the receiver (`p (0.5..3).last` prints `3`), and `p q` still prints `0.5..3`, but `q.end`, `q.last` and `q.max` return a
Float. A Range with an Integer begin and a Float end (`1..2.5`) keeps its Integer begin.
