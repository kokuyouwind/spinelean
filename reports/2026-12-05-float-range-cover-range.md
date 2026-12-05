# 下書き: Float の Range の `cover?` に Range を渡すと、まるごと入っていても false になる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階97（2026-12-05）で、Float の Range を意味論に入れて CRuby と Spinel を比べた。
> 意味論は Float の Range の `cover?(Range)` を対象外にしているので、回帰テストはない。
> 一覧: `reports/README.md` の束 T28。

---

## `Range#cover?` with a Range argument returns false on a Float Range

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
p (1.0..2.0).cover?(1.0..1.5)
p (1..2).cover?(1.0..1.5)
# CRuby:  true
#         true
# Spinel: false
#         true
```

`(1.0..2.0).cover?(1.0..1.5)` should be true because `1.0..1.5` lies inside `1.0..2.0`. With an Integer receiver Spinel
already gives true.
