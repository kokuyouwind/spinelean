# 下書き: 引数なしの Enumerable#zip のブロックに、要素でなく1要素の配列を渡す

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階47（2026-12-02）で `zip` を意味論に入れるとき、CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_enum_zip_noarg.rb`（`# spinel-bug:`）。
> 一覧: `reports/README.md` の束 T12。

---

## `Enumerable#zip` without arguments yields `[x]` instead of `x`

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
(1..2).zip { |a| p a }
# CRuby:  1 2
# Spinel: [1] [2]

{ a: 1 }.zip { |a| p a }
# CRuby:  [:a, 1]
# Spinel: [[:a, 1]]
```

The same happens for a class that includes `Enumerable`. CRuby's `zip_ary` passes each tuple with `enum_yield_array`, which yields
the only element itself when the tuple has length 1 (no arguments). `Array#zip` is different: `[1, 2].zip { |a| p a }` prints
`[1]` and `[2]` in both CRuby and Spinel. This is an edge case; reporting it as a question may be enough.

Expected: yield the element itself, as CRuby does.
