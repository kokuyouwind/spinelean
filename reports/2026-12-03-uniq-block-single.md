# 下書き: 要素が1つの配列の uniq が、ブロックを呼ぶ

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: BalasRuby 段階77（2026-12-03）で、意味論に Array#uniq（`rb_ary_uniq`）のブロックつきの形を足し、CRuby と Spinel で比べた。
> テスト: `tests/programs/spinel_bug_uniq_block_single.rb`。
> 一覧: `reports/README.md` の束 T22。

---

## `Array#uniq { ... }` calls the block for a one-element array

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
x = [7].uniq { |v| puts "called"; v }
p x
# CRuby:  [7]
# Spinel: called
#         [7]
```

CRuby's `rb_ary_uniq` returns a copy without calling the block when the array has at most one element
(`if (RARRAY_LEN(ary) <= 1)`). With two or more elements, both call the block once for each element.

This only matters when the block has a side effect. It may be considered an implementation detail of CRuby,
so this could be filed as a question rather than a bug.
