# 段階98: Hash#group_by のブロックの例外と Float の Range の残り（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階97 の「次にやること」から選んだ。凍結した主張は変えていない。

## Hash#group_by のブロックが例外を起こす形

段階92 の `hash_uniq_blk_end` と同じ形の `hash_group_by_blk_end`（`GroupHashLemmas`）を足した。ある回でブロックが例外を起こすと
`group_by` も同じ例外で止まり、Hash の `each` の数は元に戻る。段階96 の `hash_group_by_blk_mut_inv` はこの系にした（主張は
変えていない）。本体の1回ぶんの例外の段は `group_blk_step_exc`。意味論は変えていない。

## Float の Range の残り

段階97 で意味論の対象外にしていたもののうち、CRuby の `range.c` の手順がそのまま写せる3つを入れた。

- `minmax`（ブロックなし）: CRuby の `range_minmax` は `min` と `max` を呼ぶ（繰り返さない）。Integer の Range と同じ本体
  `[self.min, self.max]`（段階47 の `enumMinmaxM "Range" true`）に渡すようにした（`frangeFallback` の例外を外した）。
  `(1.0...2.0).minmax` は `max` の TypeError になる。ブロックつきは Integer の Range と同じく対象外
- `cover?` に Range を渡す形: CRuby の `r_cover_range_p` を端が Integer か Float の Range について写した `coverRangeR`。
  `r_less` の nil（NaN）は `INT_MAX` と同じに扱う（`rLess`）。受け手が端を含み、渡した Range が含まないときに呼ぶ
  `(c...d).max` は、TypeError を nil に読み替える（`rangeEndsMax`）。Integer の Range どうしの `rangeCoverRange` と一致することを
  `coverRangeR_int` で示した。`include?`・`member?`・`===` に Range を渡すと、要素として比べるので false（`<=>` が nil）
- 始まりが Integer で終わりが Float の Range（`1..2.5`）の繰り返し: CRuby の `range_each` は始まりが Integer で終わりが
  Integer でも nil でもないとき `range_each_func` に進み、`r_less(v, e)` が負（端を含めば 0 以下）の間 `v` を渡して `succ` に
  進む。ブロックつきの `each` をこの手順（`frangeNext`）で `stepMoreO` に入れた。終わりが無限大なら止まらない（`break` で
  抜けられる）。CRuby の Range は `each` のほかの繰り返すメソッドを Enumerable から受け継ぐので、Integer の Range が組み込みで
  持つブロックつきのメソッド（`map`・`select`・`sum`・`inject` など、`rangeIterBlockNames`）も、この Range では Enumerable の
  本体に渡す（`frangeBlockFallback`）。ブロックなしの `to_a`・`uniq`・`tally` などは段階97 から本体に渡していて、`each` が
  動くようになったのでそのまま値を返す

## 意味論の対象外のまま

- `1..2.5` のブロックなしの `sum`・`count`・`size` と `first(n)`・`last(n)`（CRuby の `range_size` は Float の幅の数え方を使う。
  `first(n)` は Enumerable の本体で書けるが、`frangeSend` が名前で分けているので今回は入れなかった）
- `minmax` のブロックつき、`hash`・`eql?`、Hash のキーにすること、終わりのない Range

## 差分テスト

`tests/programs/float_range_more.rb` と `float_range_more_spec.rb` は CRuby・Spinel・意味論で一致する。

Spinel との違いを1つ新しく見つけ、`reports/2026-12-05-int-float-range-methods.md` に下書きした（束 T28、提出しない）:
`(1..2.5).sum { }`・`inject(10) { }`・`sort_by { }` が NoMethodError（回帰 `spinel_bug_int_float_range_methods.rb`）。
段階97 の `float-range-cover-range` に、意味論が扱えるようになったので回帰 `spinel_bug_float_range_cover_range.rb` を足した。
ほかに、Spinel は始まりが Float の Range を実行時の値から作ると NotImplementedError（「a Range with a Float begin decided at run
time is not supported」）になり、メソッドの引数で受けた Range の `cover?(Range)` も違う値を返すことがある。前者は Spinel が
はっきり断る制限、後者は `float-range-cover-range` と同じ根とみて、下書きは増やしていない。

## 仕様

`lean/SpinelSem/FloatRangeMoreLemmas.lean` と `Specs/FloatRangeMoreSpec.lean`（`tests/programs/float_range_more_spec.rb`）。
