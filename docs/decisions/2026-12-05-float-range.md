# 段階97: Float の Range（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階96 の次の候補から選んだ。凍結した主張は変えていない。

## 背景

段階11 から Range は両端が Integer のもの（`Value.range`）だけで、`1.0..2.0` や `1..2.5` は Range を作るところで意味論の対象外だった。
段階94 の報告で、`(1.0..3.0).uniq` の TypeError や `(0.0..1.0).step(0.5)` を書くにはまず Float の Range が要ると残していた。

## 決めたこと

- 値: `Value.frange (lo hi : RangeEnd) (excl : Bool)`。端は `RangeEnd`（Integer か Float）で、少なくとも一方が Float。
  `Value.range` の型を変えると既存の証明の全部に波及するので、別の構築子にした。端を `Value` にせず専用の型にしたのは、
  端に入りうるものを Integer と Float に限るため
- 作る（`evalRange`・`mkFRange`）: CRuby の `range_init` は両端が Fixnum でなければ `lo <=> hi` を呼び、nil なら
  ArgumentError「bad value for range」。数どうしで nil になるのは NaN を含むときなので、NaN の端は ArgumentError。無限大の端はよい
- 繰り返さないメソッド（`frangeSend`）: `include?`・`member?`・`cover?`・`===`（`lo <=> v` が 0 以下で `v <=> hi` が 0 未満か 0 以下。
  Integer と Float は正確に比べる。数でない値と NaN は false）、`begin`・`first`・`end`・`last`・`exclude_end?`、`min`・`max`
  （CRuby の `range_min`・`range_max` の場合分けをそのまま写した。`(1.0...2.0).max` は TypeError「cannot exclude non Integer end value」、
  `(0.5...1).max` は TypeError「cannot exclude end value with non Integer begin value」）、`to_s`・`inspect`
- `==`・`!=`（`frangeBinOp`・`rangeEqB`）: 両端を `==` で比べ、端を含むかが同じか（CRuby の `range_eq`）。`(1..2) == (1.0..2.0)`、
  `(0.0..1.0) == (-0.0..1.0)` は true。Integer の Range どうしは今までどおり値の等しさ
- `step`: ブロックつきは段階47 の `fstepO`（`ruby_float_step`）。ブロックなしは Integer の Range と同じ本体（`begin`・`end`・
  `exclude_end?` を読む ArithmeticSequence）がそのまま動く
- 繰り返すメソッド: 始まりが Float の Range の `each` は TypeError「can't iterate from Float」。Enumerable の本体（`uniq`・`to_a`・
  `find` など）は `each` を呼ぶのでそのまま TypeError になる。Integer の Range が組み込みで持つもの（`map`・`select`・`sum`・
  `count`・`inject`・`each_with_index` など。`rangeIterBlockNames`・`rangeIterPlainNames`）と `size`・`first(n)`・`last(n)` も
  TypeError（`frangeIterErr`）。ブロックなしの `each` は Enumerator を返す（CRuby と同じく、回すまで例外にならない）
- `case/when` のパターン: `CasePat.frange`（端は `RangeLit`。Integer のリテラルか Float のリテラル）。`pat === v` は上の `cover?`

## 意味論の対象外にしたもの

- 始まりが Integer で終わりが Float の Range（`1..2.5`）を繰り返すこと（CRuby は 1, 2 を渡す）。作る・比べる・`min`・`max`・
  `step` はできる
- `cover?` に Range を渡す形（Float の Range の受け手でも、Integer の Range の受け手に Float の Range を渡しても）
- `minmax`（CRuby は `min` と `max` を呼び、繰り返さない。Enumerable の本体に渡すと TypeError になって違うので対象外にした）
- `hash`・`eql?`・`frozen?`、Hash のキーにすること、終わりのない Range、`Range#%` をリテラルでない受け手に使うこと

## 差分テスト

`tests/programs/float_range.rb`（作る・表示・include? などの比較・端の値・min・max・==・NaN の端・step・繰り返すメソッドの
TypeError・case/when）で CRuby・Spinel・意味論の出力が一致する。

Spinel との違いを3つ見つけ、`reports/` に下書きした（束 T28）。

- `float-range-int-end`: `q = 0.5..3` の `q.end`・`q.last`・`q.max` が `3.0` になる（回帰 `spinel_bug_float_range_end.rb`）
- `float-range-cover-range`: `(1.0..2.0).cover?(1.0..1.5)` が false（意味論は対象外なので回帰はない）
- `float-range-blockless-each`: ブロックなしの `each` がその場で TypeError になる（回帰 `spinel_bug_float_range_each.rb`）

## 仕様

`lean/SpinelSem/FloatRangeLemmas.lean` と `Specs/FloatRangeSpec.lean`（`tests/programs/float_range_spec.rb`）。
