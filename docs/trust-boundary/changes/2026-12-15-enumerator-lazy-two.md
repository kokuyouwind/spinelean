# 値を2つ渡す Enumerator の lazy、Lazy の残りの段と eager、Enumerator の残り

docs/decisions/2026-12-15-enumerator-lazy-two.md

## 補題と定理

新しい補題はない。追従: LazyLemmas.lean（`builtinEnumTarget_arrLazyY` の本体を `lazyYE false` に、`arr_lazy_enumr` の証明の展開を
`lazyMkE` を通す形に）、EnumrValsLemmas.lean（`enumrValsKinds` と case のパターンに `%lazy_y2`）、EnumrSizeLemmas.lean・
RangeSizeLemmas.lean・Specs/EnumeratorChainSpec.lean（`enumrPlainSizeE` の case が1つ増え、受け手の大きさの枝が 8 番目から 9 番目に）、
EnumerableLemmas.lean（`enum_max_call` の simp に `enumMinMaxBlkE`）。

## 主張の変更

凍結した定理の主張は変えていない。内部の補題 `caseSelect_enumrVals_other`・`caseSelect_enumrVals_two`・`enumr_size_arr`・
`enumr_size_arr_body` などの、case のパターンや枝の番号を書いた主張は、表に合わせて書き換えた（意味は同じ）。

## 意味論の範囲

Lazy の段 `with_index`・`uniq`・`grep`・`grep_v`、値を2つ渡す段（`%lazy_y2`）、`eager`（`%lazy_eager`）。Enumerator の
`next_values`・`peek_values`・`with_object`・`cycle`。Enumerable の本体のブロックつき `min`・`max`（n つきも。`enumMinMaxBlkE`）。
Lazy の段とその `eager` の Enumerator の `size` は意味論の対象外にした。テストプログラム tests/programs/enumerator_lazy_two.rb・
enumerator_lazy_two_spinel_bugs.rb・enumerator_lazy_more.rb。

## 信頼する基盤

`harness/ast.rb`: Lazy の段に `with_index`・`each_with_index`・`uniq`・`grep`・`grep_v`（`LAZY_OPT_BLOCK_OPS`）、その場で回す
メソッドに `eager`（`%lazy_eager` に読む）。Lazy の段の `&:sym` を lambda の Proc にする。`next_values`・`peek_values`・`with_object` を
読む名前に足した（`harness/spinelean_hints.rb` の `with_object` の書き換えの案は消した）。
