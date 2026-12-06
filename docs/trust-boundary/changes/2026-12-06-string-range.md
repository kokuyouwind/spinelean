# 段階118: String の Range と `String#succ`・`String#upto`

docs/decisions/2026-12-06-string-range.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`walkLoop_inv`**・**`strUptoO_inv`** | String の Range の `each`・`String#upto` は、渡す文字列の並び `ss`（`StrWalk.vals`）の `j` 番目でブロックが不変条件を進めれば、受け手を返して `I ss.length` で終わる（`StringRangeLemmas.lean`） |
| **`chr_vals`**・`strWalkInit_chr`・`charSpan_succ` | 1文字どうしの Range は、文字の番号を1つずつ進めた1文字の文字列 `charSpan c k` を渡す（`StringRangeLemmas.lean`） |
| **`num_vals`**・`strWalkInit_num` | 両端が数字だけの Range（両方が1文字ではない）は、数を1つずつ進めて始まりの桁数に 0 で埋めた文字列を渡す（`StringRangeLemmas.lean`） |
| `walkLoop_congr`・`walkLoop_eventually`・`strUptoO_congr`・`strUptoO_eventually` | 評価器と翻訳の一致（`DenoteProof.lean`）のための、新しい繰り返しの fuel についての補題 |
| **`Specs.StringRangeSpec.letters_walk_call`**・**`count_nums_walk_call`** | 一般形: `(a..b).each` が渡す文字列の並び `ss`（`StrWalk.vals`）について、`letters` はそれをつないだ文字列、`count_nums` はその個数（`count_nums` は Spinel モードで個数が int64 に収まる前提）。下の2つはこの系 |
| **`Specs.StringRangeSpec.letters_call`** | `s = ""; (a..b).each { \|ch\| s += ch }; s` は1文字の `a`・`b` について文字の番号で `a` から `b` までの文字をつないだ文字列（`tests/programs/string_range_spec.rb`） |
| **`Specs.StringRangeSpec.count_nums_call`** | `n = 0; (a..b).each { \|t\| n += 1 }; n` は数字だけの `a`・`b`（両方が1文字ではない）について `max 0 (b の値 - a の値 + 1)`（`tests/programs/string_range_spec.rb`） |

## 主張の変更

凍結した主張は変えていない。`RangeEnd` に String の端を足したので、端を変数にした既存の補題のうち、String の端では成り立たない
6つに「端が String でない」前提を足した（どれも既定値 `by simp` の自動の引数で、端が具体的な数なら呼び出し側は今までどおり省ける）。
段階99 で `nil` の端を足したときと同じ形。端が数か nil の Range については、変更前と同じことを言っている。

| 補題 | 変更前 | 変更後 |
| --- | --- | --- |
| `RangeEnd.toValue_toFloat`（`FloatRangeLemmas.lean`） | `e ≠ .nil` なら `e.toValue.toFloat? = some e.toF` | 前提 `e.isStr = false` を足した |
| `frange_step_inv`（`FloatRangeLemmas.lean`） | 端が nil でない `(lo..hi).step(s) { ... }` の不変条件 | 前提 `lo.isStr = false`・`hi.isStr = false` を足した |
| `dispatch_frange_cover_range`・`dispatch_frange_include_range`・`frange_minmax_call`（`FloatRangeMoreLemmas.lean`） | 端を変数にした `cover?(Range)`・`include?(Range)`・`minmax` | 前提 `lo.isStr = false`・`hi.isStr = false` を足した |
| `dispatch_frange_fallback`（`FloatRangeLastLemmas.lean`） | `frangeFallback hi f` なら Enumerable の本体を呼ぶ | 前提 `(lo.isStr && f = "step") = false` を足した（String の Range のブロックなしの `step` は本体に渡さない） |

`frangeSend_sum`・`frange_count_endless`・`frange_count_beginless`（`EndlessRangeLemmas.lean`）は、String の Range でも成り立つように
意味論の側（`srangeSend` の `sum`）を合わせたので、主張は変えていない（証明だけ直した）。

## 意味論の範囲

- `RangeEnd.str` を足し、String の Range（両端が String か、一方が nil）を作れるようにした。String と数の組は ArgumentError
  「bad value for range」（それまでは意味論の対象外）
- `String#succ`・`next`（`strSucc`）、ブロックつきの `String#upto`、ブロックなしの `s.upto(e)`（Enumerator。2つ目の引数を渡す形は対象外）
- String の Range の `each`（`strUptoO`・`walkLoop`。`rb_str_upto_each`・`rb_str_upto_endless_each` の写し）。`map`・`to_a`・`first(n)`・
  `last(n)`・`reverse_each`・`each_slice` などは Enumerable の本体
- ブロックなしの `begin`・`end`・`exclude_end?`・`to_s`・`inspect`・`cover?`・`===`・`include?`・`member?`・`min`・`max`・`size`・`count`
  （`srangeSend`・`srangeCover`・`srangeInclude`）。要素を回すもの（`include?`・`count`・端を含まない `max`）は 100万個を越えたら対象外
- `when "a".."m"`（`RangeLit.str`）と `Range#==` の String の端
- 対象外: String の Range の `step`・`%`、`cover?(Range)`、`min`・`max` のブロックと引数
- テストプログラム: `string_range.rb`・`string_range_spec.rb`（CRuby・Spinel・意味論で一致）、`spinel_bug_string_range.rb`
  （`reports/2026-12-06-string-range.md`、T30）。手元で、でたらめな ASCII の文字列の `succ` と String の Range の `to_a`・`include?`・
  `max` を 4000 行、CRuby と意味論で比べてすべて一致した（make check には入れていない）

## 信頼する基盤

- `harness/ast.rb`: `when` の範囲のパターンで、端が String のリテラルのもの（`"a".."m"`・`"n"..`）を `RangeLit.str` に読む。レシーバつきの
  `succ` を読む（`SENDS`）。`OPEN_CLASSES` の String に `succ`・`next`・`upto` を足した（意味論の `builtinMethodNames`・`primEnumrNames` と同じ）
