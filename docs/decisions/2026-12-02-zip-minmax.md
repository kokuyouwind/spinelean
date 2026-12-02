# 段階47: zip・minmax・minmax_by と、ブロックの引数の入れ子の分解（2026-12-02）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階46 の「次の候補」から、
`zip`・`minmax` と、Hash の `each_with_object` で要る `|(k, v), memo|` を入れる。`minmax_by` も同じ形なので一緒に入れた。

## 入れたもの

- `Eval.lean`: 段階44〜46 と同じく、CRuby 4.0.4 の手順を意味論の式（`Expr`）で書いたメソッドの本体
  - `zip(a, b, c)`（引数は 0〜3 個の配列。`enumZipM`）: Array#zip（`rb_ary_zip`）と Enumerable#zip（`enum_zip`・`zip_ary`）の2つ
  - `minmax`（`enumMinmaxM`）: Array・Range は自分の `minmax`（ブロックなしなら `[self.min, self.max]`）、Hash と include Enumerable したクラスは
    Enumerable#minmax（`minmax_i`。要素を2つずつ組にして比べる）
  - `minmax_by`（`enumMinmaxByM`。Enumerable#minmax_by の `minmax_by_i`）
  - include Enumerable したクラスには `enumZipMinmaxMethods` を写す。組み込みの Array・Range・Hash は `builtinEnumMethods` に自分の版を先に置き、
    `enumFallback` の名前に `zip`・`minmax`・`minmax_by` を足した
- `harness/ast.rb`: `zip`・`minmax`・`minmax_by` を Enumerable の名前に足した。ブロックの引数の入れ子の分解 `|(k, v), memo|` を、
  その位置の引数を名前 `%d<i>` で受け取り、本体の前に多重代入 `k, v = %d<i>` を置く形に読み替える（信頼する基盤）
- テスト: `tests/programs/zip_minmax.rb`、`tests/programs/score_pairs.rb`（定理の対象。`Specs/ScorePairs.lean`、全体の出力の定理）

## 決めたこと

- **Array#zip は、はじめに引数の配列を受け手の長さまで写す**（CRuby の `take_items` は `rb_ary_subseq(arg, 0, len)`）。そのため、ブロックの中で
  引数の配列を書き換えても見えず、受け手が伸びたあとの引数の要素は nil。受け手は毎回いまの長さを読み直す（`Array#each` と同じ）
- **Enumerable#zip（Range・Hash・include Enumerable したクラス）は、引数の配列をそのまま読む**（`zip_ary`）。引数がなければ、ブロックに
  1要素の配列でなく要素そのものを渡す（`enum_yield_array`）。Array#zip は1要素の配列を渡す
- zip の引数が配列でない（Range など。CRuby は `each` で集める）ものと、4つ以上の引数は意味論の対象外
- ブロックつきの `minmax`（CRuby は Enumerable#minmax の `minmax_ii`）は意味論の対象外。Array#minmax は Array#min・max を使うので、
  要素が Integer の配列だけ（それ以外は今の Array#min・max と同じく意味論の対象外）
- Enumerable#minmax・minmax_by の `<=>` の呼び方（組の中の `last <=> x`、`x <=> min`、`y <=> max` の順）と、nil のときの ArgumentError は
  CRuby の `OPTIMIZED_CMP` と同じ（段階44 の `cmpChkE`）
- **入れ子の分解は ast.rb の読み替え**。`|(k, v)|` の位置には配列でない値が来てもよく（`k` が値、`v` が nil）、これは多重代入 `k, v = x` と同じ。
  k・v は Prism の locals（ブロックの中だけの変数）なので、外の同じ名前の変数は書き換えない（`%d<i>` もブロックの中だけの変数にする）。
  入れ子の中の入れ子と `*` は読まない。proc・lambda の引数の分解はまだ読まない
- 組み込みの `each`・`map` などに引数が2つ以上のブロックを渡すと、配列を1つ渡すときは今までどおり意味論の対象外（`blockO`）。
  `|(a, b), c|` を `map` に渡す形もこれに当たる。`each_with_object`・`inject`・`each_with_index` と、`yield` で呼ばれるブロックでは使える

## Spinel との差（reports/ に下書き。提出はしていない）

- `reports/2026-12-02-zip-arg-not-copied.md`（束 T10）: Array#zip のブロックの中で引数の配列を書き換えると、Spinel は書き換えた値を渡す。
  受け手が伸びたあとも引数の要素を渡す（`tests/programs/spinel_bug_zip_arg_copy.rb`）
- `reports/2026-12-02-enum-zip-noarg-yields-array.md`（束 T12）: 引数なしの Enumerable#zip のブロックに、Spinel は1要素の配列を渡す
  （`tests/programs/spinel_bug_enum_zip_noarg.rb`）

## 次の候補

組み込みの `each`・`map` などに `|a, b|` のブロックを渡して配列を分ける形（`blockO` で配列1つを分ける。多くの補題が `blockO` を使うので影響を調べてから）、
`zip` の一般の仕様、ブロックつきの `minmax`・`min(n)`、入れ子の中の入れ子と `*` の分解。
