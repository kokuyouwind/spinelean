# min・max の比べる順、ブロックつきの Hash#delete、minmax の例外（2026-12-24）

CRuby と値や出力が違っていた2つと、読めなかった1つを、まとめて直した。どれも `Eval.lean` の、Ruby の式で書いた組み込みのメソッドの変更。

## `min`・`max` が `<=>` を呼ぶ順

自作の `<=>` が出力をするか、`a <=> b` と `b <=> a` の符号が逆にならないとき、呼ぶ順が見える。CRuby 4.0.4 は形によって順が違う。

| 形 | 呼ぶもの | 前の意味論 |
|---|---|---|
| 変数に入れた配列の `xs.min`・`xs.max` | `いまの最小 <=> x` | `x <=> いまの最小`（誤り） |
| `[a, b].min` と直接書いた形（引数・ブロック・`*xs`・`&.` なし） | `x <=> いまの最小` | 同じ |
| Enumerable のクラスの `min`・`max` | `x <=> いまの最小` | 同じ |
| Array と Range の `minmax`（配列はどちらの書き方でも） | `max` を先に計算し、次に `min`。どちらも `いまの最小 <=> x` | `min` が先（誤り） |

Enumerable のクラスの `minmax` は、前から CRuby と同じ、2つずつ組にして比べる順（`enumMinmaxE`）。

直接書いた形が違うのは、CRuby が配列を作らない命令（`opt_newarray_send`）にするため。要素がどれも定数の式なら、CRuby も配列を作る。

- `aryObjMinMaxE`: 変数に入れた配列の順。`Array#%obj_min`・`Array#%obj_max` の本体にした
- `harness/ast.rb` は、直接書いた形を `%lit_min`・`%lit_max` と読む（`lit_min_max?`）。ファイルに自作の `<=>` があるときだけなので、ほかのファイルの AST は
  変わらない。`aryLitMinMaxM` は、最初の要素が数・文字列・Symbol・配列ならふつうの `min`・`max` に渡し、ほかは前からの順で比べる
- `minmax`（`enumMinmaxM`）は `max` を先に計算する

`(...2.5).minmax` の例外が CRuby と違っていた（`min` の RangeError になっていた。正しくは `max` の TypeError）のも、最後の変更で直った。

## ブロックつきの `Hash#delete`

意味論の対象外で止まっていた。`hashDeleteBlkM` は、凍った Hash なら先に FrozenError にし（キーの `hash` も呼ばない）、
キーがあればブロックなしの `delete` を呼び、なければブロックにキーを渡した値を返す。

## 確かめたこと

- `tests/programs/min_max_order.rb`・`hash_delete_block.rb` は CRuby・Spinel・意味論で一致。`minmax_order_spinel_bugs.rb` は Spinel だけ違う
  （ファイルに `minmax`・`sort`・`[*xs]` があると、Spinel の `xs.min` は受け手と引数が逆になる。報告候補の下書きにした）
- `hash_delete_frozen_key.rb`（キーの `hash` が例外を出す）は CRuby と意味論で一致。Spinel はコンパイルを断る
- 乱数のテスト `harness/generator_check.rb --kind mixin` に、クラスごとに違う `<=>` の `min`・`max`・`minmax` を入れた
- 定理の主張は変えていない（`arr_minmax_call`・`arr_minmax_strs_call`・`frange_minmax_call` は、証明だけ直した）

## まだ読めないもの

- `min(n)`・`max(n)`・`sort` に、出力などをする `<=>` を使う形（比べる組と順が libc の `qsort_r` で決まる）
- ほかのクラスのオブジェクトが混ざる配列の `min`・`max` の、比べられないときの例外
