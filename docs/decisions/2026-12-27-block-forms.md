# ブロックと yield の残りを読む（2026-12-27）

Spinel のテストのうち、ブロックの渡し方と受け取り方だけが理由で読めないものは、数え直すと 161 本あった。本数の多い形から、
読む前の書き換えで読む。`Eval.lean` と定理の主張は変えない。

## 新しく読む形

| 元の形 | 扱い | 段 |
| --- | --- | --- |
| 値にしたクラスの `k.new(…) { … }`・`k.new(…, &b)` で、ほかの段が読めないもの | ブロックをグローバル変数に入れて呼び、`initialize` の最初の文で受け取る | `HandedBlockPass` |
| モジュールのメソッドとクラスの関数の `&b`、ブロックを使うメソッドへの `super`、proc の中の `yield` | 同じ | `HandedBlockPass` |
| ブロックを受け取る Proc（`\|v, &b\|`）と `f.call(x) { … }` | 同じ。`&b` のない Proc も、はじめに変数を空にする | `ProcBlockPass` |
| `Array.new(n, &b)`・`Array.new(n, v) { … }`・`Hash.new(&b)`・`Hash.new(5) { … }`・`proc(&b)`・`loop(&b)` | `harness/library_sources/block_calls.rb` の関数を呼ぶ | `BlockCallPass` |
| `s.scrub { \|x\| … }`・`s.scrub!(&b)` | 同じ。正しくないバイトの並びの分け方を Ruby で書く | `BlockCallPass` |
| 代入し直す `&b` があるメソッドの `yield` と `block_given?` | 渡されたブロックを、はじめに別の変数へ移す | `YieldCallPass` |
| `def f(n, g = -> { n += 1 })` のような proc の既定値 | `*args` で受けて、本体のはじめに入れる | `KeywordBoxPass` |

## グローバル変数で渡す理由

引数を1つ足して渡すと、引数の数の例外の文と、`*r` で受ける並びが変わる。グローバル変数なら、引数の並びはそのままでよい。
ほかのメソッドにブロックが届かないように、次の決まりを守る。

- 変数に入れるのは、最後の引数を計算した後。引数の計算の中で呼ぶメソッドには見えない
- 同じ名前のメソッドは、ブロックを使わないものも全部、最初の文で変数を空にする。中で呼ぶメソッドには渡らない
- 呼び出しの後の `ensure` でも空にする。引数の数が合わない例外のときに残らない
- 既定値の計算がほかのメソッドを呼ぶ def、`Thread`・`Fiber`・`method_missing`・`require` などがあるファイル、Symbol や文字列で名前を使うメソッドは書き換えない
- 渡すブロックは Proc になる。`break` があるものと、書き換えないメソッドの `yield` があるものは断る

## 見つけて直した誤り

どれもこの変更の途中の版の誤りで、検査で見つかった。

- `Hash.new(0, &b)` で b が nil のとき、引数の数の例外にしていた（ランダムな差分テスト）
- 受け手のない `blk { 5 }` を `blk` に書き換えると、ない名前の例外が NoMethodError から NameError に変わる（`make changed-programs`）
- `&x` の x が `to_proc` を持つオブジェクトのとき、変換せずに渡していた。Proc・Method・nil のほかは対象外で止める（同上）
- `require` したクラスの `new` は変数を見ないので、ブロックが届かなかった（同上）
- 受け取った `&b` に `b ||= :to_s` のように入れ直した後も、b を Proc とみなしていた（レビュー）
- `k.new(x, &(x = 2; b))` で、引数の x より先にブロックの式を計算していた（レビュー）
- 引数の既定値に `block_given?` がある def は、受け取る前に答えることになるので書き換えない（レビュー）
- 既定値の `PR[1]` が Proc を呼ぶと、外側のブロックをその Proc が受け取る余地があった（違う値になる例は見つかっていない）。既定値が Proc を呼びうる def は書き換えない（レビュー）
- `block_given?.to_s` を、括弧のない `!x.nil?.to_s` に置き換えていた（レビュー）

## 読まないままの形

- `merge`・`update`・`merge!` のブロックが、Hash を書き換えるか、`hash`・`eql?` を定義したキーを使うもの（約 18 本）。比べる回数と、
  くり返しの途中の書き換えが見えるので、Ruby で書いた関数では同じにならない。`Eval.lean` に、ブロックを受け取る `merge` を足す必要がある
- 値を1つ渡すところと2つ渡すところがある、自作の Enumerable の each（5 本）。`{ |x| … }` に渡る値が、呼ぶメソッドで変わる
- `send(:initialize) { … }`（4 本）、`fetch` のブロックと `hash` の定義（4 本）、`at_exit` と、ブロックの中の `$!`（3 本）
- `freeze` のあるファイルの、ブロックのない `sort_by!`・`map!`（5 本）、`parameters` のあるファイルの `_1`（3 本）、`break` のあるブロックを渡す
  `f.call { … }`（2 本）、終わりのない Range の `slice_before`（2 本）、式の途中の `Struct.new(…) { … }` など、1〜2 本ずつの形

## 効果

読めない 6216 本のうち、main と比べて 40 本が読めるようになって CRuby と一致し、対象外で止まっていた 3 本も一致した。ほかに 16 本は、読めるが途中で
対象外で止まる（そこまでの出力は同じ）。違う値になったもの、一致しなくなったものはない。

## 確かめ方

- `harness/block_form_check.rb`（`make check` の `block-form-check`）: 上の形を混ぜたランダムな差分テスト
- `make changed-programs`: 読み方の変わったプログラムを全部、CRuby と意味論で比べる
- `tests/programs/block_forms.rb`・`proc_block_parameters.rb`・`gift_tag.rb` と、その仕様 `lean/SpinelSem/Specs/GiftTag.lean`
