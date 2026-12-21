# ArithmeticSequence の inspect と Range#step の幅の省略（2026-12-21）

docs/coverage/features.md の「未」「一部」のうち、Integer・Float・Range の `step` と Range の `%`・`compact`・`to_set` を
意味論に入れた。どれも CRuby 4.0.4 と Spinel（3e1072e301）が同じ出力を出す。

## 決めたこと

### ArithmeticSequence の `inspect`

CRuby の `arith_seq_inspect` は、作ったときのレシーバ・メソッドの名前・書いた引数をそのまま出す
（`(1.step(10))`・`(1.step(by: 2, to: 5))`・`((1..5).%(2))`）。意味論の内部の配列 `[元のレシーバ, 始まり, 終わり, 幅, 端]` は
省いた引数を埋めた値なので、`1.step(10)` と `1.step(10, 1)` を区別できない。そこで作るときに書き方の印を Enumerator の
フィールド `@%form`（Symbol）に残し、`inspect` はその印と内部の配列から文字列を作る（`aseqShow?`）。

- 印を残すのは内部のメソッド `Enumerator#%aseq_form(t)`（ArithmeticSequence のときだけ `@%form` を書き、自分を返す）。
  `aseqMakeE` が Enumerator を作った直後に呼ぶ。内部の配列・`@%arg` は変えないので、ArithmeticSequence を回す・数える補題は
  そのまま使える
- Integer・Float の `step` は、2つ目の引数の既定値が `%v` に印をつける（`aseqOptStep`）ので、引数の数がわかる
- キーワード引数の `step` は書いた順の印（`step:to,by` など）に書き換える。`by: nil` は CRuby が `(1.step(by: ))`、Spinel が
  `(1.step)` を出すので、印を `?` にして `inspect` を意味論の対象外にする
- レシーバが Range なら括弧でくくる（`((1..5).step(2))`）

### Range#step の幅の省略

CRuby 3.4 から、数の Range の `step` は幅を省くと 1 になる（`(1..5).step` は `((1..5).step)`、`to_a` は `[1, 2, 3, 4, 5]`）。
意味論はブロックなしの `Range#step` で引数を必須にしていて ArgumentError を出していた（意味論の誤り）。既定値を足した。
ブロックつきはもともと幅を省けた。String の Range のブロックなしで幅を省いた形は、これまでどおり意味論の対象外。

### Range#%

`harness/ast.rb` は左辺が Range のリテラルの `r % s` を `step` に読んでいたが、`inspect` だけが `((1..5).%(2))` と違うので、
内部の名前 `%range_mod` に読む。本体は `step(s)` の印を `%:s` に書き換えたもの。

### Range#compact・ブロックつきの to_set

- `Range#compact` は Enumerable#compact（`enumCompactM`。Integer の Range に nil はないので `to_a` と同じ）
- Array・Range・Hash の `to_set { ... }` は空の Set に、ブロックを呼ぶたびその値を `add` する（`Set.new` と同じ。先に `map` すると、あとで書き換えた String が前の値にも映る）。Hash は組 `[k, v]` をブロックに渡す（CRuby と同じ）

## 意味論の対象外のまま

- `by: nil` のキーワード引数の ArithmeticSequence の `inspect`
- ArithmeticSequence から作った Enumerator の `inspect`（`(1..6).step(2).each_slice(2)`）は意味論では CRuby と同じ
  `#<Enumerator: ((1..6).step(2)):each_slice(2)>` になるが、Spinel は `#<Enumerator: #<Enumerator::Generator:0x...>:each>`、
  `1.step(5).map` は `#<Enumerator: [1, 2, 3, 4, 5]:map>` を出す（ArithmeticSequence を配列として作る既知の違い。報告候補の
  下書き arith-seq-array と同じ根）。テストプログラムには入れない
- Set の `to_set { ... }`、`Enumerable#tally(hash)`（Spinel が引数の Hash の型を断る）、Float の `i`・`to_c`（Spinel モードの
  Complex の部分の型の扱い）

## テスト

tests/programs/aseq_inspect.rb。
