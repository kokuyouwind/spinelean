# クラス・モジュールの本体の残りを読む（2026-12-27）

Spinel のテストのうち、クラス・モジュールの本体の書き方だけが理由で読めないものは、main（cfd96529）で数え直して 210 本あった。含むものは約 1800 本。
本数の多い形から、読む前の書き換えで読む。`Eval.lean` と定理の主張は変えない。

## 新しく読む形

| 元の形 | 扱い | 段 |
| --- | --- | --- |
| 値にしたクラスの定数 `k::X`・`self.class::X`・`k.const_get(:X)`・`defined?(k::X)` | 値がこのファイルのどのクラスかを `A == k` で調べ、そのクラスから見える定数を読む。見えなければ NameError、数や文字列なら TypeError（`const_get` は NoMethodError）、ほかの値は意味論の対象外 | `ValueConstantPass`（新しい段） |
| どこにも定義のない定数 `Nope`・`A::Nope`・`class C < Nope` | `raise(NameError, "uninitialized constant …")`。`Nope.f { … }` は呼び出しごと置き換える。`bin/spinelean check` は、定義が見つからないという警告を出す。上のクラスがない `class` の文は動かないので、その名前も「ない」ものとして数え直す | `MissingConstantPass`（新しい段） |
| 本体の `A, B = f`・`p(A = 1)`・`A = (B = 1)`・`A \|\|= 1` | グローバル変数に受けてから、`A = v` の文を並べる | `BodyConstantPass`（新しい段） |
| each のないクラスの `include Enumerable` | CRuby と同じ NoMethodError を起こす `each` を足す | `MixinDefaultPass`（新しい段） |
| `<=>` のないクラスの `include Comparable` | Object の `<=>`（同じオブジェクトか `==` が真なら 0、ほかは nil）を足す | `MixinDefaultPass` |
| `undef ===`・`undef dup`・`undef clone` | 今までの `undef` と同じく、NoMethodError を起こす def にする | `UndefPass` |

## 値にしたクラスの定数の探し方

継承・`include`・`prepend` の並びから定数の持ち主を決める規則は、書き換える側で作り直さない。名前のないクラスとモジュールの写しを、
文面に書いた順に開き・混ぜ・定数を入れ、`const_get` で CRuby に答えさせる。はじめは `ancestors` を順に探していたが、`prepend` した
クラスでは CRuby が自分の定数を先に見るので答えが違った（main と読み方の変わったプログラムの比較で見つかった）。

メソッドの中で読むときは、後で開くクラスの名前をまだ読めない。定義した順に比べ、クラスでない値は、後で開くクラスより前に調べる。

## 書き換えを断る条件

足した式が呼ぶ名前や、足した def・後ろに回した代入が見えるファイルでは、書き換えない（レビューで値の誤りとして見つかった）。

- `raise` を自分で定義する、または `BasicObject` を使う（足した `raise` が別のメソッドになる）
- `==`・`is_a?`・`class`・`nil?`・`include`・`prepend` を自分で定義する（値がどのクラスかと、クラスの並びを決められない）
- `method_added` がある（足した `each`・`<=>` が見える）、クラスを `freeze` する（本体の代入が例外になる）
- `defined?(k::X)` を読んだ後で、k に X が入りうる（同じ式の答えが途中で変わる）

定義は、`def` のほかに `define_method("raise")` のように文字列で名前を渡すものも数える。クラスは `k == A` でなく `A == k` で比べる。
`k` が Comparable を include したオブジェクトなら、`k == A` は自作の `<=>` を呼び、どのクラスとも等しくなりうる（マージ後の見直しで見つけた）。

## `undef dup` のあるファイルの、ほかのクラスの `dup`

`UndefPass` は `undef dup` を、NoMethodError を起こす `def dup(*)` にする。`CopyPass` は、これを自作の `dup` と数えて、ファイル全体の書き換えを
取りやめていた。この def を見分けて、ほかのクラスの `dup`・`clone` は書き換える（`tests/programs/spinel_bug_undef_copies.rb`）。

## 読まないままの形

残りは1〜3本ずつなので見送った。

- `const_get`・`ancestors`・`method` などがあるファイルの、入れ子のクラスとモジュール（約 30 本）。名前を変えて外に出すと、変えた名前が見えうる
- 同じ名前のメソッドの可視性を後から変える `private`・`protected`（約 15 本）と、Ruby が中で呼ぶ名前（`===`・`to_ary` など）の `private`
- Struct・Data と例外クラスを開き直して `initialize` や `self.new` を足す形（8本）、ブロックのない `Class.new(C)` を何度も作る形（4本）
- `def self.append_features`（3本）、モジュールの中の `initialize`（3本）、`Digest`（3本。ライブラリが要る）

`include Enumerable` したオブジェクトを Set の演算（`|`・`&`・`merge` など）に渡すと、意味論は each を呼ばずに ArgumentError にする。前からある
意味論の誤りで、`Eval.lean` を変える作業に渡した。`MixinDefaultPass` は、Set を使うファイルでは each を足さない。

## 効果

読めない・意味論の対象外だった 51 本が、CRuby・意味論で一致した（main cfd96529 と `make changed-programs` で比べた数）。違う結果になったものも、読めなくなったものもない。ほかの 11 本は読めるようになったが、意味論の対象外で止まる。

## 確かめ方

- `harness/class_body_check.rb`（`make check` の `class-body-check`）: 継承・include・prepend を混ぜたクラスの定数、どこにもない定数、
  本体の代入、each と `<=>` のないクラス、undef のランダムな差分テスト
- `make changed-programs`: main と読み方が変わったプログラムを CRuby で比べ、読めないままのファイルの書き換えの誤りが 12 本見つかった。
  上の `prepend` のほかに、後で定義するクラスの名前を先に読む誤り、`module M; class String::A` の置き場所の誤り、例外の `name` が nil になる誤り、
  `Goods = Shop::Item` の後の `class Goods` を別のクラスと数える誤りを直した
- `tests/programs/zone_fees.rb` と、その仕様 `lean/SpinelSem/Specs/ZoneFees.lean`
