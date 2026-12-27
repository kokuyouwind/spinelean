# 名前から定数を引く形を読む（2026-12-27）

`const_get`・`const_defined?` があるファイルは、受け手がクラスの名前1つで、親も include もないときしか読めなかった。残ると、入れ子の
クラス・モジュールをトップレベルに出す書き換え（`NamespacePass`）も止まる。文面からたどれる形を、読む前の書き換えで読む。
`Eval.lean` と定理の主張は変えない。

## 新しく読む形

| 元の形 | 扱い | 段 |
| --- | --- | --- |
| `M::N.const_get(:K)`・`C.const_get("M::K")`・`Object.const_get("A::B")` | 名前がリテラルなら、見つかる定数を直接書く | `ConstLookupPass` |
| `M.const_get(s)` で、s が `"A::B"` のような名前になるもの、親や include したモジュールの定数、第2引数の `false` | 名前で選ぶ関数の呼び出し | `ConstLookupPass` |
| `M.const_defined?(name)` | リテラルなら `true`、そうでなければ同じ形の関数 | `ConstLookupPass` |
| 本体に書いた受け手のない `const_defined?(:K)` | 囲むクラス・モジュールを受け手とする | `ConstLookupPass` |
| 値にしたクラスの `k.const_defined?(:K)` | `k.const_get(:K)` と同じ、クラスごとの場合分け | `ValueConstantPass` |
| `o.public_send(:x=, v)` | `o.__send__(:x=, v)` | `DispatchPass` |

`ConstLookupPass` は、前の `ConstGetPass` を置きかえる。

## 定数のたどり方

- 自分、include したモジュール（後に書いたものから）、上のクラスの順に、本体に直接書いた定数を並べる。第2引数が `false` でなければ、最後に Object の定数も見る。
  `"A::B"` の2つ目からは Object の定数を見ない。第2引数の `false` は、どの段にも効く
- 同じモジュールを、上のクラスと自分の両方などで include していて、祖先に同じ名前の定数があるときは、どれが先かを決めずに読まない
- 代入は右辺を計算し終えた位置、クラス・モジュールは本体の前の位置で、定数が入ったとみなす。受け手のクラスも、呼び出しの位置でもうあると
  決まるときだけ書き換える（なければ受け手で NameError になる）。値にしたクラスの `const_defined?` も、トップレベルの定数を同じように調べる
- `DATA` のように、あるかどうかがファイルや起動のしかたで変わる定数は、答えずに対象外で止める
- 条件やメソッドの中で値を入れる定数と、呼び出しより後に書いた定数は、動くときにあるかどうかが決まらない。答えずに対象外で止める。
  メソッドの中の呼び出しなら、その後に続く定義だけの文で書いた定数は、もうあるものとする
- `const_get` がモジュールを返す形は読まない。意味論はモジュールを値に持たない
- `RUBY_VERSION`・`ENV`・`Monitor` などの意味論にない定数は、`const_defined?` なら `true` と答えるか対象外、`const_get` なら対象外で止める
- 名前の形が正しくなければ `wrong constant name`、String でも Symbol でもない組み込みの値なら TypeError を起こす
- `const_missing`・`const_set`・`remove_const`・`private_constant`・`prepend`・`class_eval` などがあるファイルは書き換えない

`public_send(:x=, v)` を `o.x = v` にすると、式の値がメソッドの返す値でなく v になる。このファイルに `private`・`protected` がなければ
`__send__` と同じなので、`__send__` に直す。

## 見つけて直した誤り

前からあった読み違いが2つ見つかり、`harness/ast.rb` を直した。クラスの中にある定数と同じ名前を、トップレベルで値として書いた形で起きる。

- `module M` のあるファイルで、クラスの中に `M = 3` があると、トップレベルの `M` を NameError にしていた（CRuby はモジュールを表示する）
- クラスの中に `String = 13` があると、トップレベルの `String` を NameError にしていた

どちらも、モジュールと組み込みの定数の名前は、トップレベルで値を入れていなければ、定数として読まないことにした。

この変更の途中の版の誤りは、ランダムな差分テストと `make changed-programs` で見つかった。

- 第2引数の `false` を、`"A::B"` の2つ目から先に効かせていなかった
- 引いた定数の名前をその場に書くとき、囲むクラスに同じ名前の定数があると、そちらを指していた。`::` を付けて書く
- `Goods = Shop::Item` の後の `class Goods` を、別のクラスとして並べていた。このような開き直しがあるファイルは書き換えない
- `public_send(:timeout=, v)` を `send` に直すと、`send` を自分で持つ Socket で別のメソッドを呼んでいた。`__send__` に直す

## 可視性を後から変える形

Spinel のテストのうち、可視性が理由で読めないものは 112 本ある。代入のメソッドの `public_send` のほかは、トップレベルの `public :f`、`public :initialize`、
開き直して変える `private`、名前が実行時に決まる `private(n)`、`public_method_defined?` など、1〜3 本ずつの形に分かれるので、ここでは足さない。

## 効果

読めないテストのうち 26 本が読めるようになって CRuby と一致し、対象外で止まっていた 1 本も一致した。ほかに 6 本は、読めるが途中で対象外で止まる
（そこまでの出力は同じ）。違う値になったもの、一致しなくなったものはない（`make changed-programs`）。

## 確かめ方

- `harness/constant_lookup_check.rb`（`make check` の `constant-lookup-check`）: クラス・モジュールの入れ子と継承と include を混ぜたランダムな差分テスト
- `make changed-programs`: 読み方の変わったプログラムを全部、CRuby と意味論で比べる
- `tests/programs/constant_lookups.rb`・`constant_lookup_values.rb`・`rate_card.rb` と、その仕様 `lean/SpinelSem/Specs/RateCard.lean`
- `tests/programs/spinel_bug_const_get_runtime_path.rb`: Spinel が CRuby と違う形
