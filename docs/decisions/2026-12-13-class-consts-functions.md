# クラスの本体の定数・クラスの関数 `def self.f`・引数のない `private`・`Array.new(n, v)`（2026-12-13）

RubyOS（Spinel でコンパイルする Ruby 製の OS）の `lib/rubyfs.rb` を spinelean で読む試し（docs/decisions/2026-12-13-rubyos-rubyfs.md）で、
読めなかった形の多くはふつうの Ruby のクラスの書き方だった（`bin/spinelean check` で 75 か所。うち 43 か所がクラスの本体の定数）。
同じ形は RubyOS のほかのファイルにも多いので、ここで足した。サブセットに機能を足すのはおすすめで進めてよい（2026-12-02 のユーザーの判断）。

`Correct.lean` の主張の文面と凍結した主張は変えていない。

## 何をしたか

### クラスの本体の定数（`harness/ast.rb` だけ）

モジュールの本体の定数（docs/decisions/2026-12-02-module-comparable.md）と同じに読む。

- `class C ... K = e ... end` の `K = e` は、クラスの定義の直後の文 `const_set "C::K"` にする（本体の順）
- クラスの本体の中（インスタンスメソッド・クラスの関数・ブロックの中も）の `K` は、`C` の本体で代入した定数なら `const "C::K"`（字句のスコープ）。
  外からの `C::K` も `const "C::K"`
- 断るもの:
  - すぐ上のクラスたち（`class D < C`）の本体で代入した名前を `D` の中で `K` と書く形（Ruby は継承した定数を探すが、読み替えでは
    トップレベルの `K` を探してしまう）
  - 定数の式 `e` の中の、このファイルのクラスの `new` と、このファイルのクラスのメソッドの名前の呼び出し（Ruby では本体の残りの
    `def` がまだないが、読み替えでは本体の全部を定義した後に `e` を評価するので、食い違いうる）。本体でそれより後に定義する関数の
    呼び出し `C.f` も断る（Ruby では NoMethodError）。モジュールの定数の式も同じに断るようにした（これまでモジュールの `M.f` は
    断っていなかった）
  - 同じ名前の定数の2回目の代入

本体の定数は、クラスの定義の直後の文で代入するので、クラスの定義より前に `C::K` を読むと、Ruby と同じく NameError になる。

### クラスの関数 `def self.f`（`Eval.lean` と `harness/ast.rb`）

モジュールの関数と同じに扱う。

- `Eval.lean`: `ClassDef.ok` で、モジュールでないクラスも `smethods` を持てる（`MethodDef.moduleFnOk`）。`ClassDef.methodsIn` は、
  モジュールでもクラスでも `smethods` を `C.f` の名前でメソッド表の先頭に入れる（これまではモジュールだけ）
- `harness/ast.rb`: クラスの本体の `def self.f` を `smethods` に読む。`C.f(args)` と、クラスの関数の中の `self.g`・レシーバなしの `g` は
  `call "C.g"`（同じクラスの関数のとき）
- 断るもの: クラスの関数の中のインスタンス変数（クラスのインスタンス変数はまだない）、`&blk`、`def self.new`・`self.initialize`・
  `self.allocate`、同じ名前の2回目の定義。すぐ下のクラスからの `D.f`（Ruby では継承する）は、`D` が `f` を定義していないので
  これまでどおり読まない

### インスタンスメソッドの名前 `allocate`（`Eval.lean` と `harness/ast.rb`）

`reservedMethodNames` から `allocate` を外した。`Class#allocate` はクラスのメソッドで、インスタンスのメソッド `allocate` を定義しても
`C.new` は変わらない。トップレベルの `def allocate` は、これまでどおり `topReservedNames`（`harness/ast.rb` の `TOP_RESERVED`）が断る。

### 引数のない `private`（`harness/ast.rb` だけ）

クラスの本体の、引数もブロックもない `private` を読み、その後に定義したインスタンスメソッドの名前を覚える。意味論は可視性を持たないので、
その名前を self 以外のレシーバで呼ぶ形（Ruby では NoMethodError）を、どのクラスのメソッドかにかかわらず読まない。
`private` の後の `attr_reader :x`・`attr_writer :x`・`attr_accessor :x` の名前（`x`・`x=`）も private として覚える。
`b.x += 1` のような複合代入の読み書きの名前も確かめる。`[b].map(&:secret)` のようなシンボルのブロックはもともと読まない。
self のレシーバ（`self.m`）とレシーバなしは読む（Ruby 2.7 からどちらも private を呼べる）。`private :m`・`private def m` はまだ読まない。

### `Array.new(n)`・`Array.new(n, v)`（`harness/ast.rb` だけ）

`[v] * n`（`v` を省けば `nil`）に読む。どちらも同じ1つの `v` を `n` 個並べる（`v` が文字列でも、要素はみな同じオブジェクト）。
`n` が負なら、どちらも ArgumentError。評価の順が「n、v」から「v、n」に変わるので、`v` は評価しても何も起きないもの
（リテラル・定数・ローカル変数）だけにした。ブロックつきの `Array.new(n) { |i| ... }`・`Array.new(n, &f)` はまだ読まない（`Array.new with a block` で断る）。

### 文字列リテラルの `freeze`（`harness/ast.rb` だけ）

`'s'.freeze` はリテラル `'s'` に読む。意味論はリテラルの文字列を書き換えない（書き換えは意味論の対象外）ので、凍結した文字列と
区別がつかない。`frozen?` で聞く形はもともと読まない。

## 確かめたこと

- `tests/programs/class_consts_functions.rb`: 読む形（CRuby・Spinel・意味論で一致）
- `tests/spinelean/class_consts.rb`: 読まない形と、`bin/spinelean check` の説明（`harness/spinelean_hints.rb`）
- `tests/programs/rubyos_rubyfs.rb`・`rubyos_rubyfs_disk.rb`: RubyOS の `lib/rubyfs.rb`

## 残るリスク

- `Array.new(n, v)` の `v` が定数で、その定数が実行の時点でまだ代入されていないとき、Ruby は `n` を先に評価する（`n` も例外を出すなら
  例外が変わる）。定数はファイルの中で代入するものだけ読むので、起きるのは代入より前に読む書き方だけ
