# 段階40: 組み込みのクラスを開く形と継承（2026-12-02）

docs/roadmap.md の L1 のうち、「組み込みクラスを開いてメソッドを足す形」と「継承」を意味論と BalasRuby に足した
（範囲はユーザーが決定カードで「開く形と継承」を選んで承認。Struct・module の include・`rescue` の `else`・`retry` は次の段階）。
`Correct.lean` の主張の文面と凍結した主張（`DenoteCorrect`・`RunDenoteCorrect` など）は変えていない。

目的は、Spinel の `builtins/integer.rb` の `Integer#gcd`・`lcm` を、Spinel のファイルと同じ `class Integer ... end` の形のまま証明すること。
`tests/programs/int_gcd_open.rb`（`Specs/IntGcdOpen.lean`）で、`x.gcd(y)` が `Int.gcd x y`、`x.lcm(y)` が `Int.lcm x y` を返すこと、
Integer でない y で TypeError「not an integer」になることを証明した（段階39 の `int_gcd.rb` は受け手を第1引数にした書き換えだった）。

## 何をしたか

- `Syntax.lean`: `ClassDef.parent`（`class C < P` の P）
- `Eval.lean`:
  - 組み込みのクラスを開く形: `openableClasses`（Integer・Float・String）、`builtinMethodNames`・`isBuiltinMethod`、
    `ClassMember.openOk`、`primSendO`（Integer・Float・String の値への呼び出し。組み込みでない名前は `C#f` を呼ぶ）
  - 継承: ヒープの印 `HeapObj.cls C P`、`userParent`・`ancestorsH`・`classAncestorsH`・`isAVH`・`isExcClassH`、`excMarker`・`excBased`、
    `MethodDef.inheritTo`・`ClassDef.methodsIn`・`ClassDef.register`。`rescueSelect`・`RescueArm.catches` はヒープを受け取る
  - `runTop` はクラスの定義で `cd.methodsIn ms ++ ms` をメソッド表に足し、`cd.register` で印を置く
  - ヒープにあるオブジェクトへの `%alloc` は何もしない（`dispatchO`）
- `RubyM.lean`: `isAM` はヒープを見る `isAVH`、`denoteTop` は `runTop` と同じに `methodsIn`・`register`
- `DenoteProof.lean`: `primSendO_congr`・`primSendO_eventually` と、`dispatchO` の場合を足した。`StrLitSimp.lean` に
  `isBuiltinMethod "Integer" "gcd"` などを決める simp の手続き `reduceIsBuiltinMethod`（証明の項は `decide`）
- `RubyMLemmas.lean`・`FloatLemmas.lean` など: `dispatch_int`・`dispatch_str`・`dispatch_float` に「組み込みのメソッドの名前」の前提を
  足し（具体的な名前なら `decide` で自動で示す）、`dispatch_int_open` を足した。`ExcLemmas.lean` に `isAVH_reserved`・`isAVH_Integer`
- `harness/ast.rb`: `class Integer`・`class Float`・`class String` を開く形、`class C < P`、`super(args)`・`super`、自前の例外クラスの
  `raise`・`rescue`。`SpinelRun.lean`・`Print.lean`: 読み書きと再パースの検査
- テストプログラム: `open_class.rb`・`inherit.rb`・`inherit_exc.rb`・`inherit_heap.rb`・`int_gcd_open.rb`（どれも定理の対象）

## 決めたこと

### 組み込みのクラスを開く形

- 開けるのは Integer・Float・String。書けるのは `def` だけ（`attr_*`・`initialize`・インスタンス変数・`&blk` は書かない）。
  何度開いてもよい（後に書いた定義が優先）
- 足したメソッドは `Integer#gcd` の名前でメソッド表に入り、レシーバを1つ目の引数 `self` にして呼ぶ（ユーザー定義のクラスと同じ）
- **意味論が組み込みとして扱うメソッドの名前（`builtinMethodNames`）は足せない**。足すと CRuby では足したほうが呼ばれるが、意味論では
  組み込みのほうになって食い違うため。Ruby が暗黙に呼ぶ名前（`to_s`・`inspect`・`hash`・`coerce` など、`reservedMethodNames`）と
  演算子も足せない。`gcd` は CRuby の組み込みにもあるが、意味論の組み込みにはないので足せる（CRuby でも足したほうが呼ばれる）
- 呼び出し `v.f(args)`（v が Integer・Float・String）は、f が `builtinMethodNames` にあれば組み込みのメソッド、なければ `C#f` を探す。
  見つからなければ意味論の対象外（これまでも、意味論にない組み込みのメソッドは対象外だった）
- 開いたクラスの中では、足したメソッドと組み込みのメソッド（`SENDS`）をレシーバなしで呼べる（`upcase + "!"` は `self.upcase + "!"`）
- 足したメソッドにブロックを渡す呼び出しは、まだ意味論の対象外

### 継承

- `class C < P` の P は、ファイルで前に定義したクラスか、例外クラス（組み込みか、それを継承してファイルで定義したもの）。
  ユーザー定義のクラスの再オープンは、これまでどおり入れない
- **メソッドの探索**: クラスの定義を実行したとき、C のメソッドの後に、P のメソッド表の `P#m`（P が継承したものを含む）を `C#m` の名前で
  写して足す（`ClassDef.methodsIn`）。C で定義した名前が先に見つかる。ユーザー定義のクラスは再オープンできないので、定義した時点で
  写しても Ruby の探索と同じになる。initialize がなければ P のものを使う
- **`super`**: すぐ上のクラスのメソッドをレシーバを1つ目の引数にした呼び出し `P#m(self, args)` として読む（`Expr.call`。新しい AST の形は
  足していない）。引数なしの `super` は、いまのメソッドの引数をそのまま渡す。initialize の中では値を使わない文として
  `%ctor = P#initialize(%ctor, args)`（作りかけのオブジェクトを渡して受け取り直す）。ブロックを渡す `super` とブロックの中の `super` は読まない
- **ヒープに置くクラス**: C か P のどちらかが `attr_writer` などを持つとき、initialize の先頭でオブジェクトをヒープに移す。P の initialize が
  すでに移していたら、2度目は何もしない（`%alloc` をヒープのオブジェクトに呼ぶと何もしない。Ruby のプログラムからは呼べない名前）
- **`is_a?` と `rescue`**: 継承の関係はヒープの末尾の印 `HeapObj.cls C P` に置き（定数と同じ。`St` に欄を足すと多くの補題が崩れるため）、
  祖先はヒープをたどって求める（`classAncestorsH`）。`is_a?(Integer)` のように組み込みのクラスを調べるときはヒープを見ない
  （ファイルで定義したクラスは組み込みのクラスを継承できないので、結果は同じ）。これで段階39 の `Specs/IntGcd.lean` の主張は変えずに済んだ
- **自前の例外クラス**: `class AppError < StandardError; end` のように本体は空。`raise AppError`・`raise AppError, "m"`・`rescue AppError => e`・
  `e.is_a?(StandardError)`。メソッド表には呼べない印 `AppError<Exception` だけを置く（子の例外クラスの定義が親を確かめるため）
- 継承したクラスを含むプログラムは、`bin/balas add --by-spec`（文ごとの仕様）ではまだ扱わない（全体の出力の定理は作れる）

## 入れなかったもの

- Struct・Data、module の include、`rescue` の `else` と `retry`（次の段階）
- 自前の例外クラスの本体（`initialize`・メソッド）、例外の値の `e.class`
- 開いた組み込みのクラスのメソッドにブロックを渡す形、Symbol・Array・Hash などを開く形
- ユーザー定義のクラスの再オープン、`super` にブロックを渡す形

## 差分テスト

- CRuby 4.0.4・Spinel・意味論（両モード）で、上のテストプログラムがすべて一致した
