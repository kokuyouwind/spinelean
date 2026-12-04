# レシーバなしの呼び出しの行き先: トップレベルのメソッドの名前と、self が main でないところからの呼び出し（2026-12-04）

段階79 のあとの「コードの検証とリファクタリング」のスレッドで、信頼する基盤 `harness/ast.rb`（Ruby ソース → 意味論の AST）を
読み直して見つけた読み違いを直した。**意味論と定理は変えていない。BalasRuby として読むプログラムの範囲は狭くなる**
（これまで読んでいた形のうち、CRuby と意味論で意味が食い違うものを読まなくした）。既存のテストプログラム 394 本の読み方は変わらない。

## 問題

Ruby は、レシーバなしの呼び出し `f(...)` のメソッドを **self のクラスから順に** 探す。

- トップレベルの `def f` は Object の private メソッドになる。どのオブジェクトも `f` に応答するようになり、
  同じ名前の Kernel のメソッド（`puts`・`print`・`format` など）より先に見つかる
- CRuby は `def` を実行した時点でメソッドを定義するので、`def` より前の呼び出しは Kernel のメソッドになる
- self が main でないところ（クラスやモジュールの本体の中）では、self のクラスやその祖先・子のクラスが持つ同じ名前のメソッドが、
  Object のメソッド（トップレベルの def も Kernel の組み込みも）より先に見つかる
- CRuby の内部は、変換やフック（`to_ary`・`to_str`・`coerce`・`each`・`size` など）を「その値が応答すれば呼ぶ」形で問い合わせ、
  private でも呼ぶ。トップレベルに同じ名前を定義すると、その名前を持たない値の挙動が変わる

意味論は、トップレベルのメソッドをただの関数として扱い、`puts`・`p`・`print`・`format`・`raise`・`loop`・`block_given?`・
`proc`・`lambda` を構文（か内部のメソッド）として扱う。意味論そのものは慎重で、定義のないメソッドの呼び出しは意味論の対象外にする。
穴は、読み手（`harness/ast.rb`）が「どの読み方をしてよいか」を確かめていなかったところにあった。

## 実測した読み違い

どれも CRuby 4.0.4 と、直す前の読み方で意味論（CRuby モード）を動かした結果。いまはどれも読まない。

| プログラムの形 | CRuby | 直す前の意味論 |
| --- | --- | --- |
| トップレベルの `def puts(x); x + 1; end` と `p(puts(41))` | `42` | `41` と `nil`（組み込みの `puts` として読んだ） |
| `print("a\n")` のあとに `def print(x)` | 定義の前は Kernel の `print` | NoMethodError |
| `pp(1)` のあとに `def pp(v)` | 同上 | NoMethodError |
| トップレベルの `def block_given?; 42; end` を別のメソッドから呼ぶ | `42` | `false` |
| トップレベルの `def is_a?(c); false; end` と `5.is_a?(Integer)` | NoMethodError（private） | `true` |
| トップレベルの `def to_ary; [1, 2]; end` と `a, b = 5` | `1`・`2` | `5`・`nil` |
| トップレベルの `def initialize(x)` と、`initialize` のないクラスの `C.new(3)` | 作れる | ArgumentError |
| トップレベルの `def to_s; "top"; end` と `puts(to_s)` | `main`（main 自身の `to_s` が先） | `top` |
| クラスの `def block_given?; 42; end` を同じクラスのメソッドから呼ぶ | `42` | `false` |
| クラスの `def proc`・`attr_reader :proc`・`Struct.new(:proc, ...)` と、本体の中の `proc { ... }` | メンバーの `proc` | Proc を作る |
| モジュールの `def self.loop; 7; end` と、モジュールの関数の中の `x = loop { break }` | `7` | `nil` |
| 親のクラスのメソッドが `g` を呼び、子のクラスが `g` を定義し、トップレベルにも `def g` | 子の `g` | トップレベルの `g` |
| クラスのメソッドがトップレベルの `helper` を呼び、`helper` の中の `m` がクラスにもトップレベルにもある | クラスの `m` | トップレベルの `m` |
| トップレベルの `def name` を、モジュールの関数から呼ぶ | `Module#name`（モジュールの名前） | トップレベルの `name` |
| トップレベルの `def sum(a, b)` を、Struct の本体の `sum(x, y)` で呼ぶ | `Enumerable#sum` の ArgumentError（Spinel も同じ） | `3` |
| トップレベルの `def gcd(a, b)` を、開いた Integer の本体の `gcd(self, 4)` で呼ぶ | `Integer#gcd` の ArgumentError（Spinel も同じ） | トップレベルの `gcd` |
| トップレベルの `def cycle(n)` を、Enumerable を include したクラスの本体で呼ぶ | `Enumerable#cycle` | トップレベルの `cycle` |
| 親のクラスのメソッドが `format("%d", 1)`（`printf`・`loop` も同じ）を呼び、子のクラスが `format` を定義する | 子の `format` | 組み込みの `format` |
| クラスのメソッドがトップレベルの `helper` を呼び、`helper` の中に `format("%d", 1)`、クラスに `def format` | クラスの `format` | 組み込みの `format` |
| トップレベルの `def rewind; puts("top rewind"); end` と `e = [1, 2].each; e.rewind` | `top rewind` を出す（`rewind` は元の配列の `rewind` を、応答すれば呼ぶ） | 出さない |
| トップレベルの `def size(x)` と、Enumerable を include したクラスの `each_slice(1) { ... }` | ArgumentError（`each_slice` が `size` を引数なしで呼ぶ） | ふつうに回る |

## 決めたこと

読み手が、意味が食い違いうる形を読まないようにした。どの規則も「広めに断る」ほうに倒してある（断られたら名前を変えれば読める）。

1. **トップレベルの `def` の名前**（`top_def_name`）。次の名前は定義できない。
   - Object・Kernel・main がすでに持つメソッドの名前（public・private。`puts`・`print`・`format`・`raise`・`loop`・`proc`・`to_s`・
     `inspect`・`hash`・`is_a?`・`select`・`rand`・`initialize`・`method_missing` など）。固定した CRuby を何も読み込まずに起動して
     調べた一覧 `harness/core_methods.rb`（`CoreMethods::OBJECT`。生成物）を使う
   - Ruby が値に暗黙に問い合わせる名前と、キーワード（`TOP_RESERVED`）。意味論の `reservedMethodNames`（クラスのメンバーに
     定義させない名前）を含む
   - メソッド名の形（`METHOD_NAME`）でないもの（演算子など。これまでトップレベルでは確かめていなかった）
2. **クラス・モジュール・Struct のメンバーの名前**。レシーバなしで書くと組み込みとして読む `block_given?`・`proc`・`lambda` は、
   メンバーにも定義できない（`def`・`attr_reader`・`attr_accessor`・Struct と Data のメンバー。`puts`・`p`・`print`・`raise` は
   意味論の `reservedMethodNames` がすでに断っている）
3. **self が main でないかもしれないところからの、レシーバなしの呼び出し**（`nonmain_owner`）。
   self が main でないかもしれないところは、クラス・モジュールの本体と Struct.new・Data.define のブロックの中、そして、
   そこから（直接か、ほかのトップレベルのメソッドを通して）レシーバなしで呼ばれうるトップレベルのメソッドの中。
   そこでは、呼び出しを次のどちらかとして読む前に、self のクラスが同じ名前の自前のメソッドを持ちうるかを確かめ、持ちうるなら読まない。
   - トップレベルのメソッドの呼び出しとして読むとき（`top_call_check`）
   - Kernel の組み込み（`puts`・`p`・`print`・`format`・`sprintf`・`printf`・`raise`・`loop`・`block_given?`・`proc`・`lambda`）として
     読むとき（`kernel_call_check`）

   「持ちうる」のは、このファイルのクラス・モジュール・Struct のどれかが同じ名前のメンバーかモジュールの関数を持つときと、
   このファイルで self になりうる組み込みのクラス・モジュール（開いた Integer・Float・String、Struct、Data、Enumerable・Comparable を
   include したクラス、モジュール自身の Module）が Object より手前でその名前を持つとき（`CoreMethods::SELF_CLASSES`。生成物）。
   どのクラスのオブジェクトが self になるかは追わない。クラスの中で、そのクラス（と祖先・include したモジュール）のメンバーを
   レシーバなしで呼ぶ形は、これまでどおり `self.m(...)` として読む（これは self のクラスで探すので食い違わない）

### 取り下げたもの

段階39・49・51 の「同じ名前のメソッドをファイルの中で定義していれば、Ruby と同じくそちらを呼ぶ」のうち、**トップレベルに
`print`・`format`・`sprintf`・`printf`・`raise`・`loop` を定義し直す形** は読まなくなった（定義の前の呼び出しが Kernel のメソッドに
なるなど、意味論の「ただの関数」と合わない）。クラスのメンバーとモジュールの関数に同じ名前を定義する形は、これまでどおり読む
（そのクラスの中ではメンバーとして呼び、3 の検査がほかの場所の組み込みの呼び出しを見張る）。この形を使うテストプログラムはなかった。

### 広めに断っているところ（読めるはずなのに読まない形）

- self のクラスを追わないので、たとえばクラス A が `format` を定義していると、関係のないクラス B の中の組み込みの `format(...)` も読まない
- トップレベルのメソッドがクラスの中から呼ばれうるかどうかは、名前だけで見る（呼び出しの到達は追わない）
- Ruby が暗黙に問い合わせる名前（`size`・`each`・`call` など）は、実際に問い合わせる操作を使っていなくても、トップレベルには定義できない

## Ruby が値に暗黙に問い合わせる名前を実測する

`TOP_RESERVED` のうち「暗黙に問い合わせる名前」は、手で数え上げると漏れる（はじめの版は `rewind`・`size` を落としていて、
上の表の最後の2行のとおり実際に食い違った）。そこで、固定した CRuby で実測して確かめるようにした。

- `harness/implicit_calls_probe.rb`: Object に `respond_to_missing?`（いつも false）と `method_missing`（記録して super）を置き、
  意味論が組み込みの値に持つメソッド（`SpinelAst::RECEIVER_SENDS`）と演算子を、52 種類の値（Integer・Float・String・Symbol・nil・
  真偽値・Array・Hash・Range・Proc・Struct・Data・ユーザーのクラス・例外・Enumerator・多倍長・無限大・NaN）と引数 0〜3 個・
  ブロック 12 通りの組み合わせで総当たりし、構文の形（多重代入・ブロックの引数の分解・式展開・`puts`・`p`・`print`・`format`・
  `raise`・`rescue`・`&`・`case/when`・範囲・添字・Struct と Data の `new` など）も流して、「持っていないのに問い合わせられた名前」を集める。
  2つのメソッドは既定と同じ結果を返すので、操作の挙動は変えない。約 3 秒
- `make check` の `tables-check` が毎回これを流し、見つかった名前がどれもトップレベルに定義できない名前
  （`TOP_RESERVED` か `CoreMethods::OBJECT`）であることを確かめる。いまは 18 個:
  `begin`・`call`・`coerce`・`each`・`exception`・`infinite?`・`integer?`・`rewind`・`size`・`succ`・`to_a`・`to_ary`・`to_f`・
  `to_hash`・`to_i`・`to_int`・`to_proc`・`to_str`
- この方法では、メソッドの表を直接引く問い合わせは見えない。補いの実験 `harness/implicit_calls_define.rb`（候補の名前を全部
  Object の private メソッドとして定義し、実際に呼ばれたものを記録する。`make check` では流さない）を流し、上の 18 個のほかには
  何も出ないことを確かめた
- 値の public なメソッドを全部呼ぶ形（引数なしで起動）では、このほかに `abs`（`Float#rationalize`）・`dig`・`write`（`display`）・
  `new`・`load_iseq`・`translate` が出る。どれも意味論が持たない操作の中だけなので、`TOP_RESERVED` には入れていない
  （`tests/programs/fraction.rb` はトップレベルに `def abs(x)` を持つ）

意味論が組み込みの値に持つメソッドの名前が `RECEIVER_SENDS` に入っていることは、`Eval.lean` の文字列リテラルのうち CRuby の値が
持つメソッドの名前を拾い、`RECEIVER_SENDS` と `reservedMethodNames` のどちらにもないものがないことを、手で確かめた（機械の検査にはしていない）。

## 残るリスク

- 実測は総当たりの範囲の中でしか言えない（値 52 種類、引数は3個まで、キーワード引数は Data の `new`・`with` だけ）。
  意味論にメソッドを足したら `RECEIVER_SENDS`（`SENDS` などの表）に名前が入るので、`tables-check` がその操作も流す
- CRuby の版を上げたら `ruby harness/tables_check.rb --update` で `harness/core_methods.rb` を作り直す（`tables-check` が食い違いを知らせる）
- トップレベルの def の名前の検査は読み手だけにあり、意味論（`runTop`）にはない。`bin/balas` と差分テストは必ず読み手を通るが、
  意味論の AST を手で書けば、この検査を通らないプログラムについての定理も書ける（`FromRuby/*.lean` は生成物で、
  `make check` の `ruby-lean` が Ruby のファイルとの一致を確かめる）

## 検査とテスト

- `harness/tables_check.rb`（`make check` の `tables-check`）: `harness/core_methods.rb` が固定した CRuby と一致すること、
  `harness/ast.rb` が「意味論と同じ並び」として手で写している表（`EXC_CLASSES`・`IS_A_CLASSES`・`OPEN_CLASSES`・`GEN_NAMES`）が
  意味論の定義（`spinel-sem tables` が出す）と一致し、`TOP_RESERVED` が意味論の `reservedMethodNames` を含むこと、上の実測
- `tests/balas/receiverless_calls.rb`: 読まない形 9 か所と、`bin/balas check` が出す説明（`harness/balas_hints.rb`）
- `tests/programs/top_method_names.rb`: 読む形（Struct があっても main からだけ呼ぶトップレベルの `sum`、Struct とクラスの本体から呼ぶ
  トップレベルの `scale`）が CRuby・Spinel・意味論で一致すること
- 直す前と後の読み手で、`tests/`・`reports/`・`docs/` の Ruby のファイルとランダム差分テストの 60 本（合わせて 394 本）の
  出力（JSON か、読まない理由）が同じであること（このスレッドで確かめた。リポジトリには残していない）

## 信頼する基盤

`harness/ast.rb` に、上の規則（どの名前を定義させないか、どこで読まないか）が加わった。規則が頼る表のうち、
`harness/core_methods.rb` は生成物で `tables-check` が CRuby と照合する。`TOP_RESERVED` の「暗黙に問い合わせる名前」は
`tables-check` の実測が下から支える（実測した名前は必ず入っている）が、実測の範囲の外は手の一覧のまま。
