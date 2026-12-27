# 組み込みのクラスの継承の残りを読む（2026-12-27）

Spinel のテストのうち 132 本は、組み込みのクラスを継承する形（`class K < Array` や、本体のある例外クラスの使い方）だけが理由で、
ファイル全体が読めなかった。形ごとに分け、読む前の書き換えで読めるものを足す。`Eval.lean` と定理の主張は変えない。

## 新しく読む形

| 元の形 | 扱い | 段 |
| --- | --- | --- |
| 本体のある例外クラスの `def self.new`・`def self.exception` | 中身を持つクラスの関数。`raise K, m` は `exception` を通す | `ErrorPass`（`ErrorMakers`） |
| `[K, L][i].new("x")`・`raise k, "x"`（クラスの値から作る） | このファイルの例外クラスかを順に見て呼び分ける関数 | 同上 |
| `e.dup`・`e.clone`・`e.exception("y")`・`raise e, "y"`・`e.freeze` | 中身のオブジェクトを写して（凍結して）、例外を作り直す | 同上・`ErrorAllocatePass` |
| 例外の `to_s`・`message`・`inspect` を、式展開・`p`・`puts`・`map(&:to_s)` などから呼ぶ形 | 例外なら中身の `to_s` を呼ぶ関数 | `ErrorPass`（`ErrorShown`） |
| `rescue M`（M は例外クラスが include したモジュール） | 例外クラスのうち、M を include したものを並べる | `ErrorPass` |
| `rescue k`・`rescue *list`・`rescue Nowhere`（どこにも定義のない定数） | `rescue Exception => t` の中で、書いた順に `k === t` を調べる。合わなければ同じ例外を投げ直す | `RescueValuePass` |
| `raise String.new("x")` | `raise "#{String.new("x")}"` | `SameFormPass` |
| クラスの関数の中の、受け手のない `superclass` と、`class C < Object` | `self.superclass`、`class C` | `SameFormPass` |
| Array・Hash・String を継承したクラスの `def [](*a) = super(*a)`・`def push(*a, b) = super(*a, b)`・`def f((a, b))` | 渡る引数の数で呼び分ける | `CorePass` |
| 同じクラスの `def to_str = self`・`to_ary`・`to_hash` | 組み込みの値のままなので、変換では呼ばれない。明示した呼び出しだけを読む | `CorePass` |
| `x.send(:f)`（f は継承したクラスのメソッドか、組み込みのメソッド） | `x.f` | `LiteralSendPass` |
| `x.instance_eval { size + self[0] }`・`x.instance_exec(1) { … }` | 受け手を書いた式。ブロックに引数か変数があれば `proc { … }.call(…)` | `CoreEvalPass` |

## 決めたこと

- `rescue` に書いた式は、先の節が合わなかったときに、書いた順に1度ずつ動く。クラスでもモジュールでもない値は TypeError、定義のない定数は NameError を、
  その場で起こす。どの節も合わないときは、受けた例外と同じオブジェクトを投げ直す
- `e.freeze` の後の `e.exception("y")` は、CRuby では写しも凍結していて FrozenError になる。FrozenError の文面を作れないので、対象外で止める
- `x.instance_eval { f }` の、引数のない名前 `f` は、受け手にないと NameError になる。受け手を書くと NoMethodError に変わるので、
  継承したクラスのどれもが持つ名前だけを読む。`f()` と書けば、どちらも NoMethodError なので読む
- `cause` を読むファイルでは、例外の写しを読まない（写しの `cause` を作れない）

## 途中で見つけて直した誤り

前からある誤り:

- 例外クラスが `message` だけを定義し直し、モジュールの中にもクラスがあるとき、`e.to_s` が `message` の結果になっていた（`NamespacePass`）

足している途中の段の誤り（main には入っていない）。どれも、ランダムな差分テストと、全プログラムの書き換えの前後の比較で見つけた:

- `[K, L][0].exception("x")` が、クラスの値から例外を作らずに、本体の `initialize` を通らない例外を返していた
- `x.instance_exec(1) { |n| second }` の NameError が NoMethodError になっていた
- 凍結した例外の `exception("y")` が、CRuby と違って新しい例外を返していた
- `raise K.new("a"), "b"` が文面を替えていなかった。`e.send(:initialize, …)`、ふつうのクラスの `def self.fail`、`e.message` を書き換えるか
  同一性で比べる形は、読まないようにした

## 効果

`make changed-programs` で main と比べて、足したテスト3本を除き、読めない→一致 48 本、読めない→対象外 14 本。違う値になったもの、一致しなくなったものはない。
この題材だけが理由で読めなかった 132 本のうち 41 本が一致した。

## まだ読めない形

`Eval.lean` を変えないと読めないもの（1〜3本ずつ）: 同じクラス・同じ文面の例外どうしの `==`、見せ方を持たないオブジェクトの FrozenError、
書き換えられる文字列を `raise` に渡して後で同一性を見る形、`e.exception(e)`、UncaughtThrowError の `tag`、ブロックつきの `each_codepoint`。

読む側で残るもの: 継承したクラスのメソッドの値（`method(:f)`・`super_method`、約9本）、自作の `each` と Enumerator・Enumerable（約4本）、
Range・Numeric を継承して深い所で使う形（約6本）、BasicObject（約4本）、`undef`・`private`・名前空間つきの継承、`full_message`、
例外クラスの `allocate` の置き換え、スタックを使い切る形（約4本。意味論に深さの上限がない）。

## 確かめ方

- `harness/core_inheritance_check.rb`（`make check` の `core-inheritance-check`）: `makers`・`rescues`・`classes` の3つの題材のランダムな差分テスト
- `make changed-programs`: 読み方の変わったプログラムを全部、CRuby と意味論で比べる
- `tests/programs/exception_makers.rb`・`rescue_values.rb`・`core_subclass_forms.rb`
