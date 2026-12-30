# 例外の中身と Range の残りの形（2026-12-30）

## 困りごと

Spinel のテストのうち、例外の中身を読む形で 52 本、Range の形で 35 本が止まっていた。理由は1〜数本ずつに分かれ、大きくは次の4つだった。

- **例外の `name`**: `NoMethodError#name` は、例外を起こした呼び出しを書き換えで控えられるファイルだけで読めた
- **Symbol でない札**: `catch(tag) { throw tag }` の札が文字列・数・nil・オブジェクトの形、`UncaughtThrowError#tag`・`#value`
- **Range の端と引数**: 両端のない Range、`cover?` に Range や数でない値を渡す形、`%`・`step` の数でない幅
- **ほかのメソッドに渡す Range**: `clamp`・`values_at`・`===` の、端のない Range や種類の違う端

## 決めたこと

- **`name` は、文面の名前を意味論が読む**: 組み込みが起こす NameError の文面は、引用符の中に名前を1つだけ持つ。意味論はその名前を Symbol で返す。
  プログラムが `NameError.new("…", :m)` のように作った例外では、読む側が置いた印（`%named`）の値を使う。文面と名前は関係がないため
- **名前を文字列で渡すかもしれないプログラムでは、文面の名前を Symbol と決めない**: CRuby の `send("m")` が起こす例外の `name` は Symbol だが、
  文字列を渡すと文字列のまま残る経路がある。読む側（`harness/exception_names.rb`）は、文面に書いてある名前だけを答えさせ、ほかは対象外にする
- **書き換えの段 `ErrorNamePass` を消した**: 上の形で、控えなくても読める。控える書き換えは、`send` に文字列を渡した名前を Symbol と答えることがあった
- **札は同一性で探す**: 内側の `catch` から順に、`equal?` と同じ決め方（`sameObj?`）で比べる。読むだけでは同じか決まらない文字列リテラルなどは対象外にする。
  Symbol の札は、前の定義のままにする
- **捕まえた後に札の文字列を書き換えると、CRuby の `message` は変わる**。意味論は、投げたときの文面を残す。この違いが出る形は、書き換えできる文字列の札を
  持つ `UncaughtThrowError` の `message` を、書き換えた後に読むときだけになる
- **数でない幅の `step` は、ふつうの Enumerator にする**: 回すか `size` を尋ねると、ブロックつきと同じ例外になる
- **始まりのない Range の `step`・`%` は、作る前に終わりと幅の種類を調べる**（`headlessStepErr`）: 終わりと幅が数のときだけ ArithmeticSequence になる。
  始まりがないときは、幅が 0 でも断らない。回す形は、例外の文面が幅の種類で変わるので対象外にする

## 一緒に直した誤り

どれも前から main にあった違う値。

- `(1..3) === X.new`（`X < Numeric`）は、CRuby では `coerce` を呼べず例外になる。意味論は false を返していた。対象外にした
- 両端のない Range の `step(2)` と `(..3).step("a")` は ArgumentError になる。意味論は値を返していた
- `(..3).step(0)` は例外にならない。意味論は ArgumentError にしていた
- `("a".."e").step(0.0)` は TypeError になる。意味論は「step can't be 0」にしていた
- `("b".."b").step([1]) { }` は、幅を足さないので例外にならない
- private なメソッドを断る呼び出しに `&v` を渡すとき、`v` が Proc でなければ、断る前に TypeError か `to_proc` の呼び出しになる。
  書き換えは NoMethodError を先に起こしていた。Proc・Symbol・nil のほかは対象外にした

## 考えた別の案

- 例外の値に、いつも名前を持たせる: `name` の読み方は簡単になる。例外を値で比べる補題と、出力の証明の計算が全部変わるので見送った
- 札を番号で控える書き換え: 読む側だけで済む。同じオブジェクトかどうかは動かすまで決まらないので、結局は意味論の同一性が要る

## 残り

COUNT_PLACEHOLDER

- 端が数でない Range の `each` と `sort`、`Range#step` を引数もブロックもなしで呼ぶ形
- `KeyError.new("m", key:, receiver:)`、`backtrace` の中身、`cause` を付け替える形、書き換えできる String の `message`、例外どうしの `==`
- Spinel モードの、捕まえられない数・nil の札の文面（Spinel は札を書かない）
