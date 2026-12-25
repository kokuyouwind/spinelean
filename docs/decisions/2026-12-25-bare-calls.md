# 上のクラスにないメソッドの、受け手のない呼び出しを読む（2026-12-25）

## 決めたこと

`harness/ast.rb` は、受け手のない呼び出し `f` の行き先を、書いてあるクラスとその上のクラスから探す。下のクラスだけが `f` を定義する形
（いわゆるテンプレートメソッド）は、見つからずに読めなかった。`BareCallPass`（`harness/source_rewrite_lacks_bare.rb`）で読む。

| 元の形 | 扱い |
| --- | --- |
| `class Shape; def show = area; end`（`area` は下のクラスにある） | `self.area` |
| 上と同じで、ファイルに `rescue` か `NameError` があるとき | `area` を持たないクラスの値なら先に NameError を起こす |
| どこにも定義がない `zork` | `raise(NameError, "undefined local variable or method 'zork' for …")` |
| どこにも定義がない `zork(1)` | 引数を読んでから `raise(NoMethodError, "undefined method 'zork' for …")` |

`self.area` と `area` は、メソッドがあれば同じに動く（private でも呼べる）。違うのは、ないときの例外だけ
（`area` は NameError、`self.area` と `area()` は NoMethodError）。

メッセージの `for …` は、self の種類で決まる（`main`・`class Shape`・`an instance of Shape`）。self の種類は
[2026-12-25-method-places.md](2026-12-25-method-places.md) の `SelfPlace` が決める。決まらなければ書き換えない。

## 打ち間違いの警告

どこにもない名前は、書いた人の打ち間違いのことが多い。前は読めない理由として知らせていたので、`bin/spinelean check` は、例外に書き換えた
名前を行番号つきの警告で出す（`SourceRewrite.undefined_names`）。例外を `rescue` するプログラムもあるので、終了ステータスと読み方は変えない。

## 読まないとき

- `method_missing`・`define_method`・`eval`・`undef` などで、名前がどこで定義されるかが文面から決まらないファイルの、どこにもない名前
- 例外の `receiver`・`args` などを読むファイル（足した `raise` の例外は持たない）
- クラスが組み込みのクラスを継承していて、そのクラスが同じ名前を持つとき
- モジュールの中からの呼び出し（入れた先のクラスで決まるので、`ModulePass` が読む）

`area(1)` の形で、持たないクラスの値に届いたときは、これまでどおり対象外で止まる。

## 確かめ方

- `harness/bare_call_check.rb`（`make check` の `bare-call-check`）: クラスの並び・トップレベルの def・ブロックを混ぜ、
  上のクラスにないメソッドやどこにもない名前を呼んで、CRuby と意味論で比べる
- `tests/programs/bare_calls.rb`: CRuby・Spinel・意味論で比べる
