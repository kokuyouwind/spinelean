# 自作のメソッドの位置（inspect・source_location）とトップレベルの @x を読む（2026-12-25）

## 決めたこと

[2026-12-25-method-values.md](2026-12-25-method-values.md) で残した2つと、読めない理由の多かったトップレベルのインスタンス変数を、
`Eval.lean` を変えずに読む。

| 元の形 | 扱い |
| --- | --- |
| `p o.method(:f)`・`m.inspect`・`"#{m}"`・`m.unbind` | `#<Method: Child(Base)#f(a, b=..., k:) file.rb:3>` の文字列を文面に書く。引数の並びは、同じ引数のメソッドを作って CRuby に聞く。ファイル名だけは実行時の `__FILE__` から取る |
| `m.source_location` | `[__FILE__, 行]`。組み込みのメソッドは CRuby に聞いた答え |
| `__FILE__` | 始めに動かすファイルの名前（下の前提） |
| `__FILE__ == $0`・`__FILE__ == $PROGRAM_NAME` | `true`。`$0` だけを読む形は読まない（Spinel のバイナリでは実行ファイルの名前になる） |
| キーワードのあるメソッドの `m.super_method.call(1, k: 2)` | `KeywordBoxPass` の目印を、`bind_call` で上のクラスのメソッドを呼ぶ形にも付ける |
| `m.super_method` の表示 | 定義したクラスだけを書く（CRuby と同じ。`Child(Base)#f` ではなく `Base#f`） |
| トップレベルの `@x`（def・ブロック・lambda の中も） | グローバル変数に替える |
| トップレベルの `self.f(…)` | `f(…)` |

行の番号は、書き換える前のファイルで同じ名前の def を探し、行が1つに決まるときだけ使う。決まらなければ、これまでどおり対象外で止まる。

### トップレベルの `@x`

前は、クラスが1つでもあるファイルの、def かブロックの中の `@x` を読まなかった。いまは、`@x` ごとに、そこの self が main かどうかを文面から決める
（`harness/source_rewrite_main_ivars.rb` の `SelfPlace`）。

- クラス・モジュールの本体、`class_eval { }`・`instance_exec { }`・`define_method { }`・`Class.new { }` の中は、main ではない
- トップレベルの def の中は、呼んだところの self になる。クラスの中や、名前が実行時に決まる呼び出し・`super`・`alias`・`&:f` から届きうる def は、
  main と決めない。そこから呼ぶ def も同じ
- `instance_exec(&b)` のように、値にしたブロックの self を替えるところがあれば、組み込みのメソッドに直接渡したブロックのほかは決めない

決められない `@x` が1つでもあれば、ファイルを変えない。

## 前提

`__FILE__` とメソッドの位置は、**読んだときと同じファイル名（パスを含む）でプログラムを始める**ことを前提にする。別の場所から別の書き方のパスで
動かすと、CRuby の表示も変わる。定理が言うのは、その名前で始めたときの出力。

## 読まないとき・対象外で止まるとき

- `require` したファイルの `__FILE__`、`__dir__`、`Proc#source_location`
- モジュールのメソッドを `bind` した値の `inspect`（固定した CRuby が異常終了する）
- `Object`・`Kernel` を開いて `@x` を使うファイル、main が値になって `instance_variable_get` などに届きうるファイル、`binding`・`eval` のあるファイル
- `defined?(@x)` をトップレベルで使うファイル（前からある `DefinedPass` が読むものを除く）

## 確かめ方

- `harness/method_value_check.rb`: 自作のメソッドにも `inspect`・`source_location`・`super_method` の表示を聞く
- `harness/bare_call_check.rb`（`make check` の `bare-call-check`）: いろいろな self のところで `@x` を読み書きする
- `tests/programs/` の `method_places.rb`・`deposit_total.rb`: CRuby・Spinel・意味論で比べる。`deposit_total.rb` には仕様の証明がある
- `bare-calls` と合わせて main と比べると、Spinel のテストと `tests/programs/` の 18,109 本のうち、CRuby と一致するようになった Spinel のテストは 60 本。
  一致しなくなったものと、出力が違うものはない（`harness/changed_programs.rb`）
