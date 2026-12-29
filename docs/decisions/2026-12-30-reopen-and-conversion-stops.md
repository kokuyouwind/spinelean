# 組み込みのクラスの開き直しと、変換・演算子の書き換えをやめる条件を狭める（2026-12-30）

書き換えの段があきらめる場所（`raise GiveUp`）を1か所ずつ効かなくして動かすと、Spinel のテストが一致まで届く場所がある。
そのうち、組み込みのクラスの開き直し（`source_rewrite_core*.rb`）と、変換・演算子・メソッドの表・ないメソッドの段の 64 本を減らした。
条件は外さず、正しいと言える形にだけ狭める。読む側だけを直し、`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 |
| --- | --- |
| 組み込みを開くファイルの、`Target = String`・`def prepend`・`respond_to?` のある自作のクラス・呼ばれないメソッドだけのモジュール | 開いたクラスの値に関わらないなら、あきらめない |
| 開いたクラスの中の、レシーバのない呼び出しと、同じ名前のトップレベルの def | そのクラスが自分で持つか、持つクラスと親子でなければ、どちらを呼ぶかが決まる |
| `inspect`・`to_s`・`sum`・`times`・`Range#===` の定義し直し | 組み込みが中で呼ぶのは、そう呼ぶ書き方がファイルにあるときだけと見る |
| だれも呼ばない `private def raise`（Object・Kernel）と、`class Module` に足したメソッド | def を消す（`UncalledPass`）。ほかの段が足す `raise(…)` が、定義し直したものを呼ばないようにする |
| String に定義した `to_ary` | 値を配列に変換しうる操作が `a, b = v` だけのファイルで読む |
| クラスの関数の `[]`・`[]=` への `\|\|=`・`&&=`・`+=` | 添字を1度だけ求めて、`[]` と `[]=` の呼び出しに書き出す |
| 演算子を定義したファイルの Range | 書いた場所で map や each に使い切るなら、`%` の受け手にはならない |
| `instance_methods` という変数、自作の `load`・`method_defined?`、読まれない定数の中の `:<<` | 名前が同じだけなので、あきらめない |
| `method_defined?` などの答え | だれも呼ばないメソッドの中の `send(name)`・`module_eval` と、`send("#{name}=")` は、メソッドの表を変えないと見る |
| BasicObject を継承したクラス | 名前が定義にしか出てこなければ、値は作られない。self を使わないブロックの `instance_exec` は読む |
| Object に足したメソッドと `method_missing` | 何かが動く前に足したものは、どの値も持つので `method_missing` には来ない |
| 組み込みのクラスの `private_class_method :new` | `K.new` と書いた呼び出しだけを断る |
| `Hash.new { \|h, k\| … }` | ブロックはいつも引数を2つ受け取る |

効果（main と比べた数、足したテストを除く）: 読めない・対象外 → 一致 41 本、読めない → 対象外 1 本。違う値と、一致からの後退は 0 本。

main に前からあった誤りを4つ直した。

1つめは、クラスの中の `self.f(1)` で、f がトップレベルの def のとき、NoMethodError にしていた。
Ruby は、`self.` と書いたときだけ private のメソッドもレシーバを書いて呼べる。レシーバのない呼び出しにして読む（`SelfReceiverPass`）。

2つめは、Integer か Float の `to_s`・`inspect` を定義し直したファイルで、Rational・Complex・Range・例外の中の数を、定義し直す前の形で
表示していた（`p 2 ** -1`、`(1..2).to_s`、`RuntimeError.new(3).to_s`）。読まないか、対象外で止める。

3つめは、後に書いた def をクラスの中から変数のように呼ぶと起きる NameError が、文字列 `"*"` や同じ名前の記号がファイルにあるだけで
NoMethodError になっていた。名前を渡してメソッドを作る呼び出し（`attr_reader`・`define_method`・`Struct.new` など）だけを見るようにした。
作る名前がわからないファイルでは、対象外で止める。

4つめは、`method_missing` か `to_ary` を持つクラスのあるファイルで、`o.instance_exec(1, 2) { |a, b| … }` の b が nil になっていた。

## 残り（どれも読まないか、対象外で止まる）

- 組み込みの演算子の定義し直しで、引数の数が合わないもの・`+=` で全部の演算子に届くもの・`Integer#==` の `super`（3 本）
- `Struct` のメンバーの名前と開いたクラスの関数の名前が同じ形、`Enumerator.new`・`String.=~` の置き換え（3 本）
- 開いたクラスの中に置いた `Struct.new(*KEYS)`、`M::Float < Numeric`、prepend した initialize、継承したクラスのあるファイルの `@x`（4 本）
- クラスの本体の途中で動くマクロやブロックと `method_defined?`（5 本）
- `send(*args)` を転送する `method_missing` と Enumerable の開き直しなど、1本ずつのもの（約 8 本）

## 検査

- `harness/stop_condition_check.rb`（`make check` の `stop-condition-check`）: 狭めた条件の境目の両側を作るランダムなプログラムを、CRuby と意味論で比べる
- `tests/programs/` の `stop_*.rb` 11 本
- `make changed-programs` と、種を変えた `harness/rewrite_mix_check.rb`
