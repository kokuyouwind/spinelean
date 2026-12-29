# 小さな書き方の残りを読む（2026-12-29）

定数・代入・グローバル変数・super などの小さな書き方で止まる Spinel のテスト（166 本）を、読む側だけで減らす。`Eval.lean` と定理の主張は変えない。

## 決めたこと

| 形 | 読み方 | ファイル（`harness/`） |
| --- | --- | --- |
| `A = 1; A += 2`、`M::X \|\|= 5`、`a, M::X = 1, 2` のように、値の変わる定数 | グローバル変数にする | `source_rewrite_changed_constants.rb` |
| 途中で終わる `initialize` の `return` | 本体を1度だけ回る `while true` に入れて `break`。ブロックやループの中の `return` があれば `lambda { … }.call` で包む | `source_rewrite_init_returns.rb` |
| 最後に読んだ行 `$_`、条件に書いた `/re/`、`~/re/`、引数のない `print` | メソッドごとの局所変数 | `source_rewrite_interpreter_globals.rb` |
| `#!ruby -lan` などのスイッチ（`-n -p -l -a -0 -F -w`） | 標準入力の行を回す `while` | 同じファイル |
| `$\`、`$VERBOSE`・`$DEBUG` と別名、`$LOAD_PATH.unshift(…)` | `print` の最後の引数、ふつうのグローバル変数、引数の評価だけ | 同じファイル |
| `{ x:, y: }`、`s[i, 2] += t`、`for $g, @h in xs`、`BEGIN { … }`・`END { … }`、`# shareable_constant_value: literal` | 同じ意味の長い書き方 | `source_rewrite_short_forms.rb` |
| トップレベルの変数のオブジェクトの `o.extend(M)`、定数だけのモジュールの `include`、どこにも混ぜないモジュールの super | `def o.f = …` と印のメソッド、定数の代入、動けば止まる印 | `source_rewrite_mixed_objects.rb` |
| `(a, b), c = w` の w が `to_ary` を持つ形 | 1段ずつ変換して分ける | `source_rewrite_to_ary.rb` |
| `rescue` のある本体の `redo` | 本体を `begin … end` で包む | `source_rewrite_redo.rb` |
| パターンの `in [a, ]`（`ImplicitRestNode`）、`in ->(x) { … }` | 名前のない `*`、`===` | `ast_pattern.rb` |

Spinel のテストで、対象外か読めないから一致になったものは 62 本（230f5bec と比べた数。うち題材の 166 本から 49 本。違う値になったもの・一致でなくなったものは 0 本）。

## グローバル変数にする定数

意味論の定数は1度だけ値を入れるもので、2度目の代入は対象外で止まる。定数の表を書き換えられるようにするには `Eval.lean` を変えることになるので、
文面でどの定数かが決まるファイルだけを、グローバル変数に書き換える。次のどれかなら書き換えない。

- `const_get`・`constants`・`defined?` など、定数を名前や一覧で読むもの、`$stderr`（2度目の代入の警告が見える）がある
- はじめの代入が、必ず動くところ（トップレベルか、トップレベルのクラスの本体）に書いた、ほかのどの使うところよりも前の文でない
- 継承と include で届く同じ名前の定数があるか、内側の定数がまだないうちに外側の定数を読みうる
- 入れる値が `Class.new` などのクラス（代入した定数の名前がつく）かもしれない

## 後に書いた def を、def の中から呼ぶ形

`def a = b; a; def b = 1` は、CRuby では NameError（変数かもしれない書き方のため）、意味論では NoMethodError になっていた。トップレベルの文から
順に、呼び出しの名前だけでたどって、def より前に動きうる呼び出しを見つける。見つけたところは `$__sr_def_b ? b : raise(NameError, …)` にする。
例外の名前や受け手を読むファイルでは、例外の代わりに対象外で止める。

## 直した、前からの違う値

- 上の、後に書いた def の NameError
- `x =~ /re/` の x が nil のとき、`$~` が nil になっていた（CRuby の `NilClass#=~` は `$~` を変えない）。`$~` を読むメソッドだけ、x が nil かを先に見る
- 開き直したクラスで外側と同じ名前の定数を後から代入すると、代入の前に動いたメソッドが外側の定数を読まず NameError になっていた（読まないようにした）
- 値を2つ渡す Enumerator の `lazy` の段や、`xs.slice_when { |a, b| … }.each` のブロックが、`to_ary` か `method_missing` を持つクラスのあるファイルで、値を1つしか
  受け取らなかった
- `defined?(limit = 1)` の後の `limit` を、変数でなくメソッドの呼び出しと読んでいた（止めるようにした）
- super の行き先のメソッドを後で定義し直すと、置き換わる前の、ブロックを使うメソッドにブロックを渡さなかった（読まないようにした）

- Numeric を継承したクラスのあるファイルで、`([a, b]).max` と括弧で囲むと、`<=>` の受け手と引数が逆になっていた
- `nil?` を定義し直したファイルの Random が、足した関数の中で定義し直した `nil?` を呼んでいた（書き換えないようにした）

終わりの5つは `harness/rewrite_mix_check.rb` の新しい種で見つけた。

## 残り

- モジュールを値として使う形（`[M, nil][0]` など）、`Class#superclass`・`subclasses`・`ancestors`・`include?` を呼ぶクラスの関数の super
- 後から include するモジュールの super、条件の中の `class << K`、`singleton_methods` と一緒に使う `class << K`
- `Encoding.list`・`Gem`・`ARGF` の値、`e.name` を読む、読むだけのグローバル変数への代入
- `s[-1] <<= "e"`（`String#<<` に範囲の要素を渡す形。意味論が要る）
