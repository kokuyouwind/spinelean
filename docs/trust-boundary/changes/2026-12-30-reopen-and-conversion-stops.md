# 組み込みのクラスの開き直しと、変換・演算子の書き換えをやめる条件を狭める（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-reopen-and-conversion-stops.md](../../decisions/2026-12-30-reopen-and-conversion-stops.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換え（`harness/`）。前後が CRuby で同じに動くことを信頼する。足した段は2つ。

- `source_rewrite_uncalled.rb`（`UncalledPass`）: 組み込みが、Kernel の関数（`raise`・`Array`・`puts` など、並びに書いたもの）を、Object に定義し直したものに向けて
  呼ばないこと。名前がファイルのどこにも出てこない def は、消しても動きが変わらないこと
- `source_rewrite_self_receivers.rb`（`SelfReceiverPass`）: クラスの中の `self.f(…)` と `f(…)` が、f がトップレベルの def なら同じに動くこと

判定のうち、次が増えた。

- `source_rewrite_implicit.rb`・`source_rewrite_core_equals.rb`: 組み込みの操作が `inspect`・`to_s`・`times`・`===` などを中で呼ぶ書き方の並び
- `source_rewrite_core.rb`: 開いたクラスの中のレシーバのない呼び出しは、そのクラスが名前を持てば自分のもの、親子のどのクラスも持たなければトップレベルの def に届くこと
- `source_rewrite_to_ary.rb`: String に `to_ary` があっても、`puts` のリテラル・添字1つの代入・引数1つのブロックは、それを呼ばないこと
- `source_rewrite_operators.rb`: `map`・`sum`・`each` などで使い切る Range は、`%` の受け手にならないこと
- `source_rewrite_lists.rb`: 名前がどこにも出てこないメソッドの中のコードは動かず、`=` で終わる名前の `send` はメソッドの表を変えないこと
- `source_rewrite_blank_slate.rb`: 名前が定義にしか出てこないクラスの値は作られないこと
- `source_rewrite_missing.rb`: 何かが動く前に Object に足したメソッドは、`method_missing` より先に見つかること
- `source_rewrite_visibility.rb`: 組み込みのクラスの `new` を private にしても、断られるのは `K.new` と書いた呼び出しだけで、リテラルと組み込みのメソッドは変わらないこと

main に前からあった違う値を4つ直した。

- クラスの中の `self.f(1)`（f はトップレベルの def）を NoMethodError にしていた
- Integer・Float の `to_s`・`inspect` を定義し直したファイルで、Rational・Complex・Range・例外の中の数の表示に、定義し直したものを使っていなかった。読まないか、対象外で止める
- 後に書いた def をクラスの中から変数のように呼んだときの NameError が、`"*"` という文字列や同じ名前の記号のあるファイルで NoMethodError になっていた（`EarlyNamePass`）
- `method_missing` か `to_ary` を持つクラスのあるファイルで、`instance_exec` が2つ以上の値を渡すブロックの2つめからが nil になっていた（`ast_implicit.rb`）

確かめているのは `harness/stop_condition_check.rb`・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
