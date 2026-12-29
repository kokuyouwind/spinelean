# 組み込みのクラスの開き直しと継承の残りを、もう一度減らす（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-core-reopen-more.md](../../decisions/2026-12-30-core-reopen-more.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

どれも、読む前の文面の書き換え（`harness/`）。前後が CRuby で同じに動くことを信頼する。書き換えの段は足していない。判定のうち、次が増えた。

- `source_rewrite_implicit.rb`:
  - 組み込みが値の `name`・`new`・`instance_variables`・`respond_to?` を聞くのは、クラス・例外・時差を表すもの、`pp`・`Marshal`、変換のメソッドを探すときだけと見ること
  - `Enumerator#+` は、意味論がいつも対象外で止めること
  - 文面の演算子や `each` の受け手が、書いた値のクラスから決まり、そのクラスで定義し直してあれば、組み込みの操作は動かないこと
- `source_rewrite_core.rb`:
  - 計算した名前が、足した名前のどれかになったら対象外で止めること
  - 1つのモジュールを親子でないいくつもの組み込みのクラスに include したとき、本体が self のクラスによらない文面なら、1つの関数で代わりになること
  - トップレベルの def と同じ名前のメソッドが開いたクラスにあっても、レシーバのない呼び出しがクラスの外にしかなければ、トップレベルの def に届くこと
  - `instance_eval` のブロックが、足した名前を self に呼ばず、インスタンス変数にも触らなければ、書き換えに関わらないこと
  - Object に足した名前を、並びにない組み込みのクラス（`Encoding`・`Binding` など）が自分で持つなら、その値を作る書き方のあるファイルは読まないこと
- `source_rewrite_core_subclass.rb`: キーワードを取らない initialize に渡した `k: v` は、最後の引数の Hash になること
- `source_rewrite_core_evals.rb`・`source_rewrite_method_table.rb`・`source_rewrite_own_names.rb`: 止める条件を、関わりのあるクラスだけに狭めた

main に前からあった違う値を3つ直した。Object に `to_h` などを足したファイルで、Data の値にも Object のメソッドを呼んでいた。開いたクラスのメソッドの中の `self.puts(x)` を、
レシーバのある呼び出しとして NoMethodError にしていた（いまは読まない）。
`dup` などの定義を足しただけで読む文面では、後に書いた def の NameError の条件（`EarlyNamePass`）がまだ付いていないのに、付いたものとして読んでいた（`harness/ast.rb`）。

確かめているのは `harness/core_reopen_check.rb`（`--kind more`）・`harness/changed_programs.rb`・`harness/rewrite_mix_check.rb`。
