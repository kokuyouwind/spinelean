# BalasRuby 段階33: ふつうの Ruby を通したときの詰まりどころ（2026-12-01）

## 背景

段階32 でトップレベルの文の仕様がすべて自動になったので、ツールとして使うときの入口（ふつうに書いた Ruby を BalasRuby に通すところ）を見直した。
よくある書き方の Ruby のプログラム 17 本（`tests/balas_survey/`。単語の数え上げ、口座のクラス、シーザー暗号、行列の積、継承、rescue など）を
`bin/balas check` に通すと、そのまま通ったのは 0 本だった。見えた問題は3つ。

1. **意味論と CRuby が食い違うのに「定まる」と言うプログラムがあった**。ファイルの中で定義していないメソッドをレシーバなしで呼ぶ形
   （`format(...)`・`rand(1)`・`foo`）を `harness/ast.rb` が読み、意味論は NoMethodError にしていた。CRuby では Kernel のメソッドが動き、
   引数も括弧もない `foo` は NameError になり、Spinel はコンパイルを断る。このまま `bin/balas add` すると、CRuby の挙動と違う出力の定理ができる
2. `check` は読めないところを最初の1つしか出さず、理由も `Prism::MultiWriteNode (line 3)` のような内部の名前だった
3. クラスに `def to_s` を書くと、意味論が「class definition outside BalasRuby (reopening, builtin class or reserved method name)」とだけ言い、どの名前が理由かわからなかった

## 決めたこと

- **読み手**（`harness/ast.rb`、信頼する基盤）: ファイルの中で `def` していないメソッドをレシーバなしで呼ぶ形を `Unsupported` にする。
  意味論・定理は変えない。差分テスト（`harness/compare.rb` の 159 本）・ランダム差分テスト・定理の対象 34 本に、この形を使うものはなかった
- **まとめて知らせる**: `SpinelAst.problems` が、トップレベルの文・クラスのメンバー・文の並びの文ごとに読み、読めない文を飛ばして全部集める
  （1つの文の中では最初の1つ）。ふつうの読み込み（`SpinelAst.program`）は変えない
- **説明と書き換えの案**（`harness/balas_hints.rb`）: `Unsupported` の理由と、意味論の対象外「`C#m with n argument(s)`」を日本語の説明にし、
  いまの BalasRuby で書ける形の案を出す。案は `tests/balas/rewrites.rb` で CRuby・Spinel・意味論の一致を `make check` が確かめたものだけ
- **予約した名前のメンバー**: `bin/balas` が読んだ直後に、クラスのメンバー名を `Eval.lean` の `reservedMethodNames` と比べ（写しを持たずに
  `Eval.lean` から読む）、名前と行を出す。同じファイルで2度定義したクラスも知らせる
- **入門の手引き** `docs/balas-getting-started.md` と、調査を流し直す `harness/balas_survey.rb`（`make check` には入れない）

## 調査の結果

| | 本数 |
|---|---|
| そのまま通る | 0 / 17 |
| 案のとおりに書き換えて通る（`tests/balas_survey/rewritten/`、CRuby・Spinel・意味論で一致） | 11 / 17 |
| 機能を足さないと書けない | 6 / 17（String のメソッド・`ord`/`chr`・`each_slice`・`format`・`Struct`・`split`） |

機能を足すと効きそうなもの（含むファイルの数）: Array の `<<`（3）、String のメソッド（`split` 2・`reverse` 2・`upcase`・`downcase`・`each_char`・`ord`・`chr`）、
Symbol（2）、定数（2）、多重代入、`even?`/`odd?`、Array の `first`・`last`・`empty?`・`include?`、`upto`/`downto`、継承、rescue。
機能の追加は承認が要るので、段階33 では入れず、候補として報告する。

## 信頼する基盤

読み手が読む形が狭まっただけで、増えていない。`harness/balas_hints.rb` と `harness/balas_survey.rb` は知らせるための道具で、
定理にも差分テストの判定にも使わない。
