# 2026-12-11 文法要素・メソッドごとの対応状況を docs/coverage/features.md に書き出す

## 背景

make coverage はよそのテストのプログラムを丸ごと数えるので、「どの文法要素・どのメソッドがまだ書けないか」が見えない。
ユーザーが、Spinel の文法要素とクラス・メソッドごとに割合と状態（済・一部・未）の色分けがわかる一覧を求め、
まず非公開の Artifact で作った。わかりやすいのでリポジトリにも置きたいとなり、置き方を比べた。

- GitHub Pages: グラフを描けるが、リポジトリが非公開の今は有料プランが要り、サイト自体は誰でも見られる
- 生成する Markdown: GitHub 上で設定なしに読める。グラフはないが、文字の棒（`███░░`）と色の印、`<details>` の折りたたみで足りる

ユーザーが生成する Markdown を選んだ。Pages は OSS として公開するときにまた考える。

## 決めたこと

- `harness/feature_coverage.rb`（`make coverage-features`）が試し書きを作って CRuby・Spinel・意味論（Spinel モード）で動かし、
  `docs/coverage/features.md` に書く。手で編集しない。千本以上をコンパイルするので make check には入れない
- 文法要素の分母は Spinel の README「Supported Ruby Features」を 86 項目に切ったもの。項目と試し書きは `tests/feature_probes/`
  （`features.tsv` と1項目1〜3本の `.rb`）。項目の切り方は手で決めた
- メソッドの分母は Spinel の `src/builtin_arity.inc`（Spinel が持つ CRuby 4.0 のメソッド表）のうち、README の型の一覧にある組み込みの
  クラス・モジュールの分。File・Dir は試し書きがファイルを書き換えるので入れない。1 メソッドにつき書き方（引数の数・ブロックの有無）を
  最大 3 通り自動で作り、CRuby で動いて2回とも同じ出力になるものだけを使う
- 割合 = 意味論の出力が CRuby と一致した試し書き ÷ Spinel の出力が CRuby と一致した試し書き。Spinel が CRuby と違うもの（Spinel で動かず）と、
  CRuby で動く書き方を作れなかったもの（数えられず）は割合に入れず、灰色で並べる

## 限界

- 書き方は機械的に作るので、メソッドの使い方の一部しか試していない。「済」はその書き方で一致したという意味で、メソッドのすべての使い方ではない
- 引数の種類が合わずに Spinel だけ失敗した場合も「Spinel で動かず」に入る
