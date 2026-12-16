# 対応状況と意味論を GitHub Pages で公開する（2026-12-16）

リポジトリを公開したので、ユーザーの依頼で、文法・クラス・メソッドの対応状況の一覧と、意味論を数式で読める形にまとめたものを
GitHub Pages で見られるようにした。

## 決めたこと

- **作り方**: `harness/site.rb`（`make site`）が `build/site/` に `index.html`・`coverage.html`・`semantics.html` を作る。
  入力はリポジトリの中だけで、試し書きも Lean のビルドも動かさないので数秒で終わる
  - 対応状況は `docs/coverage/` の生成物（`features.md`・`spinel.md`・`bootstrap.md`）を読み直して作る。読み直しは
    `harness/coverage_artifact.rb` にあったものを `harness/coverage_md.rb` に移して両方から使う（要約の表と項目の数が合わなければ止まる）
  - 意味論のページは、操作的意味論（`eval`）・表示的意味論（`denote`）・2つの一致（`denote_correct`）を、言語の芯になる構成子について
    数式（KaTeX）で書き直したもの。規則は `site/semantics.html.erb` に手で書く。最後の「全構成子の翻訳の一覧」は
    `Syntax.lean` の `inductive Expr` の説明と `RubyM.lean` の `denote` の場合から作るので、定義を変えれば表も変わる。
    `denote` に `Expr` の構成子の場合が欠けていたり余っていたりすると止まる
- **公開**: `.github/workflows/pages.yml` が main への push（入力のファイルが変わったとき）と手動で、`harness/site.rb` を流して
  Pages に置く。生成した HTML をリポジトリに置く案と比べ、ユーザーが Actions で毎回作るほうを選んだ（生成物を増やさず、表がいつも main と一致する）。
  リポジトリの設定の Pages の Source を「GitHub Actions」にする必要がある
- **検査**: `make check` の `check-static` に `site` を入れ、HTML が作れることを確かめる（Markdown の形や Lean の定義の形が変わって
  読めなくなったら気づく）

## 書いていないこと

- 意味論のページは芯の構成子だけを規則にし、Proc の `return` の印・例外で抜けたときの状態の直し方・既定引数・ブロックの引数の分解・
  組み込みメソッドの一つひとつは省いた（ページに書き、Lean の名前を示した）。正確な定義は Lean のソース
- 英語版はまだない
