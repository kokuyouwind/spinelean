# GitHub Pages に文法と意味論のリファレンスを置く（2026-12-17）

docs/decisions/2026-12-16-github-pages.md・2026-12-17-pages-english.md の続き。ユーザーが「構文と意味論、HTML で構成要素を辿れる網羅的な
ページがそれぞれほしい」と依頼した（OCaml のマニュアルの言語の章のような形）。

## 決めたこと

- 文法のページ `syntax.html` を足す。字句・プログラムと定義・式の3章 26 節で、節ごとに BNF・説明・読み替えの例・読まない形・
  読んだ先の構成子・Prism のノードを置く。BNF の非終端記号はその定義へのリンクで、索引もつける
- 中身は `site/syntax.yml` に書き、`harness/site_reference.rb` が HTML にする。網羅は機械で確かめる（`make site` が止まる）:
  - `harness/ast.rb` が読む Prism のノード（ソースに `Prism::XNode` と出てくるもの）は、どれかの節の `prism` に必ず書く。逆に読まないノードは書かない
  - `Syntax.lean` の `Expr` と `TopStmt` の構成子は、どれかの節の `ast` に必ず書く
  - BNF の非終端記号と説明の `[nt:…]`・`[e:…]`・`[s:…]` は定義されたものだけ
- 読み替えの例は手で書かず、ページを作るときに `harness/ast.rb` でその場で読み、読んだ AST を Lean の項の形で出す
  （`SpinelRun.lean` の `decodeExpr` と同じ対応）。読み手を変えると例も変わり、読めなくなった例は `make site` を止める
- 意味論のページの最後の節を「構成子のリファレンス」にする。すべての構成子について、評価器 `eval`（`TopStmt` は `runTop`）の定義の式を
  推論規則で書いたもの（`site/semantics.yml`、英語と日本語の説明つき）と、`RubyM.lean` の `denote` から取った翻訳を並べ、
  `Syntax.lean`・`eval` の場合・使っている関数の定義の行（Eval.lean・RubyM.lean）へリンクする。規則のない構成子があると `make site` が止まる
- 規則は手で書く（`eval` の式から機械で作ると、読みやすい記法にならない）。Lean の定義を変えたら `semantics.yml` も合わせる。
  リンクの行番号は Lean のソースから毎回取るので、ずれない
- `harness/ast.rb` が CRuby 4.0 の Prism を使うので、Pages のワークフローの Ruby を 3.3 から 4.0.4（`make check` の CRUBY と同じ）に上げ、
  ワークフローを動かすパスに `harness/**` と `Eval.lean` を足す（CI の設定の変更。PR の説明に書いてユーザーのマージで承認を受ける）

## 見送ったこと

- 組み込みのメソッドごとの意味（`evalSend` から先）を同じ粒度で書くこと。数が多く（対応状況のページで約 1,400）、対応状況のページと
  Lean のソースへのリンクで足りるとした
