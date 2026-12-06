# OSS 公開に向けた整理（1回目）

2026-12-06。ユーザーの依頼で、OSS として公開するときに不要なもの・古いもの・外から読めないものを洗い出した。
はっきりしたものだけをこの変更で直し、判断が分かれるもの（`reports/` の下書きの扱い、ライセンス、`tla/vendor/` の jar、
コードのコメントに残る段階番号など）は消さずに一覧にしてユーザーに提案した。

## 直したもの

- 外から開けないリンク: `docs/decisions/` の5件にあった拡張計画（claude.ai の Artifact）へのリンクを「非公開のメモ」と書き換えた。
  `docs/roadmap.md` の Claude Doc への参照も同じ
- 内部の作業の言い方: `docs/roadmap.md` の「実証専用のスレッド」、`tla/vendor/README.md` の「クラウド環境のセットアップスクリプト」
  「環境確認スレッド」を、外の読み手にも通じる書き方にした
- 旧名の残り: `harness/spinelean_add_check.rb` の定数 `BALAS` を `SPINELEAN` にした
- 利用者向けの手引き（`docs/spinelean-getting-started.md`・`docs/spinelean-spec-guide.md`）の括弧書きの段階番号（`（段階33）` など）を消した。
  段階番号はリポジトリの中の作業の番号で、利用者には意味がない。文の中で段階番号を使っている箇所（「段階49 で〜を実装した」）は、
  今の状態で書き直す必要があるので残した

## 決まりにしたもの

`make check` の `layout-check`（`scripts/layout_check.rb`）が、リポジトリのファイルに claude.ai の Artifact・セッションなど、
外から開けないページへのリンクがないことを確かめる。公開した文書に読めない参照を残さないため。内容が要るなら本文に書く。

## 変えていないもの

定理の主張、意味論、信頼する基盤、閉じた記録（`docs/trust-boundary/` の4つ）。テストプログラムの文字列 `"BalasRuby"` は
データとして残した（変えると `Specs/Palindrome.lean`・`Specs/Calendar.lean` の証明も変わるので、得るものが小さい）。
