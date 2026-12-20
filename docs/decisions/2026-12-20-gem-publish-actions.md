# gem の公開を GitHub Actions から行う（2026-12-20）

ユーザーの依頼（2026-12-20）: gem の更新のたびに手元から `gem push` したくない。CI の設定の変更だが、この作業としてユーザーが承認した。

## 決めたこと

- 公開は RubyGems の Trusted Publishing（OIDC）で行う。API キーも MFA のコードも GitHub に置かない
- `.github/workflows/release-build.yml` に `publish` ジョブを足す。`build`（Linux・macOS の2つ）がどちらも終わってから動くので、
  Release に tar.gz が2つそろったあとにだけ gem が出る。別のワークフローにしないのは、RubyGems 側に登録する
  ワークフローのファイル名を1つにでき、`needs` でそろうのを待てるから
- `publish` はタグの push のときだけ動く（`workflow_dispatch` は既存のタグのビルドをやり直すだけで、RubyGems には触らない）
- 中身は、タグと `Spinelean::VERSION` の一致を確かめる → `harness/gem_build.rb`（`make gem` と同じ。HEAD にタグがないと止まる）→
  `rubygems/configure-rubygems-credentials` → `gem push`。同じ版がすでにあると push は失敗するので、二重には出ない
- ジョブは GitHub の environment `rubygems` で動かす。ユーザーが環境に承認者を付ければ、公開の前に人の確認を挟める（任意）

## ユーザーが1回だけ行うこと

1. GitHub の kokuyouwind/spinelean の Settings → Environments で `rubygems` を作る（承認者は任意）
2. rubygems.org にサインイン → spinelean の gem のページ → Trusted publishers → GitHub Actions を追加し、
   Repository owner は `kokuyouwind`、Repository name は `spinelean`、Workflow filename は `release-build.yml`、Environment は `rubygems` と入力する

## リリースの手順（2026-12-20 以降）

docs/decisions/2026-12-20-release-0-2-0.md の手順の3つめが自動になった。

1. 版を上げた PR を main にマージする
2. main のそのコミットにタグ `v<版>` を打って push する。`release-build.yml` が2つの tar.gz を置いたあと、gem を RubyGems に出す
3. spinelean-examples の `Gemfile` の版と `lakefile.toml` の `rev` を上げて確かめる

## 確かめていないこと

タグを打たないと動かないので、今回は動かしていない。最初に動かす版（0.2.1 以降）で、`publish` ジョブの結果を見る。
OIDC の登録に誤りがあると push が 403 で失敗するだけで、gem は出ない。
