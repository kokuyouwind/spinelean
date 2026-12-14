# 外のリポジトリ: 差分のある対象だけ verify する（2026-12-14）

docs/decisions/2026-12-14-external-project.md の「決めていないこと」へのユーザーの回答と、その実装。

## ユーザーの回答

- 配り方: gem 化は OSS 公開のときに行う（private gem にしても、結局 rubygems への移行が起きるため）。それまでは spinelean を checkout して使う
- 初回ビルド: キャッシュに任せる（ビルド済みの成果物は配らない）。CI はなくてもよい。あるなら PR では差分のある所だけ流したい
- spinelean-examples は、試作のブランチをそのまま `main` にした

## `bin/spinelean verify --since REF`

`gen --check`・`specs`・`audit` は速いので全部の対象に流す。遅い `lake build` と差分テスト（CRuby・Spinel の実行）を、REF から変わった対象だけにする。

- 変わった対象 = Ruby のファイル・`Proofs/Gen/<M>.lean`・`Proofs/Specs/<M>.lean` のどれかが REF との差（コミットしていない変更・追跡していないファイルも含む）にあるもの、
  または `spinelean.txt` の REF になかった行（足した対象、オプションを変えた対象）
- `lakefile.toml`・`lake-manifest.json`・`lean-toolchain` が変わったら、依存が変わったので全部流す
- 変わった対象が0件なら `lake build` は省く。省いた件数は最後の行に出す
- PR の CI なら `--since origin/main`（マージ元）。手元なら `--since HEAD` で、まだコミットしていない変更の分だけを流せる
- `audit [Module...]` でモジュールを絞れる（verify は全部に流す）

harness/project_check.rb が、コミットのあとに足した対象（Twice）だけが差分テストの対象になり、変わっていない対象（Clamp）は省かれることを確かめる。
