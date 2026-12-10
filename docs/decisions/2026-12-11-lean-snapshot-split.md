# lean-snapshot を分けて置く（2026-12-11）

## 困りごと

共有フォルダ（`/mnt/project-files/`）は1ファイル 500 MiB まで。lean-snapshot は1つの tar.gz で、
2026-12-11 に gzip -3 で上限を越え、-6 にして 500,142,080 バイト（上限まで約 24 MB）になった。
定理が増えるたびに成果物は大きくなるので、圧縮の強さでは追いつかない。

## 決めたこと

スナップショットを1つのファイルではなく、置き場所のディレクトリに分けて書く（`scripts/lean-snapshot.sh`）。

```
<置き場所>/current                 … いま使うスナップショットのディレクトリ名
<置き場所>/<名前>/lean-toolchain
<置き場所>/<名前>/commit
<置き場所>/<名前>/build.tar.gz.000 … tar・gzip -6 の出力を 256 MiB ごとに split したもの
<置き場所>/<名前>/build.tar.gz.001
```

- 置き場所は共有フォルダの `/mnt/project-files/lean-snapshot/` と、環境の中の `/opt/spinelean/lean-snapshot/`（セットアップスクリプトの `make lean-snapshot-build`）
- 書くときは `<名前>`（コミット・時刻・プロセス番号）を `.part-<名前>` に書いてから mv し、最後に `current` を mv で入れ替える。
  読む側は書きかけを見ない。入れ替えたあと、古い `<名前>` を消す（ほかの書き手の `.part-*` は残す）
- 消したスナップショットをちょうど読んでいた展開は失敗する。`unpack` は展開に失敗したら途中の成果物を消し、全部ビルドに回る（終了コード 0）
- 毎朝の定期実行は `make lean-snapshot-pack SNAPSHOT=…/lean-snapshot.tar.gz` をやめ、`make lean-snapshot-publish` を呼ぶ
  （origin/main を checkout した作業コピーで、publish の3つの条件をそのまま満たす）

## 旧形式からの移り変わり

- `unpack` は旧形式の1ファイル（`/mnt/project-files/lean-snapshot/lean-snapshot.tar.gz`、`/opt/spinelean/lean-snapshot.tar.gz`）も読む。
  候補のうち最後に書かれたもの（新形式は `current`、旧形式はファイルの更新時刻）を使う。
  環境のキャッシュがこの変更より前のセットアップで作られていても、そのまま使える
- `publish` は、新形式がまだないときは旧形式の作成コミットで新旧を比べる。新形式を書いたあと、共有フォルダの旧形式を消す
- セットアップスクリプトは `make lean-snapshot-build` を呼ぶだけなので、変えなくてよい（出力先は Makefile の既定で新形式になる）

## 測ったこと

- d7ab620 の成果物で、pack は 52 秒、477 MB を 256 MiB と 221 MiB の2つに分けた。展開は 10 秒、そのあとの `lake build` は 0.4 秒（作り直しなし）
- 途中で切れた部分、`current` が指すディレクトリがない、lean-toolchain が違う、のどれも終了コード 0 で全部ビルドに回った

## 変えなかったこと

gzip の強さ（-6）、publish の3つの条件、`lakefile.toml`、`lean-toolchain`、CI。
