# lake build の成果物を環境で使い回す（2026-12-08）

## 困りごと

新しいクラウドスレッドは `lean/.lake` が空で、最初の `lake build`（`make check` の最初の工程）に 15〜40 分かかる
（4 コアで測ると 39 分。docs/decisions/2026-12-05-check-time.md の約 15 分より延びた）。

## 決めたこと

- 成果物（`lean/.lake/build`、展開後 1.3 GB、gzip で約 410 MB）を、環境の中に1つの tar.gz として置いておく。
  置き場所は `/opt/spinelean/lean-snapshot.tar.gz`（`SPINELEAN_LEAN_SNAPSHOT` で変えられる）
- `scripts/lean-snapshot.sh` が `pack`・`unpack`・`build` を持つ。`make lean`（`make check` の最初）は、`lean/.lake/build/lib` が空で
  スナップショットがあるときだけ展開し、そのあとふつうに `lake build` する
- 作るのは `make lean-snapshot-build`（`SNAPSHOT=` で出力先を変えられる）。main は1日に百件以上進み、`Eval.lean` も数時間おきに変わるので、
  環境の作成時に1度作るだけでは、使う頃にはほぼ全部作り直しになる。そこで置き場所は2つ（新しいほうを使う）:
  - `/opt/spinelean/lean-snapshot.tar.gz` … セットアップスクリプトが作る（環境のキャッシュに入れば最初のスレッドから効く）
  - `/mnt/project-files/lean-snapshot/lean-snapshot.tar.gz` … プロジェクトの共有フォルダ。main が進んだら
    `make lean-snapshot-build SNAPSHOT=/mnt/project-files/lean-snapshot/lean-snapshot.tar.gz`（または、マージ後の成果物があるスレッドで `lean-snapshot-pack`）で作り直す。
    今回、c4fbb26 の分を置いた

## 古くても安全な理由（測った）

lake は更新時刻ではなく、ソースと依存の内容のハッシュ（`.hash`・`.trace`）で再ビルドの要否を決める。
- 別のディレクトリへ clone し直して（更新時刻も場所も変わる）成果物だけ載せた場合、`lake build` は 0.4 秒で終わり何も作り直さなかった
- 同じコミットの clone に展開して `lake build` すると 12 秒（展開込み。クリーンでは 39 分）
- 古いコミットのソースに載せた場合は、変わったファイルとその依存先だけが作り直される。ただし `Eval.lean` は 12-05 以降 20 回変わっていて
  ほぼ全モジュールの上流なので、30 コミット古いと 1214 件中 1046 件を作り直した（30 分。クリーンとほぼ同じ）。つまり **古くても壊れないが、効くのは新しいときだけ**
- `lean-toolchain` が違うスナップショットは展開しない（スナップショットに版を同梱して照合する）。
  展開できなかったときの動きは今までと同じ（全部ビルド）

## 変えなかったこと

- `make check` の検査の範囲、`lakefile.toml`、`lean-toolchain`、CI（GitHub Actions は使わない）
- 成果物はリポジトリに入れない（`.gitignore` の `lean/.lake/`）。スナップショットは信頼する基盤に入らない
  （入っていても、lake が内容のハッシュで確かめ、証明の検査（`make proofs`）は全ファイルを読み直す）

## ユーザーへの依頼

セットアップスクリプトに `make lean-snapshot-build` を足す（差分は PR の説明）。
セットアップが約 5 分を超えると環境がキャッシュされない恐れがあるので、足したあとの最初の起動で時間とキャッシュを確かめる。
