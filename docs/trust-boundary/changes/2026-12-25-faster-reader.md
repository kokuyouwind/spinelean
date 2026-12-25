# 読む部分と検査の待ち時間を短くする

docs/decisions/2026-12-25-faster-reader.md

## 主張の変更

変えていない。Lean のファイルは触っていない。

## 信頼する基盤

- `harness/source_rewrite.rb`: 段の結果を、文面と番号ごとに覚えて使い回す。段の答えはこの2つだけで決まる、という前提に立つ。段に渡す木は
  凍結したので、木を通して前の段の影響が残ることはない
- `harness/sem_cache.rb`: 定理の対象と生成物の照合（`ruby-lean`・`spinelean-specs`）で、`spinel-sem` の前の答えを使う。鍵は、実行ファイル
  （場所・大きさ・更新時刻）と引数と入力。`WARM=0` では使わない
- `harness/iseq_cache.rb`: `harness/` の Ruby のファイルを、前にコンパイルした結果から読み込む。鍵は CRuby の版とファイルの中身
