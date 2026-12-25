# Lean の全体ビルドを16台に分ける

docs/decisions/2026-12-25-lean-shards.md

## 主張の変更

変えていない。Lean のファイルは触っていない。

## 信頼する基盤

- main の CI は、作り直しが多いとき、ARM の台で作った `.olean` を集めて使う。集めたあとの `lake build` が中身のハッシュを照らし合わせ、
  公理の検査は全部のモジュールに流す。カーネルの検査は、その `.olean` を作った台で済んでいる
- `make lean-remote` を使った PR では、手元の検査が、GitHub Actions で作った `.olean` を使う。共有のスナップショット
  （`scripts/lean-snapshot.sh`）を使うときと同じで、ビルドした場所を信頼する。push できる人だけが置ける場所から取る
