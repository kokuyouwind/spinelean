# 意味論の CLI の起動を速くする（2026-12-23）

決定の記録は [docs/decisions/2026-12-23-cli-startup.md](../../decisions/2026-12-23-cli-startup.md)。

## 補題と定理

変更なし。

## 主張の変更

なし。`lean/SpinelRun.lean`（証明の外の CLI）だけを変えた。

## 意味論の範囲

変更なし。

## 信頼する基盤

変更なし。`spinel-sem` が `gen` の例を計算するのが、起動したときから `gen` を呼んだときに変わった。
