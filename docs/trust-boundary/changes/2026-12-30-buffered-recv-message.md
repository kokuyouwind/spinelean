# 先読みの後の recv_nonblock の例外の文（2026-12-30）

決定の記録は [docs/decisions/2026-12-30-buffered-recv-message.md](../../decisions/2026-12-30-buffered-recv-message.md)。

## 補題と定理

足していない。

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。

## 信頼する基盤

- `harness/library_sources/sockets.rb`: 先読みがあるときの IOError の文を、待たない受け取りでは「recvfrom for buffered IO」にした
