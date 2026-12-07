# TLA+ のトレース検証を取りやめる

docs/decisions/2026-12-07-remove-tla.md

## 主張の変更

変えていない。

## 信頼する基盤

TLC（`tla/vendor/` の jar）を信頼する基盤の一覧から外した。TLC で確かめていた性質はない（動作確認の仕様だけだった）。
