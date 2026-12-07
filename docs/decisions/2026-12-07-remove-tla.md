# TLA+ のトレース検証を取りやめ、`tla/` を消す

2026-12-07。ユーザーの判断（OSS 公開に向けた整理。docs/decisions/2026-12-06-oss-cleanup.md）。

- サイドの取り組みとして置いていた TLA+ のトレース検証は、固定した jar（`tla/vendor/`、9.1MB）と動作確認の仕様（`tla/vendor/smoke/`）
  だけで、仕様もトレース検証の gem も作っていなかった。使っていないので `tla/` を消す
- `make check` の `tla-smoke`、環境変数 `TLA2TOOLS`、CLAUDE.md の取り組みの3番目、信頼する基盤の TLC の行、
  `THIRD_PARTY_NOTICES.md` の TLA+ の節も消す
- また始めるときは、そのときの TLC の版を決め直す（経緯は git の履歴の `tla/vendor/README.md`）
