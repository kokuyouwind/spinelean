# 配列でない値の join と自作の to_s（2026-12-28）

docs/decisions/2026-12-28-join-receiver.md

## 信頼する基盤

`harness/source_rewrite_implicit.rb` の `join` の書き換えは、受け手が配列のときだけ、中身を自作の `to_s` で文字列にする。
