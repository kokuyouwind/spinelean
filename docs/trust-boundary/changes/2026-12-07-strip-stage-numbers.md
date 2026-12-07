# コードのコメントから段階番号を外す

docs/decisions/2026-12-06-oss-cleanup.md の続き。

コメント・文書コメント・`bin/spinelean check` の書き換えの案の文から「段階N」を外した（`lean/`・`harness/`・`bin/`・`scripts/`・`Makefile`・`tests/`。
生成物の `FromRuby/` と、`docs/` の記録は書き換えていない）。どの段階で入ったかは、`docs/decisions/` の記録と git の履歴で追える。

## 主張の変更

変えていない（コメントだけの変更で、定理・定義の中身は同じ）。
