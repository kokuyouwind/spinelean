# 手で並べた定理の一覧 `lean/Checks.lean` をやめる（2026-12-04）

## 何を決めたか

`lean/Checks.lean`（定理ごとに `#print axioms` を手で並べた一覧。2,015 件）を消し、公理の検査は全数検査
`scripts/AxiomAudit.lean`（docs/decisions/2026-12-04-axiom-audit.md）だけにした。ユーザーが承認した変更
（「歴史的経緯で重なっているだけで、役割を追えているなら消してよい」）。

## 一覧が受け持っていた役目と、その行き先

| 役目 | 行き先 |
| --- | --- |
| 並べた定理が許可した公理（`propext`・`Classical.choice`・`Quot.sound`）だけに依存すること | `AxiomAudit.lean` が `lean/SpinelSem/` の全ファイルの全定数について調べる（並べ忘れがない） |
| `sorry`（`sorryAx`）に依存する定理がないこと | 同じ（`sorryAx` は許可していない公理として見つかる） |
| 並べたモジュールがビルドできていること（一覧が import していた） | 同じ（全ファイルの .olean を読み込むので、ビルドの対象から外れたファイルがあると失敗する） |
| 主要定理がなくなったり名前が変わったりすると気づくこと（名前がなければ一覧がコンパイルできない） | `AxiomAudit.lean` に検査を足した: 凍結した主張（`SpinelSem.Correct` にある、引数のない `Prop` の定義。今は 13 個）のそれぞれに、その主張をちょうど型に持つ定理があること。名前ではなく主張で見るので、主張をすり替えた場合も見つかる |
| Ruby のファイルごとの全体の出力の定理があること（`bin/balas specs` が一覧に `#print axioms` があるかを見ていた） | `bin/balas specs` が `Specs/<Module>.lean` そのものを見る: 生成部分（定理を含む）が今の Ruby のファイルから作ったものと一致すること、`output-by-spec` の対象には手で書く定理 `theorem program_output : ProgramOutput` があること、`sorry` が残っていないこと。ファイルは `lake build` がビルドし、全数検査が公理を調べる |
| 補題や一般の仕様（凍結した主張でも Ruby のファイルの定理でもないもの）がなくなると気づくこと | `make check` では見ない。証明の書き直しのあとに流す `scripts/statement-diff.sh` が、基準のコミットから消えた名前を知らせる。使っている補題なら、消すとビルドが通らない |

最後の行だけは、`make check` の中の検査ではなくなった。一覧に並んでいたのは定理のうち一部（並べ忘れがあった）で、
どれを残すべきかの判断を一覧が表していたわけでもないので、失うものは小さいと判断した。

## 変えたもの

- `lean/Checks.lean` と、`lean/lakefile.toml` のライブラリ `Checks` を消した
- `scripts/check-proofs.sh`: `#print axioms` の出力を集める部分を消した。要約行は
  `check-proofs: ok (axiom-audit: ok (N modules, M constants, 13 frozen claims proved, axioms: ...))` になる
- `scripts/AxiomAudit.lean`: 凍結した主張の検査（上の表）を足した
- `bin/balas`: `add` と `specs --update` が一覧を書き換えなくなった。`specs` は一覧を見ない
- `harness/balas_add_check.rb`: 一覧に行が足されたことの確認を、`Specs/<Module>.lean` に定理があることと `bin/balas specs` が通ることの確認に変えた
- CLAUDE.md の「完了の定義」: 「定理を足したら `lean/Checks.lean` に `#print axioms` を追加する」をやめた

## 確かめたこと

- 凍結した主張の定理を1つ消したとき（作業用。リポジトリには入れていない）、`axiom-audit: frozen claim without a theorem: ...` で失敗すること
- `make check` が通ること（`balas-smoke` の `harness/balas_add_check.rb` を含む）

## 信頼する基盤

変わらない。検査の道具（`AxiomAudit.lean`）は前から信頼する基盤の一部。
