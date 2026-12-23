# match の等式を1回だけ作って使い回す

docs/decisions/2026-12-24-shared-match-eqns.md

## 補題と定理

`EvalEqns.lean` に、等式を前もって作るためだけの定理 `arrFrozenO_match_eqns` など（主張は `True`）を足した。

## 主張の変更

変えていない。

## 意味論の範囲

変わらない。

## 信頼する基盤

変わらない。`MatchEqns.lean` は証明を作るときの準備だけをする。できた証明はカーネルが確かめるので、ここに誤りがあっても誤った定理は通らない。
`scripts/AxiomAudit.lean` の「`opaque` を置いてよいモジュール」に `SpinelSem.MatchEqns` を足した。`initialize` で作る記録の置き場所
（`sharedExt`）が `opaque` の定数になるためで、`SpinelSem.SimpAttr` と同じ扱い。意味論の定義はこのファイルにない。

`lean/SpinelRun.lean`（`spinel-sem`）は import だけを変えた。動かす評価器は同じ。
