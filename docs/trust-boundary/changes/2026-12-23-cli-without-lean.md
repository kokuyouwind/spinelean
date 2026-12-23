# 意味論の実行だけをする spinel-sem-run を分ける

docs/decisions/2026-12-23-cli-without-lean.md

## 主張の変更

変えていない。

## 信頼する基盤

- `spinel-sem` が AST の JSON を読む部分を、`Lean.Data.Json` から `lean/SpinelJson.lean` に替えた。証明の外で、差分テストのための道具のまま
- 差分テストの意味論の実行は `spinel-sem-run` が行う。`spinel-sem` と同じ関数を呼ぶ
