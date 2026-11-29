# 信頼の境界

何が「証明済み」で、何が「テスト済み」で、何が「信頼の前提」かの一覧。信頼の前提が増減したら更新する。

## 証明済み

（まだ無し。骨組みのみ。`lean/Checks.lean` の `#print axioms` が対象。許可する axiom は
`propext` / `Classical.choice` / `Quot.sound` だけ）

## テスト済み

| 対象 | 方法 |
| --- | --- |
| CRuby と Spinel の挙動の一致（stdout・終了ステータス・例外クラス） | `harness/compare.rb` が `corpus/*.rb` を両方で実行して比較 |

### 既知の差分（`# known-diff:` 注釈つきで分類）

| 分類 | 内容 | コーパス |
| --- | --- | --- |
| `spinel-int64-overflow` | Spinel の Integer は符号付き64bit。範囲を超えると `RangeError` で exit 1。CRuby は多倍長 | `fib_acc_92.rb`, `fact_25.rb` |

差分が消えたら `STALE` として失敗するので、注釈の消し忘れも検出できる。

## 信頼の前提

- **Lean 4.36.0 のカーネルと標準ライブラリ**（`lean/lean-toolchain` で固定）
- **CRuby 4.0.4 / Spinel 2026.10.25（2814693f6）** を差分テストの基準にしている。意味論の正しさの根拠はこの二つとの一致
- **TLC**: nightly 2026-11-28 ビルドと CommunityModules 202611191749 を `tla/vendor/` の jar で固定し、
  `SHA256SUMS` で照合する（TLC の探索結果が正しいことは信頼している）
- 現状 `make check` は、Lean のビルド、禁止構文と axiom の検査、CRuby/Spinel 比較、TLC の smoke 仕様を流す。
  CI（GitHub Actions）は使わず、ローカル実行が基本

## 証明の外にあるもの（今後）

- AST → Ruby ソース文字列化（Prism で再パースして一致を検査する予定）
- Spinel のコンパイラとランタイム
