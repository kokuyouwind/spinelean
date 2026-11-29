# 信頼の境界

何が「証明済み」で、何が「テスト済み」で、何が「信頼の前提」かの一覧。信頼の前提が増減したら更新する。

## 証明済み

`lean/Checks.lean` の `#print axioms` が対象。許可する axiom は `propext` / `Classical.choice` / `Quot.sound` だけ。

| 定理 | 内容 |
| --- | --- |
| `IntMode.check_spinel_eq_cruby` | int64 に収まる値なら、Spinel モードの演算結果の検査は CRuby モードと同じ |
| `evalLit_spinel_eq_cruby` | int64 に収まるリテラルなら、両モードで同じ値 |
| `IntMode.check_cruby` | CRuby モードの検査は失敗しない |
| `Value.truthy_eq_false_iff` | 偽になる値は false と nil だけ |

主要定理（生成器の正しさ）はまだ無い。

## テスト済み

| 対象 | 方法 |
| --- | --- |
| Lean の意味論（CRuby モード）と CRuby の一致 | `harness/compare.rb` が `corpus/*.rb` を Prism で JSON にし、`spinel-sem cruby` と CRuby で実行して比較 |
| Lean の意味論（Spinel モード）と Spinel の一致 | 同じく `spinel-sem spinel` と Spinel バイナリで比較 |
| CRuby と Spinel の挙動の一致 | 同じコーパスを両方で実行して比較 |

比較するのは stdout・終了ステータス・例外クラス。

### 意味論の Integer（docs/decisions/2026-11-29-minimal-subset.md）

- **CRuby モード**: 多倍長（Lean の `Int`）
- **Spinel モード**: 符号付き64bit。`+ - * / %` と単項 `-` の結果が範囲外なら `RangeError`。
  `/` `%` は両モードとも床除算
- **Spinel モードのモデル外**: int64 を超える整数リテラル（Spinel は Bignum にする）。評価器は `outOfModel` を返す。
  Spinel の「増えるローカル変数の自動 Bignum 昇格」はループのないこのサブセットでは起きないことを確かめたが、
  証明やテストで保証しているわけではない（ループを足すときに再検討）

### 既知の差分・モデル外（注釈つきで分類）

| 注釈 | 内容 | コーパス |
| --- | --- | --- |
| `# known-diff: spinel-int64-overflow` | CRuby と Spinel の差分。Spinel は int64 を超えると `RangeError` で exit 1。Lean の Spinel モードはこれを再現する | `fib_acc_92.rb`, `fact_25.rb`, `overflow_after_output.rb`, `div_overflow.rb` |
| `# lean-out-of-model: spinel` | Lean の Spinel モードでは挙動を定めない | `big_literal.rb` |

期待した差分が消えたら `STALE` として失敗するので、注釈の消し忘れも検出できる。

## 信頼の前提

- **Lean 4.36.0 のカーネルと標準ライブラリ**（`lean/lean-toolchain` で固定）
- **CRuby 4.0.4 / Spinel 2026.10.25（2814693f6）** を差分テストの基準にしている。意味論の正しさの根拠はこの二つとの一致
- **Prism 1.8.1（CRuby 4.0.4 同梱）と `harness/ast.rb`**: Ruby ソースから意味論の AST への変換。
  サブセット外の構文は `Unsupported` にするが、変換そのものの正しさは差分テストでしか確かめていない
- **`spinel-sem`（`lean/SpinelRun.lean`）**: JSON の読み込みと、Lean コンパイラでコンパイルした評価器。
  差分テストで動くのはカーネルで検査した定義ではなくコンパイル結果なので、Lean コンパイラも信頼している
  （テストの根拠についてだけ。証明は `#eval` / コンパイラに依存しない）
- **TLC**: nightly 2026-11-28 ビルドと CommunityModules 202611191749 を `tla/vendor/` の jar で固定し、
  `SHA256SUMS` で照合する（TLC の探索結果が正しいことは信頼している）
- 現状 `make check` は、Lean のビルド、禁止構文と axiom の検査、CRuby / Spinel / Lean の3者比較、TLC の smoke 仕様を流す。
  CI（GitHub Actions）は使わず、ローカル実行が基本

## 証明の外にあるもの（今後）

- AST → Ruby ソース文字列化（Prism で再パースして一致を検査する予定）
- Spinel のコンパイラとランタイム
