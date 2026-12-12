# 受け手が Hash の each_with_object の Enumerator で、memo の Hash の同じキーに2度以上書く形

docs/decisions/2026-12-12-hash-ewo-hash-memo-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.HashEwoHashMemoRewrite.hash_mod_until_call` | Hash の `each_with_object({}).any?` でキーの余りをキーにして memo の Hash に書いていき、止めたときの組の数（`distinctCnt`）。受け手の Hash は元のまま |
| `Specs.HashEwoHashMemoRewrite.hash_parity_seen_count_call` | Hash の `each_with_object(Hash.new(0)).count` で、ブロックが値の偶奇ごとに `w[r] += 1` で数える形 |
| `Specs.HashEwoHashMemoRewrite.hash_residues_index_call` | Hash の `each_with_object({}).find_index` で、ブロックが値の余りをキーに書いたあと `w.size` を読む形 |
| `Specs.HashEwoHashMemoRewrite.hash_parity_last_find_call` | Hash の `each_with_object({}).find` が返す組 `[[k, v], memo]` と、同じキーを後の組が置き換えた memo の Hash の組 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
