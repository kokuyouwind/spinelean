# 受け手が Hash で memo も Hash の each_with_object の Enumerator

docs/decisions/2026-12-12-hash-ewo-hash-memo.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.HashEwoHashMemo.hash_copy_until_call` | Hash の `each_with_object({}).any?` で組をキーのまま memo の Hash に写していき、`break` か true で止めたときの組の数。受け手の Hash は元のまま |
| `Specs.HashEwoHashMemo.hash_count_over_first_h_call` | Hash の `each_with_object({}).count` で、ブロックが `w[w.size] = kv[1]` のあと `w[0]` を読む形 |
| `Specs.HashEwoHashMemo.hash_copy_index_call` | Hash の `each_with_object({}).find_index` で組をキーのまま memo の Hash に写していったときの組の数 |
| `Specs.HashEwoHashMemo.hash_keys_find_call` | Hash の `each_with_object({}).find` が返す組 `[[k, v], memo]` と memo の Hash の組（`HashKvHashMemoAt`） |
| `Specs.HashEwoHashMemo.hashEwoR_kv`・`hashEwoR_kv2` | `hashEwoR` の組を整数のキーと値で読む |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
