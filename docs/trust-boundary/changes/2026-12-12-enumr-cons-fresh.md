# Hash の each_with_object の Enumerator に each_cons を重ねる

docs/decisions/2026-12-12-enumr-cons-fresh.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `cons_blk_runEFHM`（`EnumrConsNextLemmas`） | 窓を組み立てるブロックの1回ぶん。組み立てかけの窓の配列を書き換えるのは窓がそろう前の回だけで、その回は `%r` が変わらない。渡す窓の番号つき |
| `ConsInvV.updT`・`cons_blk_stepEQH`・`heldConsR`・`enumr_each_cons_stopsETXM`・`enumr_cons_enumr_chunkStopsETX`・`hash_ewo_cons_chunkStopsETX`・`heldEwoC_at`（`EnumrConsFreshLemmas`） | 新しい値を渡す Enumerator に重ねた `each_cons(n)` の Enumerator と、Hash の `each_with_object` への当てはめ |
| `Specs.HashEwoConsMemo.hash_ewo_cons_collect_until_call`・`hash_ewo_cons_count_over_first_call`・`hash_ewo_cons_collect_index_call`・`hash_ewo_cons_find_call` | tests/programs/hash_ewo_cons_memo.rb の4つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`。

## 主張の変更

凍結した定理は変えていない。補題を1つ強めた（既存の使い方が系として従う）。

- `cons_blk_runEFHN` の中身を `cons_blk_runEFHM` に移し、その系にした（主張は前のまま）。`cons_blk_runEFHM` は、`hY` の前提の
  ヒープの関係の番地を「`%r` の番地」から「`i < n` かつ `%r` の番地」に絞り（`hY` が受ける前提が強くなる）、前提に「渡す窓は
  `i + 1 - n` 番目」を足し（同じく）、結論のヒープの関係を同じように絞って「`i < n` なら `%r` は変わらない」を足した

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
