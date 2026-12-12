# memo の Hash の同じキーに2度以上書く each_with_object の Enumerator

docs/decisions/2026-12-12-ewo-enumr-hash-memo-rewrite.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `lookup_hashInsert_int`・`length_hashInsert_int` | 整数のキーの `hashInsert` のあとの検索と組の数 |
| `lookup_map_set_ne` | キー `k` の組の値を置き換えても、ほかのキーの検索は変わらない |
| `lastHit_eq_none`・`hitCnt_eq_zero`・`hitCnt_le`・`hitCnt_succ_gt_one` | 最後に書いた位置・書いた回数の性質 |
| `lookup_setL_int`・`length_setL_int`・`lookup_setL_cnt` | `hashInsert` を重ねた組の列の検索・組の数・書いた回数 |
| `fmod_consec_ne`・`fmod_add_self`・`distinctCnt_fmod` | 続いた整数の余りの違うものの数は、整数の数と割る数の小さいほう |
| `Specs.RangeArrEwoHashMemoRewrite.range_mod_until_call` | Range の `each_with_object({}).any?` で余りをキーに書いたときの組の数 |
| `Specs.RangeArrEwoHashMemoRewrite.parity_seen_count_call` | 配列の `each_with_object(Hash.new(0)).count` で偶奇ごとに `w[r] += 1` と数える形 |
| `Specs.RangeArrEwoHashMemoRewrite.all_residues_index_call` | 配列の `each_with_object({}).find_index` で、ブロックが `w.size` を読む形 |
| `Specs.RangeArrEwoHashMemoRewrite.parity_last_find_call` | 配列の `each_with_object({}).find` が返す組 `[x, memo]` と、書き換えられた memo の Hash の組 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound`（補題によってはこれより少ない）。

## 主張の変更

なし。

## 意味論の範囲

変えていない。

## 信頼する基盤

変わらない。
