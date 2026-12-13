# 段階263: `each_cons` で窓の先頭の値の配列をブロックが書き換える

docs/decisions/2026-12-13-enumr-cons-head-mutate.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `consHead`・`consHead_win`・`consSR_set_head`（`EnumrConsMutateLemmas`） | 窓の先頭の値の配列の番地と、そこだけを書き換えても `consSR` が成り立つこと |
| **`enumr_each_cons_stopsETXSG`**（`EnumrConsMutateLemmas`、強化） | `consSR` を弱めて、ブロックが窓の先頭の値の配列を書き換えてよい形に。前提 `hpos` を足した |
| `heapUpd_of_consSR`（強化） | 結論の書き換えてよい番地に `consHead` を足した |
| `cons_blk_runEFHM`（`EnumrConsNextLemmas`）・`cons_blk_stepEQH`（`EnumrConsFreshLemmas`）（強化） | 前提 `hWt`・`hWu` を弱い `hWur` に。`consInv_wur` でこれまでの前提から出る |
| `ewiR_pos`・`hashEwoR_pos`・`hashEwiR_loc`・`hashEwiR_pos` | 値の関係の番地が `M` 以上・ヒープの長さ未満であること、`M` 以上の番地だけで決まること |
| **`hash_ewi_cons_chunkStopsETXSG`**（`HashEwiConsMutateLemmas`） | `h.each_with_index.each_cons(n)` の Enumerator の `%each_pack` を `ChunkStopsETXSG`（`SR` は `consSR`）で |
| `Specs.EwiConsHeadMutate.arr_ewi_cons_head_any_call`・`range_ewi_cons_head_count_call`・`hash_ewi_cons_head_index_call`・`hash_ewi_cons_head_count_call`・`head?_of_arrIndex`・`heldEwiC_not_pairI` | tests/programs/ewi_cons_head_mutate.rb の4つのメソッドの仕様 |

`#print axioms` はどれも `propext`・`Classical.choice`・`Quot.sound` の範囲。

## 主張の変更

凍結した定理は変えていない。補題 `consSR`（定義を弱めた）・`enumr_each_cons_stopsETXSG`・`heapUpd_of_consSR`・`cons_blk_runEFHM`・
`cons_blk_stepEQH` の主張を変えた。どれも補題を強める変更で、呼んでいた補題と仕様はそのまま通るか、前提を1つ渡すだけで通った
（`enumr_each_cons_stopsETXSG` の新しい前提 `hpos` は、使っている3つの値の関係すべてで示した）。

## 意味論の範囲

変えていない。テストプログラム tests/programs/ewi_cons_head_mutate.rb を足した（CRuby と意味論で一致。固定した版の Spinel は受けつけない）。

## 信頼する基盤

変わらない。
