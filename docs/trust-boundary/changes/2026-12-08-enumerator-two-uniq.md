# 値を2つ渡す Enumerator の uniq と、with_index(off)・Range を元にした Enumerator への当てはめ

docs/decisions/2026-12-08-enumerator-two-uniq.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_uniq_two`** | 値を2つ渡す Enumerator（`ValsTwo`）の `uniq { ... }` の一般の仕様。`%each_pack` が `ChunkStopsE` の形で2要素の配列を渡すとき、ブロックが分けた2つの値を受けてキーを返せば、キーがはじめて出た位置のまとめた配列の列 `(uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst` の新しい配列を返し、例外で抜ければ同じ例外で止まる（`EnumrTwoUniqLemmas.lean`） |
| `uniq_two_step` | `uniq` の本体のブロックの1回の、値を分けて渡す形（`uniq_blk_step` と同じ形） |
| `uniq_hin_two`・`ewiR_get`・`rangeInts` | 作業用の Hash でキーを引けること、each_with_index の組の中身（`Specs/EwiCountPred.lean` から移した）、Range の整数の列 |
| `Specs.EnumrTwoUniq.ewi_uniq_mod_call`・`ewi_uniq_first_call`・`range_ewi_uniq_call` | tests/programs/enumr_two_uniq.rb の3つのメソッドの仕様（配列・Range の each_with_index の Enumerator の uniq。引数1つ・2つのブロック） |
| `Specs.EnumrTwoApply.wi_count_fixed_call`・`wi_any_fixed_call`・`range_ewi_count_call` | tests/programs/enumr_two_apply.rb の3つのメソッドの仕様（with_index(off) の count・any? と、Range の each_with_index の count） |

## 主張の変更

変えていない。`ewiR_get` は `Specs/EwiCountPred.lean` から `EnumrTwoUniqLemmas.lean` に主張を変えずに移した。

## 意味論の範囲

変えていない。テストプログラム `enumr_two_uniq.rb`（Spinel はコンパイルしない）と `enumr_two_apply.rb` を足した。
