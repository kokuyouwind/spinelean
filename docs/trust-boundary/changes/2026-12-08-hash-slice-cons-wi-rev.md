# 段階159: Hash から直接作った each_slice・each_cons の with_index(o).reverse_each

docs/decisions/2026-12-08-hash-slice-cons-wi-rev.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`slice_blk_runEQH`**・**`cons_blk_runEFH`** | 区切り・窓を組み立てるブロックの1回ぶんの、ヒープの関係を受け渡す形（`EnumrSliceNextLemmas.lean`・`EnumrConsNextLemmas.lean`。`slice_blk_runEQ`・`cons_blk_runEF` はその系） |
| **`chunkStopsET_fwd`**・**`chunkStopsET_layer`** | `chunkStopsE_fwdH`・`chunkStopsE_layerH` の `T` つきの形（`TmpWriteProtocol.lean`） |
| **`slice_blk_stepBH`**・**`cons_blk_stepBH`** | 組み込みの `each` が呼ぶ形の1回ぶん（`HashSliceConsWiRevLemmas.lean`） |
| **`AssocTrack`**・**`assocSliceR`**・**`assocConsR`** ほか | 受けた組の配列を追う述語と、区切り・窓の中身が組の配列であること（`*_mono`・`*_stab`・`*_of`） |
| **`hash_each_slice_stopsET`**・**`hash_each_cons_stopsET`** | `h.each_slice(n) { ... }`・`h.each_cons(n) { ... }` は区切り・窓を新しい配列にして順に渡す（回しているあいだだけ Hash を書き換える） |
| **`hash_each_slice_enumr`**・**`hash_each_cons_enumr`**・**`hash_slice_pack_unfold`**・**`hash_cons_pack_unfold`** | ブロックなしの `h.each_slice(n)`・`h.each_cons(n)` の Enumerator と、その `%each_pack` の展開 |
| **`hash_slice_enumr_chunkStopsET`**・**`hash_cons_enumr_chunkStopsET`** | その `%each_pack` の約束 |
| **`hash_slice_wi_reverse_each_stopsE`**・**`hash_cons_wi_reverse_each_stopsE`** | `with_index(o).reverse_each { ... }` は区切り・窓を後ろから位置つきで渡す |
| **`Specs.HashSliceConsWiRev.hash_slice_wi_rev_call`**・**`hash_cons_wi_rev_call`** | `h.each_slice(k).with_index(1).reverse_each`（例外で抜ける）・`h.each_cons(k).with_index(1).reverse_each`（`break` で抜ける）の和（tests/programs/hash_slice_cons_wi_rev.rb） |

## 主張の変更

凍結した主張も既存の補題の主張も変えていない。`slice_blk_runEQ`・`cons_blk_runEF` は、主張を変えずにヒープの関係を受け渡す一般形
（`hY` の前提が増え、結論のヒープの関係が細かい）の系として証明し直した。

## 意味論の範囲

意味論は変えていない。テストプログラム `tests/programs/hash_slice_cons_wi_rev.rb`（CRuby と意味論が一致する。Spinel はコンパイル時に
断る）を足した。

## 信頼する基盤

変えていない。
