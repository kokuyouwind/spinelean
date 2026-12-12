# Enumerator に with_index を重ねてから each_with_object を重ねる（2026-12-12）

## 背景

docs/decisions/2026-12-12-enumr-ewo-wi.md では、`each_slice(k)`・`each_cons(k)` の Enumerator に `each_with_object(memo)` を重ね、
その上に `with_index` を重ねた形（`xs.each_slice(2).each_with_object(m).with_index(1)`、ブロック `|(s, w), i|`）の仕様を書いた。
順を逆にした形（`xs.each_slice(2).with_index(1).each_with_object(m)`、ブロック `|(s, i), w|`）の仕様はまだなかった。

## 決めたこと

意味論は変えていない。新しい補題のファイルも足していない。

- 約束は既存の補題を重ねるだけで出る: `arr_slice_wi_chunkStopsE` などの `with_index(off)`・`each_with_index` の Enumerator の約束に、
  `ewo_enumr_chunkStopsE`（Enumerator に重ねた `each_with_object` の Enumerator）を重ねる。`%each_pack` の `i` 番目の値は組
  `[[区切り・窓, off + i], memo]`（`ewoRF (wiR …) memo lo`）
- `ewo_enumr_chunkStopsE` は中の値の関係がヒープの末尾への追加で保たれること（`RMono`）を求めるので、`with_index` の組の関係
  `wiR` について `wiR_mono` を SliceConsWiLemmas に足した
- 分解の引数は、`yield` で `%d0` に組 `[区切り・窓, off + i]` を、`w` に memo を受け取ったあと、多重代入 `s, i = %d0` を既存の
  `masgnM_vars_arr` で進める。代入のあとの環境は `("i", 番号) :: ("s", 区切り) :: ("w", memo) :: ("%d0", 組) :: 外の環境` になる
- 段の数は段階247 と同じ（メソッド表は `kk + 10`、`ewo_enumr_chunkStopsE` は `k := kk + 4`、中の `*_wi_chunkStopsE` は slice が
  `k := kk + 2`、cons と Range が `k := kk`）

仕様は tests/programs/arr_range_slice_cons_wi_ewo.rb（`Specs/ArrRangeSliceConsWiEwo`）に書いた。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `slice_wi_ewo_collect_call` | `m = []; xs.each_slice(k).with_index(1).each_with_object(m).any? { \|(s, i), w\| break nil if s[0] < 0; w << s[0]; s[0] > t + i }; m.size` | 足した数（`firstStopVal`） |
| `cons_ewi_ewo_count_up_call` | `m = []; xs.each_cons(2).each_with_index.each_with_object(m).count { \|(s, i), w\| break -1 if s[0] < 0; w << s[0]; s[1] > w[i] }` | `breakCntVal`（2つ目が1つ目より大きい窓の数、先頭が負の窓があれば -1） |
| `range_slice_wio_ewo_index_call` | `m = []; (lo..up).each_slice(k).with_index(o).each_with_object(m).find_index { \|(s, i), w\| break nil if s[0] > t; w << i; s[0] == u }; m.size` | 足した数（`firstStopVal`） |
| `range_cons_wi_ewo_find_call` | `m = []; (lo..up).each_cons(2).with_index(1).each_with_object(m).find { \|(s, i), w\| break nil if s[0] < 0; w << s[1]; s[1] > t }` | nil か、組 `[[窓, 1 + i], memo]`（`WiWinMemoAt`） |

CRuby・Spinel・意味論の出力は一致した。
