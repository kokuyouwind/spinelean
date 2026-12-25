# 64ビットの境界の Integer を、添字・個数・長さ・幅として渡したとき（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-boundary-ints.md](../../decisions/2026-12-24-boundary-ints.md)。

## 補題と定理

公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

| 定理 | 内容 |
| --- | --- |
| **`arrIndexE_cases`** | どんな Integer `i` でも、`xs[i]` は、`long` に収まらなければ RangeError、`-長さ ≤ i < 長さ` なら要素、ほかは nil（`BoundaryLemmas.lean`） |
| **`strIndexE_cases`** | String の `s[i]` の同じ定理（`BoundaryLemmas.lean`） |
| **`Int64Index.pick_call`**・**`Int64Index.letter_call`** | `def pick(xs, i) = xs[i]` と、String の同じメソッドの結果を、どんな Integer `i` でも決める（`tests/programs/int64_index.rb`） |
| `Int64Index.pick_boundary` | どんな配列でも、`2^63 - 1` 番目は nil、`2^63` 番目は RangeError |
| `table_call_index` | 本体が添字を読むだけのメソッドの呼び出し（`IndexCallLemmas.lean`） |
| `arrIndexE_big`・`strIndexE_big` | `long` に収まらない添字は RangeError |
| `arrIndexE_natCast`・`arrIndexE_of_eq`・`arrIndexE_ints`・`strIndexE_natCast` | 配列や文字列の中を指す添字なら、`long` に収まることを示さなくてよい |
| `inInt64_iff`・`inInt64_false_iff` | `long` に収まるかを不等式で書いた形（`BignumLemmas.lean` から移した） |
| `arr_index_lit_run` | `long` に収まる添字の `xs[i]`。添字がリテラルなら前提は自動で示される（`HeapLemmas.lean`） |

## 主張の変更

`Correct.lean` の凍結した主張は変えていない。境界の値で意味論の結果が変わったので、「どんな Integer でも成り立つ」と書いてあった途中の補題と
仕様の主張を、次のように変えた。前の主張は、直した意味論では成り立たない。

### 前提を足さずに、結論を正しい式に変えたもの

| 補題 | 前の結論 | 今の結論 |
| --- | --- | --- |
| `evalSend_index` | `.ok (strIndex s i)` | `strIndexE s i` |
| `arr_index_run` | `(.ok (arrIndex ys i), st)` | `(arrIndexE ys i, st)`（前の形は、`long` に収まる添字の `arr_index_lit_run` として残した） |
| `LevelNames.name_of_call` | `(.ok (arrIndex xs level), st)` | `(arrIndexE xs level, st)` |
| `memoVals_snoc_at`（`ArrRangeSliceConsEwoWi`・`ArrRangeSliceConsWiEwo`） | `arrIndex … = v` | `arrIndexE … = .ok v` |
| `arr_insert_run` | 失敗したときの例外が `e` | `aryHugeIdx mode i e`（`ARY_MAX_SIZE` 以上の位置は IndexError） |

`strIndexE`・`arrIndexE` は、`long` に収まる添字では前の値、収まらない添字では RangeError になる。

### 「`long` に収まる」という前提を足したもの

理由はどれも同じ。`long` に収まらない値を渡すと、CRuby も Spinel も RangeError にするので、前の結論は成り立たない。
結論は変えていない。

| 補題・仕様 | 足した前提 |
| --- | --- |
| `dispatch_str_index`・`arr_insert_none_run` | `inInt64 i = true` |
| `arrInsertPos_small`・`ArrayUnshiftFloat.insert_at_small_call` | `-2^63 ≤ i` |
| `each_slice_nonpos` | `-2^63 ≤ k` |
| `eachSliceO_growL`・`eachSliceO_grow`・`eachSliceO_outOfFuel`・`eachSliceO_stops`・`each_slice_inv`・`each_slice_stops` | `k ≤ 2^63 - 1` |
| `arr_slice_enumr_chunkStopsE`・`arr_slice_wi_reverse_each_stopsE`・`arr_slice_wi_chunkStopsE`・`arr_slice_ewo_chunkStopsE` | `n ≤ 2^63 - 1` |
| `binopO_arr_times`・`evalBinOp_str_mul` | `n ≤ 2^63 - 1` |
| `arr_shift_n_run`・`arr_shift_neg_run`・`arr_aseq_last_n`・`enumr_aseq_last_n` | 個数が `long` に収まる |
| `dispatch_str_byteslice0`・`ByteTruncate.truncate_bytes_spec` | 長さが `2^63 - 1` 以下 |
| `StdinStripCr.slice_run` | 位置と長さが、`long` に収まるか文字列の長さ以下（`cntLong`） |
| `BlockTools.count_slices_call`・`ArrSliceBreakVal.arr_slice_break_neg_call`・`ArraySliceGrow.repeat_first_call`・`ArraySlicePadLast.pad_last_short_call`・`ArraySlicePadLast.pad_last_single_outOfFuel` | 区切りの大きさが `2^63 - 1` 以下 |
| `ArrayShiftUniq.take_front_call`・`ArithSeq.tail_of_call` | `n ≤ 2^63 - 1` |

### 「2^30 以下」という前提を足したもの

結果か、先に作る入れ物が 2^30 個を超える呼び出しは、CRuby で NoMemoryError になるかどうかが環境で変わるので、意味論の対象外にした。
そのため、上限は `long` より小さい 2^30 になる。結論は変えていない。

| 補題・仕様 | 足した前提 |
| --- | --- |
| `evalSend_str_rjust`・`evalSend_str_ljust`・`evalSend_str_rjust_utf8`・`evalSend_str_ljust_utf8`・`StringQueries.pad_num_call` | 幅が `-2^63` 以上 `2^30` 以下 |
| `evalSend_int_shl`・`IntBits.mul_pow2_call`・`IntBits.low_bits_call` | ずらす幅が `2^30` 以下 |
| `enumr_take_untilW`・`enumr_first_untilW`・`enumr_aseq_inf_take`・`enumr_aseq_inf_first`・`enumr_take_stopsW`・`enumr_take_seqR`・`enumr_arr_take`・`enumr_range_take`・`enumr_aseq_take` | 個数が `2^30` 以下 |
| `EndlessStep.first_k_call`・`EndlessTake.take_k_call`・`EnumSelfNext.first_upto_call`・`EnumeratorNewEndless.count_up_call` | 個数が `2^30` 以下 |
| `dispatch_array_obj_minmax_n` | 個数の上限が `2305843009213693951` から `2^30` になった |

### 名前や引数だけの変更

`dispatchO_str_alloc`・`dispatch_str_alloc`・`strBinOp_noOut`・`Good.arrTimesO`・`set_range_eq` は、モードの引数が増えた関数に合わせた。
`arr_rotate_big` は例外の名前が `rotateLongErr` から `longArgErr` になった（中身は同じ）。

## 意味論の範囲

- `arrIndexE`・`strIndexE`: 配列と String の添字。`long` に収まらなければ RangeError
- `longArgErr`・`intArgErr?`: C の `long`・`int` に変換できない引数の RangeError。添字・個数・長さ・幅・組の番号・基数・桁数を取る
  組み込みのメソッドが使う
- `strRangeEnd`: `s[a..2**63-1] = t` の終わり。CRuby は終わりに 1 を足してあふれ、Spinel は末尾まで読むので、モードで分けた
- `timesHugeE`・`hugeCntE`・`nminHugeE` など: 大きすぎる個数の ArgumentError
- 意味論の対象外に移したもの: 結果か、先に作る入れ物が 2^30 個を超える呼び出し（NoMemoryError になるかどうかが環境で変わる）と、
  Spinel の結果が CRuby と違う大きな個数（Spinel モードだけ）
- Integer の `floor`・`ceil`・`truncate` の桁数が `long` に収まって `int` に収まらないときは、Spinel が値を返すので Spinel モードの対象外
- テスト: `harness/boundary_int_check.rb`（式の一覧は `harness/boundary_int_cases.txt`。`harness/boundary_int_templates.txt` の約 200 個の形には
  境界の値を入れ、CRuby と Spinel のそれぞれを意味論の同じモードと比べる）、`tests/programs/int64_index.rb`・
  `tests/programs/int64_boundary_errors.rb`

## 信頼する基盤

- `harness/ast.rb`: `rescue` のあるファイルで、`Array.new` の大きさが 0 から 2^30 の間のリテラルでなければ、大きさの検査を足す
- `harness/ast_block_twin.rb`: ブロックつきの `max(n)`・`min(n)` の個数の検査を、先に行う
- `harness/source_rewrite_builtin_keywords.rb`・`harness/source_rewrite_random.rb`: `unpack` の `offset:` と `sample` の個数が `long` に収まらなければ RangeError
- `harness/ast.rb`: ASCII でない文字を UTF-8 以外の約束で書いたファイルは、読む前に断る
- `harness/source_rewrite_forms.rb`: `fetch` の書き換えが、`long` に収まらない添字で RangeError になるようにした
