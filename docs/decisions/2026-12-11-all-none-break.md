# all?・none? のブロックを利用者の break で抜ける例と with_index への当てはめ（2026-12-11）

## 背景

値を2つ渡す Enumerator の `any?`・`all?`・`none?` は、利用者のブロックの `break` を通す `enumr_pred_twoTXB` になった
（docs/decisions/2026-12-10-two-value-pred-break.md）。仕様の例は Hash の `each_with_object` の `any?` だけで、次の候補に
「`all?`・`none?` の `break` の例、`with_index`・`each_with_index` の Enumerator への当てはめ」を残していた。

## 決めたこと

意味論も補題も変えていない。仕様の例 `tests/programs/enumr_all_none_break.rb` を足した。

- `ewi_all_below(xs, t)`: `xs.each_with_index.all? { |x, i| break i if x < 0; x < t }`。配列の `each_with_index` の Enumerator の
  `%each_pack`（`arr_ewi_pack_stopsE`、`ChunkStopsE`）を `chunkStopsET_of_E`・`chunkStopsETB_of_ET`・`chunkStopsETX_of_B` で
  `B`・`X` が偽の `ChunkStopsETX` にして、`enumr_pred_twoTXB` に重ねる。配列は回しているあいだに書き換えて戻す番地がないので、
  `break` のあとのヒープの約束は要らない。`break i` の値（添字）がそのままメソッドの値になる（`ewi_all_below_call`）
- `wi_none_fixed(xs)`: `xs.each.with_index(1).none? { |x, i| break nil if x < 0; x == i }`。`with_index(1)` の Enumerator の
  `%each_pack`（`arr_wi_chunkStopsE`）を同じように重ねる（`wi_none_fixed_call`。番号が整数のモードに収まることを前提にする）
- `ewo_none_break_add(h, k)`: Hash の `each_with_object(k).none?` を `break nil` で抜けたあとに `h[k] = 0`。`any_break_add`
  （Specs/HashEwoAnyBreak）の `any?` を `none?` にした形で、`break` のあとも Hash の「動いている `each` の数」が戻る
  （`ewo_none_break_add_call`）
- 「最初に止まる位置」で値を書く `firstStopVal` と、その2つの補題（止まる位置がない・ある）を仕様のファイルに置いた。
  `headAnyVal`（Specs/HashSliceConsPredUniq）と同じ形で、`all?`・`none?` のように止まる位置ごとに値が違う場合に使う

## Spinel との差

なし（CRuby・Spinel・意味論が一致する）。

## 次の候補

- 外のブロックが受け手の Hash に `Hash#[]=` で新しいキーを足そうとして RuntimeError になる形（回している最中のキーの追加）
- Range の `each_with_index`・`with_index` の Enumerator の `all?`・`none?` の `break`（`range_ewi_pack_stopsE` を同じように重ねる）
