# all?・none? のブロックが受け手の Hash に新しいキーを足そうとする形（2026-12-11）

## 背景

Hash の `each_with_object(memo)`（ブロックなし）の Enumerator の `any?`・`all?`・`none?` は、利用者のブロックが `break`・例外で
抜けても Hash の「動いている `each` の数」が戻ることまで示してきた（docs/decisions/2026-12-09-pred-exc-restore.md、
docs/decisions/2026-12-11-all-none-break.md）。前の段階は、次の候補に「外のブロックが受け手の Hash に `Hash#[]=` で新しいキーを
足そうとして RuntimeError になる形」を残していた。`each_slice`・`each_cons` を直接ブロックつきで呼ぶ形は
docs/decisions/2026-12-10-hash-slice-cons-inner-add.md で済んでいる。

## 決めたこと

意味論は変えていない。補題を1つ強めて、仕様の例 `tests/programs/hash_ewo_pred_inner_add.rb` を足した。

- `hash_ewo_pack_stopsETXI`（HashEwoLemmas）: `hash_ewo_pack_stopsETXH` の、値を渡すときの Hash の約束を `HashHas` から
  `HashIterAt … True`（組と既定値が変わっておらず、動いている `each` の数が 0 でない）に強めた形。証明は元の `hash_ewo_pack_stopsETXH`
  のもので、`hash_ewo_pack_stopsETXH` は `chunkStopsETX_mono_R` で系として残した（主張は変えていない）
- `all_inner_add(h, k)`: `h.each_with_object(k).all? { |kv, m| h[m] = 1 if kv[1] < 0; kv[1] <= m }` を `rescue RuntimeError` で囲み、
  そのあと `h[k] = 0`。負の組に出会うと、まだないキー `m` を足そうとして RuntimeError（`hash_set_busy`）になり、`rescue` のあとは
  Hash の数が 0 に戻っているので `h[k] = 0` が通る（`all_inner_add_call`）
- `none_inner_add(h, k)`: `all?` を `none?` に、`kv[1] <= m` を `kv[1] > m` にした形（`none_inner_add_call`）
- 2つの値は同じ `innerAddVal`（止まる組がなければ true、最初の止まる組が負なら nil、`t` より大きければ false）。止まる組の判定
  `stopQ` と `find?_of_take` は Specs/HashEwoPredRaise のものを使う
- 前提は、Hash のどのキーも `k` でないこと。`k` がすでにキーなら `h[m] = 1` は例外にならずに値を書き換え、そのあとの組の値が変わる
  ので、別の形になる

## Spinel との差

Spinel は回している最中の Hash へのキーの追加を例外にしない（既知の reports/2026-12-01-hash-map-add-key.md）。負の組のあとも回り続けて
`all?`・`none?` が false を返す。CRuby と意味論は一致する。

## 次の候補

- `k` がすでにキーのとき（回している最中に既存のキーの値を書き換えると、あとの組の値が変わる）
- Range の `each_with_index`・`with_index` の Enumerator の `all?`・`none?` の `break`（`range_ewi_pack_stopsE` を同じように重ねる）
