# Hash の each_slice・each_cons の述語のブロックが受け手の Hash の値を書き換える形（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-ewo-find-rewrite.md は、次の候補に「Hash の `each_slice`・`each_cons` の Enumerator の述語で値を
書き換える形」を残した。今の `hash_slice_enumr_chunkStopsETX`・`hash_cons_enumr_chunkStopsETX` は回す前の組の列で値を言う。
ブロックが回している最中に受け手の Hash の値を書き換えると、まだ読んでいない組の値は書き換えたあとの値になる。

`each_with_object` の `hash_ewo_pack_stopsETXS` は「その都度、今のヒープの組を読む」形（`ChunkStopsETXS` の `R` が今のヒープで
値を言う）で済んだ。`each_cons`・`each_slice` はそうはいかない。窓や区切りは前に読んだ組を持ち越すので、渡す値は今のヒープだけでは
決まらない（`each_cons(2)` の窓 `[前の組, 今の組]` の前の組は、1つ前の回で読んだ値）。

## 決めたこと

意味論は変えていない。読む組の列 `F` を呼ぶ側が前もって決め、「読むときに Hash の組がその列のとおり」を呼ぶ側の不変条件で保証する
約束を足した。

- `ChunkStopsETXSG`（TmpWriteReadProtocol）: `ChunkStopsETXS` に、呼ぶ側の不変条件 `J i s` が成り立つ状態のヒープで条件 `G i` が
  成り立つ、という前提を足した形。`R` は `F` で値を言うので回す前の形のまま使える。`ChunkStopsETXS`・`ChunkStopsETX` からは
  `G` を自明にして移れる（`chunkStopsETXSG_of_ETXS`・`chunkStopsETXSG_of_ETX`）。受け渡しの段 `chunkStopsETXSG_fwd`・`_layer` も足した
- `hashConsRead a F n i`・`hashSliceRead a F n i`（HashSliceConsRewriteLemmas）: `i` 番目の窓・区切りを作るときに読む組（`j + 1 - n = i`・
  `j / n = i` の `j`）が、そのときの番地 `a` の Hash で `F[j]` であること
- `hash_cons_enumr_chunkStopsETXSG`・`hash_slice_enumr_chunkStopsETXSG`: Hash の `each_cons(n)`・`each_slice(n)` の Enumerator の
  `%each_pack` がその約束を満たす。証明は既にある `hash_each_cons_mut`・`hash_each_slice_mutL`（読むたびに Hash を調べる形）を使う
- 受け側は `enumr_pred_TXBSG`（`any?`・`all?`・`none?`）・`enumr_find_TXBSG`・`enumr_count_TXSG` に一般化し、元の `enumr_pred_TXB`・
  `enumr_find_TXBS`・`enumr_count_TX` は同じ主張の系として残した

`G` を今のヒープの値で言う形（`ChunkStopsETXS` の `R` を今のヒープで言う形）も考えたが、窓が前の組を持ち越す以上、渡す値を今の
ヒープだけで言えない。読む組を前もって決めて不変条件で守らせる形なら、呼ぶ側は「書き換えたあとの値の列」を `F` に書けばよい。

仕様の例 `tests/programs/hash_slice_cons_pred_rewrite.rb`（`Specs.HashSliceConsPredRewrite`）:

- `cycle_count(h, k)`: `h.each_cons(k).count { |w| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] > 0 }`。窓の最後の組は
  書き換えのあとに読むので、値ははじめの `k` 個を繰り返した列（`hash_cons_rewrite.rb` の `cycle_vals` と同じ）
- `cycle_all(h, k, t)`: 同じ書き換えで `all? { ... w[k - 1][1] <= t }`
- `carry_count(h, k)`: `h.each_slice(k).count { |s| x = s[0][0] + k; h[x] = s[0][1] if h.key?(x); s[0][1] > 0 }`。どの区切りの
  最初の組の値もはじめの組の値になる

## Spinel との差

Spinel は回す前の値のまま窓・区切りを作る。下書き reports/2026-12-10-hash-slice-cons-stale-values.md と同じ差で、例を足した
（`cycle_count({ 0 => 5, 1 => -7, 2 => 0, 3 => 0, 4 => 0 }, 2)` は CRuby と意味論が 2、Spinel が 0）。

## 次の候補

- `enumr_find_TXBSG` を使う仕様の例（`each_cons` の `find` で値を書き換える形）
- 値を2つ渡す Enumerator（`each_with_index` など）の述語を `ChunkStopsETXSG` に広げる
