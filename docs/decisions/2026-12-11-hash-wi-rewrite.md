# Hash の each_slice・each_cons に with_index を重ねた Enumerator で、ブロックが受け手の Hash の値を書き換える形（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-slice-cons-find-rewrite.md は、次の候補に「値を2つ渡す Enumerator（`each_with_index` など）の述語を
`ChunkStopsETXSG` に広げる」を残した。値を2つ渡す受け側（`enumr_pred_twoTXBS`・`enumr_find_index_twoTXBS`・`enumr_count_twoTXS`）は
`ChunkStopsETXS`（渡す値を渡すときのヒープだけで言う形）でしか言えず、`with_index(o)` の Enumerator の `%each_pack`（`wi_chunkStopsET`）も
ブロックが受け手の Hash を書き換えない形（`ChunkStopsET`）でしか言えなかった。なので `h.each_cons(k).with_index(o).count { |w, i| ... }`
のように、窓に番号をつけて回しながらブロックが Hash の値を書き換える形は言えなかった。

## 決めたこと

意味論は変えていない。

- `wi_chunkStopsETXSG`（WiSelfLemmas）: `with_index(o)` の Enumerator の `%each_pack` を、中の Enumerator の `%each_pack` が
  `ChunkStopsETXSG` を満たすときの形で述べる。`with_index` は組の配列 `[x, o + i]` をヒープの末尾に足すだけなので、`SR`・`TR` が
  末尾への追加で成り立ち、`SR` が推移的なら同じ約束になる（Hash の `HashShape`・`HashCntOnly` はどちらも満たす。`hashShape_append` を足した）
- 元の `wi_chunkStopsET` は、`wi_chunkStopsETXSG` の系として同じ主張で残した。証明を重ねて持たないように、`ChunkStopsETXSG` から
  `ChunkStopsETX` に戻す `chunkStopsETX_of_ETXSG`（`SR`・`TR`・`G` が自明な形。`chunkStopsETXSG_of_ETX` の逆）を足した
- 受け側 `enumr_count_twoTXSG`・`enumr_pred_twoTXBSG`・`enumr_find_index_twoTXBSG`: 値を2つ渡す Enumerator の `count`・`any?`/`all?`/`none?`・
  `find_index` を `ChunkStopsETXSG` に広げた形。前提 `hG`（`J` が成り立つ状態のヒープで `G`）を足し、`%each_pack` に渡す呼ぶ側の不変条件から
  `G` を出す。元の `*_twoTXS`・`*_twoTXBS` は `G` が自明な系として同じ主張で残した（一つの値の `enumr_count_TXSG` などと同じ置き換え）

仕様の例 `tests/programs/hash_wi_rewrite.rb`（`Specs.HashWiRewrite`）:

- `cycle_wi_count(h, k, o)`: `h.each_cons(k).with_index(o).count { |w, i| x = w[0][0] + k; h[x] = w[0][1] if h.key?(x); w[k - 1][1] > i }`。
  書き換えは `cycle_count` と同じで、`i` 番目の窓の最後の組の値は `g ((i + (k - 1)) % k)`。それが `o + i` より大きい窓の数を返し、Hash は
  はじめの `k` 個を繰り返した値になる
- `cycle_wi_find_index(h, k, o)`: 同じブロックで `find_index`。見つけた位置と、そのときの Hash（`i + 1` 個の窓の書き換えを終えたもの）
- `carry_wi_any(h, k)`: `h.each_slice(k).with_index(1).any? { |s, i| ...; s[0][1] < i }`。どの区切りの最初の組の値もはじめの組の値になるので、
  `g 0` が `1 + i` より小さい区切りがあるか

`with_index` の引数を省いた形（`with_index` だけ）は、Enumerator を作る補題 `with_index_enumr` が引数ありの形しかないので、例では `with_index(1)` にした。

## Spinel との差

Spinel は回す前の値のまま窓・区切りを作る（下書き reports/2026-12-10-hash-slice-cons-stale-values.md と同じ差）。`with_index` を重ねても同じ。
`cycle_wi_count({ 0 => 5, 1 => -7, 2 => 0, 3 => 0, 4 => 0 }, 2, 0)` は CRuby と意味論が 2、Spinel が 0。
`cycle_wi_find_index({ 0 => -5, 1 => -9, 2 => 9, 3 => 9, 4 => 9 }, 2, -3)` は CRuby と意味論が nil、Spinel が 1。
`carry_wi_any({ 0 => 5, 1 => 0, 2 => -5, 3 => 0, 4 => -2, 5 => 0 }, 2)` は CRuby と意味論が false、Spinel が true。

## 次の候補

- `with_index` の引数を省いた形（`with_index` だけ・`each_with_index`）の Enumerator を作る補題
- `find` で見つけた窓の中身（`assocConsR`）を、組の値まで言い直す補題（今は読む組の列 `F` の位置で言う）
- 値を2つ渡す Enumerator の `find`（`enumr_find_TXBSG` は値を分けないので、`with_index` の `find` は組 `[窓, 番号]` を返す形で言える）
