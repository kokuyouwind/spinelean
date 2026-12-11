# 引数を省いた with_index と each_with_index の Enumerator で、ブロックが受け手の Hash の値を書き換える形（2026-12-11）

## 背景

docs/decisions/2026-12-11-hash-wi-rewrite.md は、`h.each_cons(k).with_index(o).count { |w, i| ... }` のように窓に番号をつけて回しながら
ブロックが Hash の値を書き換える形を示した。ただ、Enumerator を作る補題 `with_index_enumr` は引数ありの形しかないので、例は
`with_index(1)` にしていた。次の候補に「引数を省いた形（`with_index` だけ・`each_with_index`）の Enumerator を作る補題」と
「値を2つ渡す Enumerator の `find`」を残した。

## 決めたこと

意味論は変えていない。

- `with_index_enumr_noarg`（WithIndexNoArgLemmas）: `e.with_index`（引数なし・ブロックなし）は、`with_index(0)` と同じ状態
  （覚えたメソッド `with_index`、引数 0、位置 0）の Enumerator をヒープの末尾に作る。`Enumerator#with_index` の省ける引数は
  `enumOptU` で既定値を入れ、`enumU` が真なら番号を 0 から始める。ブロックなしの `each_with_index` は既に `each_with_index_enumr`
  （EndlessWithIndexLemmas）が同じ状態を作ると言っていたので、どちらも `wi_chunkStopsETXSG`（`off = 0`）にそのまま渡せる
- 値を2つ渡す Enumerator の `find` は、新しい受け側の補題を作らなかった。`Enumerator#find`（`enumrFindBody`）は `%each_pack` から
  組 `[窓, 番号]` の配列を1つの値として受け取り、ブロックの引数 `|w, i|` には `yieldArgs` が分けて渡す。なので値を1つ渡す
  `enumr_find_TXBSG` に、`with_index` の `%each_pack` が渡す値の形 `wiR` をそのまま入れればよい。見つけたときの値は `wiR` で言う
  （組の配列の番地・その中身 `[窓, 0 + i]`・窓が `assocConsR`）

仕様の例 `tests/programs/hash_ewi_rewrite.rb`（`Specs.HashEwiRewrite`）。書き換えは hash_wi_rewrite.rb と同じで、番号を 0 から数える:

- `cycle_ewi_count(h, k)`: `h.each_cons(k).each_with_index.count { |w, i| ... ; w[k - 1][1] > i }`
- `cycle_wi0_find_index(h, k)`: `h.each_cons(k).with_index.find_index { ... }`
- `cycle_wi0_find(h, k)`: `h.each_cons(k).with_index.find { ... }`。見つけた窓と番号の組を返す
- `carry_ewi_any(h, k)`: `h.each_slice(k).each_with_index.any? { |s, i| ...; s[0][1] < i }`

番号は `wiR` の `off + i` の形のまま `0 + i` と書いた（`cycEwi`・`carLt`）。`i` に直すと、`with_index` の補題から出る値の形と
合わせるための書き換えが証明のあちこちに要る。

## Spinel との差

Spinel は回す前の値のまま窓・区切りを作る（下書き reports/2026-12-10-hash-slice-cons-stale-values.md と同じ差）。
`cycle_ewi_count({ 0 => 5, 1 => -7, 2 => 0, 3 => 0, 4 => 0 }, 2)` は CRuby と意味論が 2、Spinel が 0。
`cycle_wi0_find({ 0 => -5, 1 => -9, 2 => 9, 3 => 9, 4 => 9 }, 2)` は CRuby と意味論が nil、Spinel が `[[[1, -9], [2, 9]], 1]`。
`carry_ewi_any({ 0 => 5, 1 => 0, 2 => -5, 3 => 0, 4 => -2, 5 => 0 }, 2)` は CRuby と意味論が false、Spinel が true。

## 次の候補

- `find` で見つけた窓の中身（`assocConsR`）を、組の値まで言い直す補題（今は読む組の列 `F` の位置で言う）
- 区切り（`each_slice`）に `with_index` を重ねた `find`・`find_index`、`all?`・`none?`
- 配列・Range の `each_cons`・`each_slice` に引数を省いた `with_index` を重ねた形（書き換えなし）
