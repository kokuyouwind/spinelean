# 一番内側を `reverse_each` の重ねにした `with_index(o)` の Enumerator を `reverse_each` で包んで回す形（2026-12-08）

## 背景

`xs.each.with_index(1).reverse_each { ... }` と、一番内側を Range・`n.times` にした形は、一般形 `wi_reverse_each_stopsE` で書ける
ようになった（docs/decisions/2026-12-08-wi-reverse-each.md・docs/decisions/2026-12-08-range-wi-reverse-each.md）。次の候補の1つが、
`with_index(o)` が包む Enumerator を `reverse_each` の Enumerator にした形（`xs.each.reverse_each.with_index(1).reverse_each { ... }`）
だった。もう1つの候補だった `each_with_index.reject` は、`select` の版（docs/decisions/2026-12-08-ewi-select-raise.md）を
置き換えるだけで新しいことを確かめないので、こちらを選んだ。

`wi_reverse_each_stopsE` に中の `reverse_each` の重ねの `ChunkStopsE`（`revChainS_chunkStopsE`）を渡すには、2つの食い違いがあった。

- 外の `reverse_each` は値を集める配列を番地 `L` に置き、利用者のブロックの代わりに渡すブロックはその配列を書き換える。
  中の `reverse_each` を呼ぶときのヒープは `L` より長いので、`revChainS_chunkStopsE` の前提「ブロックは呼び出しより後ろの番地だけを
  書き換える」が成り立たない
- 中の `reverse_each` は呼ぶときのヒープの長さの番地に値を集める配列を置く。`wi_reverse_each_stopsE` の中の前提 `hb` は、
  `reverse_each` の書き換えのあとのどのヒープについても言う形で、ヒープの長さが `L` 以下の場合も含んでいた

## 決めたこと

補題を2つ一般化し、それを使う補題を1つ足した。意味論は変えていない。

- `revSrc_chunkStopsEd`・`revChainS_chunkStopsEMd`: ブロックが書き換えてよい番地を「呼び出しより後ろ」から「Enumerator の番地より
  後ろ」に広げた形（呼び出しより前の番地でもよい）。重ねの Enumerator と一番内側の配列はどれも Enumerator の番地以下にあるので、
  証明はそのまま通る。元の `revSrc_chunkStopsE`・`revChainS_chunkStopsEM` は主張を変えず、この系として証明し直した
- `wi_reverse_each_stopsEL`: 中の前提 `hb` を、ヒープの長さが `L + 1` のとき（外の `reverse_each` が `%r` を置いたあと）だけで
  よい形にした。元の `wi_reverse_each_stopsE` は主張を変えず、この系として証明し直した
- `revChainS_wi_reverse_each_stopsE`（`RevWiRevEachLemmas.lean`）: `b` が `RevChainS h s ys m b` なら、`i` 回目に組
  `[zs[n - 1 - i], o + (n - 1 - i)]`（`zs = revIter m ys`）を渡す

仕様の例として `tests/programs/rev_wi_rev_src.rb` と `Specs/RevWiRevSrc.lean` を足した。

- `rev_wi_rev_down_call`: `xs.each.reverse_each.with_index(1).reverse_each { |x, i| raise IndexError if i < m; t += x * i }` を
  `rescue IndexError` で囲んだメソッドは、前から `min L (L + 1 - m).toNat` 個の要素に後ろから数えた位置を掛けた和を返す
  （`L` は配列の要素の数）
- `range_rev_wi_rev_call`: `(lo..up).each.reverse_each.with_index(1).reverse_each { |x, i| break if x > m; t += x * i }` は、
  前から `m` 以下の要素に後ろから数えた位置を掛けた和を返す

## Spinel との差

固定した版の Spinel は、`Enumerator` の `with_index` に続く `reverse_each` をコンパイル時に断る（これまでと同じ）。
`tests/programs/rev_wi_rev_src.rb` に `# spinel-refuses:` の印をつけた。CRuby と意味論は一致する。

## 次の候補

- 一番内側を `each_slice`・`each_cons` の Enumerator にした `with_index(o).reverse_each`（`revChainS_chunkStopsEMd` と同じく、
  書き換えてよい番地を Enumerator の番地で区切る形が要る）
- `each_with_index.reject` の版
