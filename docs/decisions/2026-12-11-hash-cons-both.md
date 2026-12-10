# Hash の each_cons で読み終えた組とまだ読んでいない組の両方を書き換える仕様（2026-12-11）

## 背景

docs/decisions/2026-12-10-hash-cons-last-add.md と docs/decisions/2026-12-11-array-iter-grow.md の次の候補に、
「Hash の each_cons のブロックが、読み終えた組とまだ読んでいない組の両方を書き換える形」を残した。これまでの例は片方ずつだった。

- `cycle_vals`（docs/decisions/2026-12-10-hash-cons-rewrite.md）: まだ読んでいない組だけを書き換える。書き換えは後の窓に入る
- `cons_last_add`（docs/decisions/2026-12-10-hash-cons-last-add.md）: 読み終えた組だけを書き換える。書き換えは後の窓に入らない

## 決めたこと

- `tests/programs/hash_cons_both.rb` の `cons_both(h, k)` は
  `h.each_cons(k) { |w| x = w[-1][0]; h[w[0][0]] = w[-1][1]; h[x + 1] = w[0][1] + w[-1][1] if h.key?(x + 1) }; h`。
  1つのブロックの中で、読み終えた組 `j`（窓の最初）と、まだ読んでいない組 `j + k` の両方を書き換える。
- キーが `0, 1, …, L - 1` の Hash では、窓に入る値は `gv`（はじめの `k` 個が元の値、その先は `k` 個前と1つ前の和。`k = 2` なら
  フィボナッチ数）になる。読み終えた組の書き換えは窓に入らないので、`gv` は書き換えた `w[0][0]` の値に左右されない。
  最後の Hash は、窓の最初になった組 `j`（`j + k ≤ L`）が `gv(j + k - 1)`、ほかが `gv(j)` になる。
- `Specs.HashConsBoth.cons_both_call` は `cycle_vals_call` と `cons_last_add_call` の写し。`hash_each_cons_mut` の読む組の列 `F` は
  `keyed (gv f K) 0 L`、`i` 個の窓を渡したあとの値は `stV`（`i` より前は `gv(x + K - 1)`、`i`〜`i + K - 1` は `gv(x)`、その先は元の値）。
  新しい一般の補題は要らなかった。窓に入る値が Integer に収まること（`∀ j < L, Fits c.mode (gv f K j)`）を前提にした
  （Spinel モードでは和があふれると例外になる）。

## Spinel との差

固定版の Spinel は回す前の値のまま窓を作る（既にある下書き `reports/2026-12-10-hash-slice-cons-stale-values.md`、T10）。
`hash_cons_both.rb` は `# spinel-bug:` でその下書きを指す。CRuby と意味論は一致した。

段階200 で見つけた `Array#sum { }` が始めの長さまでしか回らない差は、upstream（master 763c6ca16）で直っていることを段階200 で確かめ、
下書き `reports/2026-12-11-array-sum-block-grow.md` が Artifact にあることを確かめた。

## 次の候補

- Range の繰り返しが終わらない仕様（終わりのない Range の `each` などを break なしで回すと、どの上限でも `.outOfFuel`）
- Hash の `each_slice` で読み終えた組とまだ読んでいない組の両方を書き換える形
