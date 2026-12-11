# inject・reduce のブロックを break で抜ける形（2026-12-12）

## 背景

`inject`・`reduce` の仕様の補題は `injectO_pure`（ブロックが状態を変えずに値を返すだけの形）しかなかった。
`each_slice`・`each_cons`・`with_index` に `all?`・`any?`・`find` などを重ねて `break` で抜ける形は段階239 までにほぼ出そろったので、
窓・区切りを離れて、畳み込みのブロックを `break` で抜ける形を証明できるようにする。
`xs.inject(0) { |a, x| break a if x > u; a + x }` のような「途中まで足して止める」書き方は、ふつうの Ruby でよく見る。

## 決めたこと

意味論は変えていない。補題と仕様を足した。

- `InjectBreakLemmas` に `injBrk`（途中の値の左からの畳み込みで、ブロックの値が `Except Value Value` の `error v` なら `break v` で止まる）と
  `injBrkVal`（`break` の値か、最後の途中の値。空で初期値がなければ nil）を置いた
- `injectO_brk`: 状態を変えないブロックが、途中の値 `m` と要素 `x` で `(g m x).mapError .brk` を返すとき、`inject` は
  `injBrkVal (injBrk g init ys)` を返し状態を変えない。前提の形は `injectO_pure` と同じ（途中の値についての前提は、そこまでの
  畳み込みが `break` せずに `some m` になったときだけ要る）
- `injectO_pure` は残した（既存の仕様が使っていて、`g` を `ok` で包むだけの系なので、置き換えても短くならない）

仕様は tests/programs/inject_break.rb（`Specs/InjectBreak`）に書いた。

| 仕様 | Ruby | 値 |
| --- | --- | --- |
| `sum_until_call` | `xs.inject(0) { \|a, x\| break a if x > u; a + x }` | 先頭から `u` 以下が続くあいだの和（`takeWhile` の和） |
| `max_until_neg_call` | `xs.inject { \|a, x\| break a if x < 0; a > x ? a : x }` | 先頭と、2つ目から負の要素の手前までの最大（先頭は負でも調べない。空なら nil） |
| `tri_below_call` | `(1..n).reduce(0) { \|a, x\| break a if a + x > u; a + x }` | `capSum u 0 [1, …, n]`（和が `u` を超える手前まで） |
| `first_big_call` | `xs.reduce(0) { \|a, x\| break x if x > u; a }` | 最初の `u` より大きい要素（なければ 0） |

`max_until_neg` は、初期値のない `inject` が最初の要素をブロックに渡さないことを値に写している（`[-1, 5].inject { … }` は -1 を
返さずに 5 まで見る）。CRuby・Spinel・意味論の出力は一致した。

`each_with_object` に `break` を重ねる形は、配列・Range では Enumerator を経由する（`each_with_object` は Ruby で書いた組み込み）ので、
別の段階で扱う。
