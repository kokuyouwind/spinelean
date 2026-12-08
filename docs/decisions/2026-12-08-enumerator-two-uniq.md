# 値を2つ渡す Enumerator の uniq の仕様と、with_index(off)・Range を元にした Enumerator への当てはめ（2026-12-08）

## 背景

docs/decisions/2026-12-08-enumerator-two-specs.md で、値を2つ渡す Enumerator（`each_with_index`・`with_index`・`each_with_object`）の
`count`・`any?`・`all?`・`none?` の一般の仕様を足し、配列の `each_with_index` の Enumerator に当てはめた。分けて渡すメソッド
（`enumValsNames`）のうち `uniq` には、値を1つ渡す Enumerator の版も含めて一般の仕様がなかった。当てはめた例も配列の
`each_with_index` だけだった。

CRuby 4.0.4 では、`[5, 5, 7].each_with_index.uniq { |x, i| x }` は `[[5, 0], [7, 2]]`、`{ |x| x }` でも同じ。ブロックには2つの値を
分けて渡し、残すのは2つをまとめた配列。意味論も同じ（`enumrValsE` が `yield(%x)` を `yield(%x[0], %x[1])` にし、結果の配列には
`%each_pack` がまとめた配列 `%x` を入れる）。

## 決めたこと

- 値を2つ渡す Enumerator の `uniq { ... }` の一般の仕様 `enumr_uniq_two` を足す（`EnumrTwoUniqLemmas.lean`）。不変条件は
  「それまでのまとめた配列とキーの組の列 `Z`」で持ち、結果は `(uniqByL (keyNorm ∘ Prod.snd) Z).map Prod.fst`。ブロックの前提は
  `count` と同じく、分けた2つの値 `[x0, x1]` を受けたときの形で書く（引数1つのブロックにも使える）。キーは Hash のキーにできる
  種類の値（`hashKeyLike`）で、NaN ならそれまでのキーに NaN がないこと
- 本体のブロックの1回は `uniq_two_step`（`uniq_blk_step` の、値を分けて渡す形）。`uniq_blk_step` は本体の式が違う
  （`uniqBodyE.splitYield`）のでそのまま使えず、同じ形の証明を書いた
- 当てはめの例: 配列の `each` の `with_index(off)` の Enumerator（`arr_wi_chunkStopsE`）と Range の `each_with_index` の
  Enumerator（`range_ewi_pack_stopsE`）に、`count`・`any?`・`uniq` を重ねる。`each_with_object` の Enumerator の `%each_pack` には
  まだ例外で抜けてよい形の補題（`ChunkStopsE`）がないので、当てはめは次に回す

## テスト

- `tests/programs/enumr_two_uniq.rb`: each_with_index・Range の each_with_index の Enumerator の uniq（定理の対象）。Spinel は
  値を2つ渡す Enumerator の uniq をコンパイルしない（unsupported call）ので `# spinel-refuses`
- `tests/programs/enumr_two_apply.rb`: with_index(off) の count・any? と、Range の each_with_index の count（定理の対象。
  CRuby・Spinel・意味論で一致）
