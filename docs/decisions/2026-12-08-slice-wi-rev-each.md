# 一番内側を `each_slice`・`each_cons` にした `with_index(o)` の Enumerator を `reverse_each` で包んで回す形（2026-12-08）

## 背景

`with_index(o).reverse_each` は、一番内側を配列・Range・`n.times` にした形と、それを `reverse_each` で重ねた形まで書けるように
なった（docs/decisions/2026-12-08-rev-wi-rev-each.md）。そこで挙げた次の候補が、`with_index(o)` が包む Enumerator を
`each_slice(n)`・`each_cons(n)` の Enumerator にした形（`n.times.each_slice(k).with_index(1).reverse_each { ... }`）だった。

`each_slice`・`each_cons` が渡す値は、回すたびにヒープに作る新しい配列（区切り・窓）である。外の `reverse_each` は値をいったん
配列 `%r`（番地 `L`）に集めてから後ろから渡すので、集めてから渡すまでのあいだにヒープの番地 `L` と利用者のブロックの書き換え `W` が
起きても、区切り・窓の配列の中身が崩れないことを言う必要があった。これまでの補題は2つの点で足りなかった。

- `wi_reverse_each_stopsEL` は中の Enumerator が渡す値を値の列 `seqR ys` に限っていて、ヒープの配列を渡す形を受けられない
- `enumr_each_slice_stopsGE`・`enumr_each_cons_stopsGE` が言う区切り・窓の値の関係（`eachSliceR`・`eachConsR`）は配列の中身だけで、
  その番地がどこにあるかを言わない。番地 `L` や `W` と重ならないことが出ない

## 決めたこと

意味論は変えず、補題を一般化した。元の補題は主張を変えず、どれも新しい補題の系として証明し直した。

- `slice_blk_stepEQ`（`EnumrSliceNextLemmas.lean`）: `each_slice` の `%each_pack` に渡すブロックの1回ぶんを、組み立てかけの区切りの
  配列の番地が満たす条件 `Wq` つきにし、利用者のブロックに渡す区切りの番地が `Wq` を満たすことも渡す。`slice_blk_stepE` は系
- `cons_blk_stepEF`（`EnumrConsNextLemmas.lean`）: `each_cons` の同じ1回ぶんで、利用者のブロックに渡す窓の写しの番地が呼び出しより
  後ろにあることも渡す。`cons_blk_stepE` は系
- `enumr_each_slice_stopsGEF`・`enumr_each_cons_stopsGEF`（`SliceConsStopsELemmas.lean`）: 渡す区切り・窓の配列の番地が呼び出しの
  前のヒープより後ろにあることも言う形。`enumr_each_slice_stopsGE`・`enumr_each_cons_stopsGE` は系
- `revChainS_each_slice_stopsEW`・`revChainS_each_cons_stopsEW`: `reverse_each` の重ねの `each_slice(n)`・`each_cons(n)` で、ブロックが
  Enumerator より後ろで呼び出しより前の番地を書き換えてよい形（`revChainS_chunkStopsEMd` を使う）。`W` のない元の形は系
- `wi_reverse_each_stopsELR`（`WiRevEachLemmas.lean`）: 中の Enumerator が渡す値をヒープの関係 `R0` で受ける形。`R0` はヒープの末尾に
  足しても、`reverse_each` が書き換える番地の書き換えでも崩れないこと。`wi_reverse_each_stopsEL` は系
- `revChainS_slice_wi_reverse_each_stopsE`・`revChainS_cons_wi_reverse_each_stopsE`（`SliceWiRevEachLemmas.lean`）: `i` 回目に、番地
  `L + 1` 以上の組の配列 `[x, o + (S - 1 - i)]`（`x` は番地 `L + 1` 以上の区切り・窓の配列）を渡す。ブロックは成功して進むか、`break` か
  例外で抜けてよい

仕様の例として `tests/programs/slice_wi_rev_each.rb` と `Specs/SliceWiRevEach.lean` を足した。

- `slice_wi_rev_call`: `n.times.each_slice(k).with_index(1).reverse_each { |s, i| raise IndexError if i < m; t += s.length }` を
  `rescue IndexError` で囲んだメソッドは `n - min n ((m - 1).toNat * k)` を返す（位置が `m` 以上の区切りの長さの和）
- `cons_wi_rev_call`: `n.times.each_cons(k).with_index(1).reverse_each { |w, i| break if i < m; t += w.length }` は
  `k * min S (S + 1 - m).toNat`（`S = n + 1 - k` は窓の数）を返す

## Spinel との差

固定した版の Spinel は、`Enumerator` の `with_index` に続く `reverse_each` をコンパイル時に断る（これまでと同じ）。
`tests/programs/slice_wi_rev_each.rb` に `# spinel-refuses:` の印をつけた。CRuby と意味論は一致する。

## 次の候補

- 一番内側を配列・Range にした `each_slice`・`each_cons` の `with_index(o).reverse_each`（`RevChainS` の `.arr`・`.range` は同じ補題で書ける
  ので、仕様の例を足すだけ）
- `each_with_index.reject` の版
