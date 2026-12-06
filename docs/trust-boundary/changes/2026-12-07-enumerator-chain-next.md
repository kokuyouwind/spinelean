# 段階126: Enumerator を受け手にした each_slice・each_cons・reverse_each の Enumerator の next

docs/decisions/2026-12-07-enumerator-chain-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`enumr_each_slice_stopsW`** | 受け手の Enumerator の `%each_pack` が値の列 `ys` を順に渡して終わるなら、その `each_slice(n)`（`0 < n < 2^62`）は塊 `sliceAt ys n i` の新しい配列を順に渡して終わる（`EnumrSliceNextLemmas.lean`） |
| **`enumr_slice_enumr_packStopsW`** | その `each_slice` の Enumerator の `%each_pack` も同じ |
| **`slice_nextOkNil`** | 受け手の `%next_ok` が nil で `%restartable` が true なら、`each_slice` の Enumerator の `%next_ok` も nil |
| **`times_slice_next`**・**`times_slice_next_end`** | `n.times.each_slice(m)` の `next` は `i` 番目の塊の新しい配列を返し、最後まで回ったら StopIteration |
| `seq_enum_pack_W`・`times_packStopsW`・`slicePart` とその補題・`SliceInv`・`slice_blk_step`・`enumr_slice_pack_unfold`・`restartable_int`・`times_slice_src` ほか | 上の補題の部品 |
| **`Specs.EnumeratorChainNextSpec.slice_count_call`** | `n.times.each_slice(w)` を `loop` と `next` で最後まで回した回数は `sliceLen n.toNat w`（`tests/programs/enumerator_chain_next_spec.rb`） |
| **`Specs.EnumeratorChainNextSpec.first_slice_call`** | `n > 0` なら `n.times.each_slice(w).next` は `[0, …, min(n, w) - 1]` |

## 主張の変更

凍結した主張は変えていない。既存の補題を次のとおり強めた（結論を足しただけで、前提は変えていない）。

- `enumr_size_arg_enumr`・`enumr_each_slice_enumr`・`enumr_each_cons_enumr`（`EnumrChainLemmas.lean`）: 作った Enumerator の
  `@%pos`・`@%done`・`@%has_peek` が nil であることを結論に足した（作った直後の `EnumSt` を出すため）。呼ぶ側
  （`Specs/EnumeratorChainSpec.lean`）は足した結論を捨てるだけ

## 意味論の範囲

- Enumerator を受け手にした `each_slice`・`each_cons`・`reverse_each` の Enumerator の `next`・`peek` を、元をたどった受け手が
  Integer・Range・ArithmeticSequence の内部の配列なら扱うようにした（新しい内部のメソッド `Enumerator#%restartable`）。
  受け手が Array・Hash・String などの形は意味論の対象外のまま
- テストプログラム: `enumerator_chain_next.rb`（CRuby・Spinel・意味論で一致）、`enumerator_chain_next_more.rb`（`spinel-refuses`）、
  `enumerator_chain_next_spec.rb`

## 信頼する基盤

変えていない。
