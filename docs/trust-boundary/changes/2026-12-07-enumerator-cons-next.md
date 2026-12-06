# 段階127: Enumerator を受け手にした each_cons の一般の仕様と next、ビルドの警告の掃除

docs/decisions/2026-12-07-enumerator-cons-next.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`copy_run`** | 配列の写し `enumCopyE dst src st` は、`src` の配列の `st` 番目から後ろをヒープの末尾の新しい配列に写し、`%j` を長さにする（`EnumrConsNextLemmas.lean`。`copy_loop` が `while` の帰納法） |
| **`cons_blk_step`** | `each_cons` の `%each_pack` に渡すブロックの1回ぶん（不変条件 `ConsInv`、組み立てかけの窓 `consPart`） |
| **`enumr_each_cons_stopsW`** | 受け手の Enumerator の `%each_pack` が値の列 `ys` を順に渡して終わるなら、その `each_cons(n)`（`0 < n < 2^62`）は窓 `(ys.drop j).take n` の新しい配列を `ys.length + 1 - n` 個順に渡して終わる |
| **`enumr_cons_enumr_packStopsW`** | その `each_cons` の Enumerator の `%each_pack` も同じ |
| **`chain_nextOkNil`** | 受け手の `%next_ok` が nil で `%restartable` が true なら、`each_slice`・`each_cons`・`reverse_each` の Enumerator の `%next_ok` も nil（`EnumrSliceNextLemmas.lean`。`slice_nextOkNil` はその系） |
| **`times_cons_next`**・**`times_cons_next_end`** | `n.times.each_cons(m)` の `next` は `i` 番目の窓 `[i, …, i + m - 1]` の新しい配列を返し、最後まで回ったら StopIteration |
| `consLenEq_run`・`consShift_run`・`consPush_run`・`consEmit_run`・`consPart_*`・`eachConsR`・`enumr_cons_pack_unfold`・`times_cons_src` | 上の補題の部品 |
| **`Specs.EnumeratorConsNextSpec.cons_count_call`** | `n.times.each_cons(w)` を `loop` と `next` で最後まで回した回数は `n.toNat + 1 - w`（`tests/programs/enumerator_cons_next_spec.rb`） |
| **`Specs.EnumeratorConsNextSpec.first_cons_call`** | `w ≤ n` なら `n.times.each_cons(w).next` は `[0, …, w - 1]` |

## 主張の変更

凍結した主張は変えていない。既存の補題を次のとおり強めた（証明で使っていない仮定を外しただけ）。

- `enumr_each_with_index_endW`・`enumr_each_with_index_yields`・`enumr_each_with_index_errW`・`enumr_each_with_index_untilW`
  （`fieldsGet h a = some fs` と `Env.lookup fs enumrMeth = .sym sm`、暗黙の `fs`・`sm`）
- `enumr_wi_each_untilW`（`Env.lookup fsb enumrMeth = .sym sm`、暗黙の `sm`）
- `each_with_index_enumr`（`fieldsGet st.heap b = some fs` と `Env.lookup fs enumrMeth = .sym sm`、暗黙の `fs`・`sm`）
- `arr_enum_chunkStopsW`（`EnumrFree ms`）
- `getElem_pickEvery`（`d < k`）

`slice_nextOkNil` は主張を変えず、`chain_nextOkNil` の系にした。
