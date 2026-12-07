import SpinelSem.EwiRevEachLemmas

/-!
# 配列・Range の `each_with_index` の Enumerator の `%each_pack`（例外で抜けてよい形）

docs/decisions/2026-12-08-ewi-map-raise.md。`ewi_pack_stopsE`（`EwiRevEachLemmas.lean`）を、受け手が配列・Range の場合に当てはめる。
`map`・`select`・`reject`・`filter_map` などの `%each_pack` を回すメソッドの一般の仕様（`enumr_map_stopsE`・`enumr_select_stopsE` など）に
そのまま渡せる形で、`xs.each_with_index.map { |x, i| ... }` のブロックが例外で抜けてよい形を言える。

- `arr_ewi_pack_stopsE`: 番地 `b` の配列 `ys` の `each_with_index` を覚えた Enumerator の `%each_pack` は、`i` 番目に新しい組の配列
  `[ys[i], i]`（番地 `lo` 以上）を渡す。ブロックは配列 `b` と Enumerator を書き換えない
- `range_ewi_pack_stopsE`: Range `lo..up` の場合。`i` 番目に組 `[lo + i, i]` を渡す
-/

namespace SpinelSem

/-- **配列の `each_with_index` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `a` の Enumerator が番地 `b` の配列 `ys`
の `each_with_index` を覚えていれば、ヒープの長さが `lo` 以上の状態から呼んだ `%each_pack` は、`i` 番目に新しい組の配列 `[ys[i], i]`
（番地 `lo` 以上）を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。書き換えてよい番地 `W` に `a` と `b` は入らない。 -/
theorem arr_ewi_pack_stopsE {W : Nat → Prop} {ms : Methods} {k a b lo : Nat} {g : Value} {ys : List Value} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a) (hbW : ¬ W b)
    (hO : EnumObj h a (.ref "Array" b) (.sym "each_with_index") g) (hb : arrGet h b = some ys)
    (hfuel : ys.length < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => lo ≤ s.heap.length) h ys.length (ewiR ys lo) :=
  ewi_pack_stopsE (nxt := arrNext b) hms haW hO
    (fun call blk c' s => sendBlock_array call b _ [] blk c' s) (fun _ _ => rfl)
    (fun i s hu => by simp [arrNext, hu.arrGet hbW hb]) hfuel

/-- **Range の `each_with_index` の Enumerator の `%each_pack`（例外で抜けてよい形）**: 番地 `a` の Enumerator が Range `lo..up`
（`x` なら `lo...up`）の `each_with_index` を覚えていれば、ヒープの長さが `p` 以上の状態から呼んだ `%each_pack` は、`i` 番目に
新しい組の配列 `[lo + i, i]`（番地 `p` 以上）を渡す。ブロックは成功して進むか、`break` か例外で抜けてよい。 -/
theorem range_ewi_pack_stopsE {W : Nat → Prop} {ms : Methods} {k a p : Nat} {g : Value} {lo up : Int} {x : Bool} {c : Ctx}
    {h : Heap} (hms : EnumrFree ms) (haW : ¬ W a)
    (hO : EnumObj h a (.range lo up x) (.sym "each_with_index") g) (hfuel : rangeLen lo up x < c.fuel) :
    ChunkStopsE W (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
      { c with blk := some y } s) (fun s => p ≤ s.heap.length) h (rangeVals lo up x).length
      (ewiR (rangeVals lo up x) p) :=
  ewi_pack_stopsE (nxt := rangeNext lo up x) hms haW hO
    (fun call blk c' s => sendBlock_range call lo up x _ [] blk) (fun _ _ => rfl) (fun i s _ => rangeNext_eq lo up x i s)
    (by simpa using hfuel)

end SpinelSem
