import SpinelSem.SpecSupport
import SpinelSem.FromRuby.PriceTable
import SpinelSem.EnumLemmas
import SpinelSem.HashLemmas

/-!
# tests/programs/price_table.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`PriceTable.Code.<メソッド名>`）と、
それが評価器と一致すること（`PriceTable.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/PriceTable.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.PriceTable

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/price_table.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel PriceTable.program =
      { stdout := "[80, 120, 80]\n[120, nil]\n[]\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### `names.map(&table)` の `table` が Hash のとき

`prices` は、受け取った `table` をそのまま `map` に渡す。`table` が Proc か Hash か nil かは、`prices` の文面だけではわからない。
実行時に `table` のクラスを見る読み方（docs/decisions/2026-12-24-block-values.md）が、Hash のときに
`names.map { |x| table[x] }` と同じ配列を返すことを、どんな配列と Hash についても示す。

- `prices_hash`: `prices(names, table)` は、`names` の要素ごとに `table` を引いた値の、新しい配列を返す。ないキーは既定値になる
- `looked_length`: 返る配列の長さは、`names` の長さと同じ
-/

/-- price_table.rb のトップレベルのメソッドの表。 -/
abbrev priceMs : Methods := [PriceTable.«prices»]

/-- `table` を引いた値の並び。 -/
def looked (es : List (Value × Value)) (d : Value) (xs : List Value) : List Value :=
  xs.map (fun x => (hashLookup es x).getD d)

/-- **`prices(names, table)` は、`names` の要素を `table` で引いた値の新しい配列を返す**（`table` が Hash のとき）。
要素は、Hash のキーになる組み込みの値（数・文字列・Symbol など。`hashKeyOk`）。ヒープの末尾に結果の配列を足すほかは、状態を変えない。 -/
theorem prices_hash (n : Nat) (c : Ctx) (st : St) {a h k : Nat} {xs : List Value} {es : List (Value × Value)} {d : Value}
    (ha : arrGet st.heap a = some xs) (hh : hashGet st.heap h = some (es, d, k))
    (hk : ∀ x ∈ xs, hashKeyOk x = true) (hfuel : xs.length < c.fuel) :
    table priceMs (n + 1) "prices" [.ref "Array" a, .ref "Hash" h] c st =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (looked es d xs)] }) := by
  let E : Env := [("%bp1k", .ref "Hash" h), ("%bp1r", .ref "Array" a), ("names", .ref "Array" a), ("table", .ref "Hash" h)]
  have h1 : isAVH st.heap (.ref "Hash" h) "Proc" = false := rfl
  have h2 : isAVH st.heap (.ref "Hash" h) "Hash" = true := rfl
  have h3 : isAVH st.heap (.ref "Array" a) "Array" = true := rfl
  have hb : denote (table priceMs n) PriceTable.«prices».body c { st with env := ["names", "table"].zip [.ref "Array" a, .ref "Hash" h] } =
      (.ok (.ref "Array" st.heap.length), { st with heap := st.heap ++ [.arr (looked es d xs)], env := E }) := by
    rw [PriceTable.Code.«prices_eq»]
    have hloop := blockLoop_arr_pure (st := { st with env := E }) (g := fun x => (hashLookup es x).getD d)
      (blk := fun ws s => (blockM ["%bp1x0"] ["%bp1x0", "__bp_x", "__bp_y"] (do
        dispatch (table priceMs n) (← var "%bp1k") "[]" [← var "%bp1x0"])).run ws c s) ha (by
        intro x hx
        haveI := PlainKeyArg.of_ok (hk x hx) []
        have hget := hash_get (st := { st with env := E.set "%bp1x0" x }) hh (hashKeyIn_of_ok es (hk x hx))
        simp [E, Env.set] at hget
        simp [Block.run, blockM, blockO, rubym, bindParams, E, Env.set, List.lookup, dispatch_hash, hget, restoreVars]) c.fuel 0 (by omega)
    simp only [E, List.drop_zero] at hloop
    simp [PriceTable.Code.«prices», rubym, isAM, andM, orM, notM, h1, h2, h3, List.lookup, Env.lookup, Env.set, sendBlock_array, blockSendO,
      hloop, allocO, catchBrkO_ok, looked, E]
  exact table_call rfl rfl hb

theorem looked_length (es : List (Value × Value)) (d : Value) (xs : List Value) : (looked es d xs).length = xs.length := by
  simp [looked]

end SpinelSem.Specs.PriceTable
