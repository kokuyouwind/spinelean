import SpinelSem.EnumBlockValLemmas
import SpinelSem.FromRuby.UntilAnswered
import SpinelSem.SpecSupport

/-!
# tests/programs/until_answered.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
決めた fuel の意味論の評価器をカーネルに計算させて証明する（`run_output`）。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`UntilAnswered.Code.<メソッド名>`）と、
それが評価器と一致すること（`UntilAnswered.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/UntilAnswered.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.UntilAnswered

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/until_answered.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel UntilAnswered.program =
      { stdout := "[1, 2, 3]\n4\n4\n", error := none } := by
  exact program_output_of_run (F := 100) (by run_output) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### ブロックが真を返すまで回す each

docs/decisions/2026-12-24-enumerable-block-value.md。`Asker#each` は、ブロックの値が真なら途中で抜ける。CRuby の `count` が `each` に渡す
ブロックの値は nil なので、最後まで回る。ブロックの値が途中の個数だと、1つ目で抜けて 1 になってしまう。

- `each_yields_nil`: 値が nil のブロックには、`1, 2, …, n` をすべて順に渡す
- `count_call`: `Asker.new(n).count` は `n`
-/

/-- `Asker` を定義した後のメソッド表。 -/
abbrev methods : Methods := UntilAnswered.«Asker».methodsIn []

/-- `Asker.new(n)` の値。 -/
abbrev asker (n : Nat) : Value := .obj "Asker" [("@n", .int n)]

/-- `each` が渡す値 `1, 2, …, n`。 -/
abbrev asks (n : Nat) : List Value := (List.range n).map fun (i : Nat) => .int ((i : Int) + 1)

/-- **`each` の仕様**（高階）: ブロックの値がいつも nil なら、`1, 2, …, n` を順に1回ずつ渡す。 -/
theorem each_yields_nil (n k : Nat) (c : Ctx) (hfuel : n < c.fuel) (hfit : ∀ i, i ≤ n → Fits c.mode (i : Int)) :
    EachYieldsNil methods k "Asker" (asker n) (asks n) c := by
  intro y st J hJ h0 hy
  have hlen : (asks n).length = n := by simp [asks]
  rw [hlen]
  let E : Nat → Env := fun i => [("i", .int i), (blockMarker, .bool true), (selfKey, asker n)]
  obtain ⟨c', hc'⟩ : ∃ c' : Ctx, c' = { c with blk := some y } := ⟨_, rfl⟩
  rw [← hc']
  have hcb : c'.blk = some y := by rw [hc']
  replace hfuel : n < c'.fuel := by rw [hc']; exact hfuel
  replace hfit : ∀ i, i ≤ n → Fits c'.mode (i : Int) := by rw [hc']; exact hfit
  clear hc'
  have hc0 : Fits c'.mode 0 := fits_of_le (by decide) (by decide)
  have hc1 : Fits c'.mode 1 := fits_of_le (by decide) (by decide)
  have hcur : ∀ i, curFields (E i) = some [("@n", .int n)] := fun i => by
    simp [E, curFields, List.lookup, ctorKey, blockMarker, selfKey]
  have hbody : ∃ s2, denote (table methods k) UntilAnswered.Asker.«each».body c'
      { st with env := (blockMarker, .bool true) :: [selfKey].zip [asker n] } = (.ok .nil, s2) ∧
      s2.heap = st.heap ∧ J n s2 := by
    rw [UntilAnswered.Code.Asker.«each_eq»]
    simp only [UntilAnswered.Code.Asker.«each», RubyM.bind_run, bindO_ok, lit_run hc0, assign_run]
    generalize hW : whileM _ _ _ _ = W
    let P : St → Prop := fun s => ∃ i, i ≤ n ∧ s.env = E i ∧ s.heap = st.heap ∧ J i s
    let Q : St → Prop := fun s => s.heap = st.heap ∧ J n s
    let μ : St → Nat := fun s => match s.env.lookup "i" with
      | .int m => (n - m).toNat
      | _ => 0
    have he0 : Env.set ((blockMarker, Value.bool true) :: [selfKey].zip [asker n]) "i" (.int 0) = E 0 := by
      simp [E, Env.set, blockMarker, selfKey]
    have hres := whileM_inv_eq hW P Q μ ?step ?p0 ?μ0
    case p0 => exact ⟨0, by omega, he0, rfl, hJ 0 st _ h0⟩
    case μ0 => simp [μ, Env.set, Env.lookup_cons, blockMarker, selfKey]; omega
    case step =>
      clear hW
      rintro s ⟨i, hi, hse, hsh, hJi⟩
      have hcs : curFields s.env = some [("@n", .int n)] := by rw [hse]; exact hcur i
      have hl : s.env.lookup "i" = .int i := by simp [hse, E, Env.lookup_cons]
      refine ⟨.bool (decide ((i : Int) < n)), s, ?_, ?_, ?_⟩
      · simp [rubym, hl, ivar_run_of (st := s) "@n" hcs, Env.lookup_cons, evalBinOp_lt]
      · intro hc
        simp only [truthy_bool, decide_eq_true_eq] at hc
        have hlt : i < n := by exact_mod_cast hc
        have hset : s.env.set "i" (.int ((i : Int) + 1)) = E (i + 1) := by
          simp [hse, E, Env.set, blockMarker, selfKey]
        obtain ⟨s', hys, hse', hsh', hJ'⟩ := hy i (by rw [hlen]; exact hlt) { s with env := E (i + 1) } (hJ _ _ _ hJi) hsh
        have hys' : y [.int ((i : Int) + 1)] { s with env := E (i + 1) } = (.ok .nil, s') := by simpa [asks] using hys
        have hf1 : Fits c'.mode ((i : Int) + 1) := by exact_mod_cast hfit (i + 1) (by omega)
        have hm' : List.lookup blockMarker (E (i + 1)) = some (.bool true) := by simp [E, List.lookup, blockMarker]
        have hl1 : (E (i + 1)).lookup "i" = .int ((i : Int) + 1) := by simp [E, Env.lookup_cons]
        refine ⟨.nil, s', ?_, ⟨i + 1, hlt, hse', by rw [hsh']; exact hsh, hJ'⟩, ?_⟩
        · simp only [RubyM.bind_run, var_run, hl, bindO_ok, lit_run hc1, binop_r_int, strDeref_int, evalBinOp_add hf1, liftE_ok,
            assign_run, hset, hl1]
          rw [yieldM_run (st := { s with env := E (i + 1) }) hcb hm', hys']
          simp [rubym]
        · simp [μ, hse', hse, E, Env.lookup_cons]; omega
      · intro hc
        simp only [truthy_bool, decide_eq_false_iff_not] at hc
        have hi' : i = n := by omega
        exact ⟨hsh, hi' ▸ hJi⟩
    obtain ⟨s', rfl, hsh, hJs⟩ := hres
    exact ⟨s', by simp [bindO_ok, rubym], hsh, hJs⟩
  obtain ⟨s2, hb, hh, hJ2⟩ := hbody
  exact ⟨.nil, { s2 with env := st.env },
    table_block_call (m := { name := methodKey "Asker" "each", params := [selfKey], body := UntilAnswered.Asker.«each».body })
      rfl rfl (by with_unfolding_all rfl) rfl hb, rfl, hh, hJ _ _ _ hJ2⟩

/-- **`Asker.new(n).count` の仕様**: どんな自然数 `n` でも、整数のモードに収まり、繰り返しの上限より小さければ `n`（状態は変えない）。 -/
theorem count_call (n k : Nat) (c : Ctx) (st : St) (hfuel : n < c.fuel) (hfit : ∀ i, i ≤ n → Fits c.mode (i : Int)) :
    table methods (k + 2) (methodKey "Asker" "count") [asker n] c st = (.ok (.int n), st) := by
  have h := enum_count_nil_call (st := st) (by with_unfolding_all rfl) (each_yields_nil n k c hfuel hfit)
    (by simpa [asks] using hfit)
  simpa [asks] using h

end SpinelSem.Specs.UntilAnswered
