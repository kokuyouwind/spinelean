import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashWiRev
import SpinelSem.HashEnumRevLemmas

/-!
# tests/programs/hash_wi_rev.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashWiRev.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashWiRev.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashWiRev.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashWiRev

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_wi_rev.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashWiRev.program =
      { stdout := "5\n5\n0\n0\n1\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_wi_rev.rb のメソッド表。 -/
def hwrMs : Methods := [HashWiRev.«hash_wi_last_over»]

theorem hwrMs_free : EnumrFree hwrMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem hwrMs_nodef (f : String)
    (hf : f ∈ ["Hash#each", "Enumerator#with_index", "Enumerator#with_index&", "Enumerator#reverse_each&"]) :
    NoDef hwrMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の `each` の `with_index(1)` を `reverse_each` で後ろから回し、見つけたら `break` で抜ける

`hash_wi_last_over(h, m)` は `h.each.with_index(1).reverse_each { |kv, i| if kv[1] > m; r = i; break; end }` で、値が `m` を超える
最後の組の位置（1 から数える）を探す。組の数を `L` とすると、`i` 回目（0 から）のブロックは、組の配列 `[k, v]`（`L - 1 - i` 番目の組）と
位置 `L - i` を受ける（`hash_wi_reverse_each_stopsE`）。不変条件は「`r` は 0 のままで、答えは位置 `L - i` より前の組だけを見た答えに
等しい」。
-/

/-- 位置 `n` より前の組で、値が `m` を超える最後の組の位置（1 から数える）。なければ 0。 -/
def lastOverPosBelow (kvs : List (Int × Int)) (m : Int) : Nat → Int
  | 0 => 0
  | j + 1 => if (kvs.getD j (0, 0)).2 > m then ((j + 1 : Nat) : Int) else lastOverPosBelow kvs m j

/-- 値が `m` を超える最後の組の位置（1 から数える）。なければ 0。 -/
def lastOverPos (kvs : List (Int × Int)) (m : Int) : Int := lastOverPosBelow kvs m kvs.length

/-- **`hash_wi_last_over` の仕様**: 番地 `pa` の Hash（組の列 `kvs`、キーも値も Integer）について、`hash_wi_last_over(h, m)` は値が
`m` を超える最後の組の位置（1 から数える）を返す（なければ 0）。出力は変えない。前提は、組の数が繰り返しの上限より小さいことと、
位置が整数のモードに収まること。 -/
theorem hash_wi_last_over_call (k pa : Nat) (kvs : List (Int × Int)) (d : Value) (n : Nat) (m : Int) (c : Ctx) (st : St)
    (ha : hashGet st.heap pa = some (kvs.map (fun p => (.int p.1, .int p.2)), d, n)) (hfuel : kvs.length < c.fuel)
    (hmode : c.mode = .cruby ∨ kvs.length < 9223372036854775807)
    (hfit : ∀ j : Nat, j ≤ kvs.length → Fits c.mode (1 + j)) :
    ∃ st', table hwrMs (k + 7) "hash_wi_last_over" [.ref "Hash" pa, .int m] c st =
      (.ok (.int (lastOverPos kvs m)), st') ∧ st'.out = st.out := by
  let L := kvs.length
  let es : List (Value × Value) := kvs.map (fun p => (.int p.1, .int p.2))
  have hel : es.length = L := by simp [es, L]
  let T := table hwrMs (k + 6)
  have hb : ∃ S2, denote T HashWiRev.«hash_wi_last_over».body c
        { st with env := ["h", "m"].zip [Value.ref "Hash" pa, .int m] } =
        (.ok (.int (lastOverPos kvs m)), S2) ∧ S2.out = st.out := by
    rw [HashWiRev.Code.«hash_wi_last_over_eq»]
    let E0 : Env := [("h", Value.ref "Hash" pa), ("m", Value.int m)]
    let Er : Int → Env := fun r => [("r", .int r), ("h", Value.ref "Hash" pa), ("m", Value.int m)]
    simp only [HashWiRev.Code.«hash_wi_last_over», RubyM.bind_run]
    simp only [lit_run (fits_zero' c.mode), bindO_ok, assign_run]
    have hEr0 : E0.set "r" (Value.int 0) = Er 0 := by simp [Er, E0, Env.set]
    simp only [List.zip, List.zipWith]
    simp only [show ([("h", Value.ref "Hash" pa), ("m", Value.int m)] : Env) = E0 from rfl, hEr0]
    have hxs : (Er 0).lookup "h" = .ref "Hash" pa := by simp [Er, Env.lookup, List.lookup]
    simp only [var_run, hxs, bindO_ok]
    obtain ⟨fs1, heach, hf1, hrecv, hmeth⟩ := hash_each_enumr (ms := hwrMs) (k := k + 4) (a := pa) (c := c)
      (st := { st with env := Er 0 }) hwrMs_free (hwrMs_nodef _ (by simp))
    let n0 := st.heap.length
    let H1 : Heap := st.heap ++ [.fields fs1]
    erw [heach]
    simp only [bindO_ok]
    have h1 : Fits c.mode 1 := fits_of_or (.inr ⟨by decide, by decide⟩)
    simp only [lit_run h1, bindO_ok]
    obtain ⟨fs2, hwi, hW0⟩ := with_index_enumr (ms := hwrMs) (k := k + 4) (b := n0) (off := 1) (c := c)
      (st := { st with env := Er 0, heap := H1 }) hwrMs_free (hwrMs_nodef _ (by simp))
    erw [hwi]
    simp only [bindO_ok]
    let w := H1.length
    let H2 : Heap := H1 ++ [.fields fs2]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey, show ("Enumerator" ++ "#" ++ "reverse_each") = "Enumerator#reverse_each" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s => i ≤ L ∧ lastOverPos kvs m = lastOverPosBelow kvs m (L - i) ∧
      s.out = st.out ∧ s.frames = Er 0 :: st.frames
    let Q : Error → St → Prop := fun e s => e = .brkOut st.frames.length .nil ∧
      s.out = st.out ∧ s.frames = Er (lastOverPos kvs m) :: st.frames
    have hH2a : hashGet H2 pa = some (es, d, n) := hashGet_append_left (hashGet_append_left ha)
    obtain ⟨r, s', hrun, hcase⟩ := hash_wi_reverse_each_stopsE (W := fun _ => False) (k := k + 1) (a := w) (b := n0)
      (ha := pa) (L := H2.length) (o := 1) (h := H2) hwrMs_free (hwrMs_nodef _ (by simp)) (hwrMs_nodef _ (by simp))
      (fun _ h => h.elim) (Nat.le_refl _) (hW0.wiRecv) (fieldsGet_append_list hf1 _) hrecv hmeth hH2a
      (by rw [hel]; exact hfuel) (by rw [hel]; exact hmode) (fun j hj => hfit j (by rw [hel] at hj; exact hj))
      Y { env := Er 0, out := st.out, heap := H2, frames := Er 0 :: st.frames } J Q rfl (HeapUpd.refl _ _)
      (fun i s e h => h) (fun i s t h => h) ⟨Nat.zero_le _, by simp [lastOverPos, L], rfl, rfl⟩
      (by
        intro i hil s v ⟨hiL, hlast, ho, hfr⟩ _ hR
        obtain ⟨hi, q, x, rfl, -, hqg, p, kv, hkv, rfl, -, hpg⟩ := hR
        rw [hel] at hil hi hkv hqg
        have hj : L - 1 - i < kvs.length := by simp only [L] at hil ⊢; omega
        rw [List.getElem?_map, List.getElem?_eq_getElem hj] at hkv
        simp only [Option.map_some, Option.some.injEq] at hkv
        subst hkv
        have hgd : kvs.getD (L - 1 - i) (0, 0) = kvs[L - 1 - i] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
        have hix : (1 : Int) + ((L - 1 - i : Nat) : Int) = ((L - i : Nat) : Int) := by omega
        simp only [hix] at hqg
        let Ex : Env := ((Er 0).set "kv" (.ref "Array" p)).set "i" (.int ((L - i : Nat) : Int))
        have hbind : bindParams (Er 0) ["kv", "i"] (yieldArgs ["kv", "i"] [Value.ref "Array" q] s.heap) = Ex := by
          simp [yieldArgs, hqg, bindParams, Ex]
        have hlk : Ex.lookup "kv" = .ref "Array" p := by simp [Ex, Er, Env.set, Env.lookup, List.lookup]
        have hli : Ex.lookup "i" = .int ((L - i : Nat) : Int) := by simp [Ex, Er, Env.set, Env.lookup]
        have hlm : Ex.lookup "m" = .int m := by simp [Ex, Er, Env.set, Env.lookup, List.lookup]
        have hidx : arraySendO c.mode p "[]" [.int 1] { s with env := Ex, frames := st.frames } =
            (.ok (.int kvs[L - 1 - i].2), { s with env := Ex, frames := st.frames }) := by
          rw [arr_index_run (st := { s with env := Ex, frames := st.frames }) rfl hpg]; rfl
        have hLi : L - i = (L - 1 - i) + 1 := by omega
        subst hY
        rw [yieldBlkO_cons hfr]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, bindO_ok, hlk, lit_run h1, dispatch_array, hidx, hlm]
        rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_gt]
        simp only [liftE, bindO_ok]
        by_cases hgt : kvs[L - 1 - i].2 > m
        · -- 値が m を超える組を見つけた: r に位置を入れて break で抜ける
          have hans : lastOverPos kvs m = ((L - i : Nat) : Int) := by
            rw [hlast, hLi]; simp only [lastOverPosBelow, hgd, hgt, ↓reduceIte]
          right; left
          simp only [decide_eq_true hgt, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hli, bindO_ok,
            assign_run, breakM_run, retToO_brk, handleO_brk]
          refine ⟨_, _, _, rfl, by simp, fun _ => ⟨rfl, ho, ?_⟩⟩
          show restoreVars (Er 0) ["kv", "i"] (Ex.set "r" _) :: st.frames = Er (lastOverPos kvs m) :: st.frames
          rw [hans]
          simp [restoreVars, Ex, Er, Env.set, List.filter, List.lookup]
        · left
          have hans : lastOverPos kvs m = lastOverPosBelow kvs m (L - (i + 1)) := by
            rw [hlast, hLi, show L - (i + 1) = L - 1 - i by omega]; simp only [lastOverPosBelow, hgd, hgt, ↓reduceIte]
          simp only [decide_eq_false hgt, Value.truthy, Bool.false_eq_true, ite_false, RubyM.pure_run,
            retToO, handleO, excO]
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, by omega, hans, ho, ?_⟩
          show restoreVars (Er 0) ["kv", "i"] Ex :: st.frames = Er 0 :: st.frames
          simp [restoreVars, Ex, Er, Env.set, List.filter, List.lookup])
    rw [hel] at hcase
    rcases hcase with ⟨v', rfl, -, -, hLL, hlast, ho, hfr⟩ | ⟨e, rfl, rfl, ho, hfr⟩
    · -- 回し切った: r は 0 のまま
      have hcb := callBlockO_ok (st := ⟨Er 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Er 0, frames := st.frames }, ?_, ho⟩
      have : lastOverPos kvs m = 0 := by rw [hlast, Nat.sub_self]; rfl
      simp [bindO, Er, Env.lookup, List.lookup, this]
    · -- break で抜けた: r は答え
      have hcb := callBlockO_brkOut (st := ⟨Er 0, st.out, H2, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨{ s' with env := Er (lastOverPos kvs m), frames := st.frames }, ?_, ho⟩
      simp [bindO, Er, Env.lookup, List.lookup]
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call (m := HashWiRev.«hash_wi_last_over») rfl rfl hb, ho⟩

end SpinelSem.Specs.HashWiRev
