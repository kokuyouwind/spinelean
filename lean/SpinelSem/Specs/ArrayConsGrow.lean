import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ArrayConsGrow
import SpinelSem.ArrConsEnumrLemmas

/-!
# tests/programs/array_cons_grow.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ArrayConsGrow.Code.<メソッド名>`）と、
それが評価器と一致すること（`ArrayConsGrow.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ArrayConsGrow.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ArrayConsGrow

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/array_cons_grow.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ArrayConsGrow.program =
      { stdout := "[1, 2, 3, 1, 2, 3, 1]\n[1, 2, 3, 1, 2, 3, 1, 2]\n[5, 5, 5, 5]\n[1, 2]\n[1, 2, 3, 4]\n[]\n[:a, :b, :a, :b, :a]\n[[1, 2], [2, 3], [3, 5], [5, 8]]\n[1, 2, 3, 5, 8]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- array_cons_grow.rb のメソッド表。 -/
def rcMs : Methods := [ArrayConsGrow.«repeat_cons»]

theorem rcMs_nodef : NoDef rcMs "Array#each_cons&" := by
  refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### はじめの要素を繰り返して伸ばす

`repeat_cons(xs, k, m)` は `xs.each_cons(k) { |w| xs << w[0] if xs.size < m }; xs`。配列の `each_cons` の `each` は毎回いまの
長さを読み直すので、ブロックが足した要素も窓に入る（`arr_each_cons_grow`）。`j` 番目の窓が足すのは `j` 番目の要素で、足す位置は
`L + j`（`L` は呼んだ時点の長さ）なので、配列は `j` 番目が `xs[j % L]` の配列（`cycleTo xs m`）になる。
-/

/-- `xs` を繰り返して長さ `m` にした列（`j` 番目は `xs[j % xs.length]`）。 -/
def cycleTo (xs : List Value) (m : Nat) : List Value := (List.range m).map (fun j => xs.getD (j % xs.length) .nil)

theorem cycleTo_length (xs : List Value) (m : Nat) : (cycleTo xs m).length = m := by simp [cycleTo]

theorem cycleTo_take {xs : List Value} {m : Nat} (hL : xs.length ≤ m) : (cycleTo xs m).take xs.length = xs := by
  apply List.ext_getElem
  · simp [cycleTo]; omega
  · intro j h1 h2
    simp only [cycleTo, List.getElem_take, List.getElem_map, List.getElem_range]
    rw [Nat.mod_eq_of_lt h2]; simp [List.getD, List.getElem?_eq_getElem h2]

/-- 足す位置 `L + i` の要素は、`i` 番目の要素と同じ。 -/
theorem cycleTo_shift {xs : List Value} {m i : Nat} (h1 : xs.length + i < m) :
    (cycleTo xs m)[xs.length + i]'(by rw [cycleTo_length]; omega) = (cycleTo xs m)[i]'(by rw [cycleTo_length]; omega) := by
  simp only [cycleTo, List.getElem_map, List.getElem_range, Nat.add_mod_left]

/-- **`repeat_cons` の仕様**: 番地 `aa` の配列 `xs`（長さ `L`）について、`repeat_cons(xs, k, m)`（`0 < k ≤ L ≤ m`）は配列を
`xs` を繰り返して長さ `m` にしたもの（`cycleTo xs m`）に伸ばして返す。出力は変えない。前提は、`k < 2^62` と、`m` が繰り返しの
上限より小さいこと。 -/
theorem repeat_cons_call (kk aa : Nat) (xs : List Value) (K m : Nat) (c : Ctx) (st : St)
    (ha : arrGet st.heap aa = some xs) (hK : 0 < K) (hKL : K ≤ xs.length) (hLm : xs.length ≤ m) (hK' : K < 2 ^ 62)
    (hfuel : m < c.fuel) :
    ∃ st', table rcMs (kk + 4) "repeat_cons" [.ref "Array" aa, .int K, .int m] c st = (.ok (.ref "Array" aa), st') ∧
      st'.out = st.out ∧ arrGet st'.heap aa = some (cycleTo xs m) := by
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hKL hLm
  obtain ⟨F, hFd⟩ : ∃ F, cycleTo xs m = F := ⟨_, rfl⟩
  have hFl : F.length = m := by rw [← hFd, cycleTo_length]
  have hFx : F.take L = xs := by rw [← hFd, ← hL, cycleTo_take (by omega)]
  have hFs : ∀ i (h1 : L + i < m), F[L + i]'(by omega) = F[i]'(by omega) := by
    intro i h1; subst hFd; subst hL; exact cycleTo_shift h1
  rw [hFd]
  have hal : aa < st.heap.length := arrGet_lt ha
  let E0 : Env := [("xs", Value.ref "Array" aa), ("k", Value.int K), ("m", Value.int m)]
  have hb : ∃ S2, denote (table rcMs (kk + 3)) ArrayConsGrow.«repeat_cons».body c
        { st with env := ["xs", "k", "m"].zip [Value.ref "Array" aa, .int K, .int m] } =
        (.ok (.ref "Array" aa), S2) ∧ S2.out = st.out ∧ arrGet S2.heap aa = some F := by
    rw [ArrayConsGrow.Code.«repeat_cons_eq»]
    simp only [ArrayConsGrow.Code.«repeat_cons», RubyM.bind_run, var_run, List.zip, List.zipWith]
    have hlx : E0.lookup "xs" = .ref "Array" aa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [show [("xs", Value.ref "Array" aa), ("k", Value.int K), ("m", Value.int m)] = E0 from rfl, hlx, hlk, bindO_ok]
    rw [sendBlock_array_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Array" ++ "#" ++ "each_cons") = "Array#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ arrGet s.heap aa = some (F.take (min m (L + i)))
    obtain ⟨r, s', hrun, hcase⟩ := arr_each_cons_grow (W := (· = aa)) (k := kk) (p := aa) (h := st.heap) (F := F)
      rcMs_nodef hK hK' (by rw [hFl]; exact hfuel) (fun j hj hja => by omega)
      Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J (fun _ _ => False)
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => ⟨h.1, h.2.1, arrGet_append_list h.2.2 t⟩)
      ⟨rfl, rfl, by rw [Nat.add_zero, Nat.min_eq_right (by omega), hFx]; exact ha⟩
      (by
        intro i hi s ⟨_, _, hg⟩
        refine ⟨_, hg, ?_⟩
        rw [List.getElem?_take]
        simp only [show i < min m (L + (i + 1 - K)) by omega, ↓reduceIte]
        exact List.getElem?_eq_getElem hi)
      (by
        intro s ⟨_, _, hg⟩
        exact ⟨_, hg, by simp; omega⟩)
      (by
        intro i hil s v ⟨ho, hfr, hrs⟩ _ hR
        rw [hFl] at hil
        obtain ⟨⟨q, rfl, hqg⟩, q', hq', hqle⟩ := hR
        cases hq'
        have hqa : q ≠ aa := by omega
        have him : i < m := by omega
        have hw0 : arrIndex ((F.drop i).take K) 0 = F[i]'(by omega) := by
          have h0 : 0 < min K (F.length - i) := by rw [hFl]; omega
          have hiF : i < F.length := by omega
          simp [arrIndex, normIndex, h0]
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        have hlx' : (E0.set "w" (.ref "Array" q)).lookup "xs" = .ref "Array" aa := by
          simp [E0, Env.set, Env.lookup, List.lookup]
        have hlm : (E0.set "w" (.ref "Array" q)).lookup "m" = .int m := by
          simp [E0, Env.set, Env.lookup, List.lookup]
        have hlw : (E0.set "w" (.ref "Array" q)).lookup "w" = .ref "Array" q := by
          simp [E0, Env.set, Env.lookup]
        have hres : restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) = E0 := by
          simp [restoreVars, E0, Env.set, List.filter, List.lookup]
        simp -implicitDefEqProofs only [hbind, RubyM.bind_run, var_run, hlx', bindO_ok, dispatch_array]
        rw [arr_size_run (st := { env := E0.set "w" (.ref "Array" q), out := s.out, heap := s.heap, frames := st.frames }) rfl hrs]
        simp only [bindO_ok, List.length_take, hFl]
        rw [binop_run _ _ _ (by intro _ _ h; cases h)]
        simp only [hlm]
        rw [evalBinOp_lt, show min (min m (L + i)) m = min m (L + i) by omega]
        simp only [liftE, bindO_ok]
        by_cases hlt : L + i < m
        · have hmin : min m (L + i) = L + i := by omega
          simp only [hmin, show ((L + i : Nat) : Int) < (m : Int) by omega, decide_true, Value.truthy, ↓reduceIte,
            RubyM.bind_run, var_run, hlx', hlw, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
          rw [arr_index_run (st := { env := E0.set "w" (.ref "Array" q), out := s.out, heap := s.heap, frames := st.frames }) rfl hqg]
          simp only [bindO_ok, hw0]
          rw [arr_shovel_run (st := { env := E0.set "w" (.ref "Array" q), out := s.out, heap := s.heap, frames := st.frames }) rfl hrs]
          simp only [retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = aa)) rfl _, ho, ?_, ?_⟩
          · show restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) :: st.frames = E0 :: st.frames
            rw [hres]
          · show arrGet (s.heap.set aa (.arr (F.take (min m (L + i)) ++ [F[i]]))) aa = _
            rw [arrGet_set_self (arrGet_lt hrs), show min m (L + (i + 1)) = L + i + 1 by omega,
              show min m (L + i) = L + i by omega, List.take_add_one, List.getElem?_eq_getElem (by omega), ← hFs i hlt]
            rfl
        · simp only [show ¬ (((min m (L + i) : Nat) : Int) < (m : Int)) by omega, decide_false, Value.truthy,
            Bool.false_eq_true, ↓reduceIte, RubyM.pure_run]
          simp only [retToO, handleO, excO]
          left
          refine ⟨_, _, rfl, rfl, HeapUpd.refl _ _, ho, ?_, ?_⟩
          · show restoreVars E0 ["w"] (E0.set "w" (.ref "Array" q)) :: st.frames = E0 :: st.frames
            rw [hres]
          · rw [show min m (L + (i + 1)) = min m (L + i) by omega]
            exact hrs)
    rw [hFl] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hrs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, st.heap, st.frames⟩) hrun hfr
      erw [hcb]
      rw [show min m (L + (m + 1 - K)) = m by omega, ← hFl, List.take_length] at hrs
      refine ⟨{ s' with env := E0, frames := st.frames }, ?_, ho, hrs⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨S2, hb, ho, hag⟩ := hb
  exact ⟨_, table_call (m := ArrayConsGrow.«repeat_cons») rfl rfl hb, ho, hag⟩

end SpinelSem.Specs.ArrayConsGrow
