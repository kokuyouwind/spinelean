import SpinelSem.SpecSupport
import SpinelSem.FromRuby.ConsBreakPush
import SpinelSem.ElemsEachPushLemmas
import SpinelSem.ArrConsEnumrLemmas
import SpinelSem.RangeSliceConsEnumrLemmas
import SpinelSem.ExcLemmas

/-!
# tests/programs/cons_break_push.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`ConsBreakPush.Code.<メソッド名>`）と、
それが評価器と一致すること（`ConsBreakPush.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/ConsBreakPush.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.ConsBreakPush

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/cons_break_push.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel ConsBreakPush.program =
      { stdout := "[1, 2, -6, 2, -6, -6, 4, 5, -12, 5, -12]\n[]\n[]\n[-2, 10, 20, 20, -60, -60]\n[-6, -4, -2, 0, 1, 2, 1, 2, 3]\n[1, 2, 2, 3, 3, 4]\n[]\n[]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- cons_break_push.rb のメソッド表。 -/
def cbMs : Methods := [ConsBreakPush.«arr_cons_break_push», ConsBreakPush.«range_cons_break_push»]

theorem cbMs_nodef (f : String) (hf : f ∈ ["Array#each_cons&", "Range#each_cons&"]) : NoDef cbMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### 窓ごとに、負の要素の手前までの要素と、その負の要素の2倍を積む

どちらのメソッドも、窓 `w` を `w.each { |y| break y * 2 if y < 0; r << y }` で回し、`break` した値（整数）なら `r` に積む。
窓の中は `win_push`（内は `elems_each_push_untilN`）。外は、配列の `each_cons` なら `arr_each_cons_stopsGEF`、
Range の `each_cons` なら `range_each_cons_stopsGEF` で、ブロックが書き換えてよい番地は `r` の配列だけ。
-/

/-- **`a` 番目から `len` 個のうち、積む要素の数**: 前から 0 以上で続く要素の数。 -/
def leadNonneg (g : Nat → Int) (a len : Nat) : Nat :=
  leadCount (fun x => decide (0 ≤ g x)) a len

/-- **`a` 番目から `len` 個の窓で積むもの**: 前から 0 以上で続く要素と、その次の要素（あれば負）の2倍。 -/
def winPush (g : Nat → Int) (a len : Nat) : List Value :=
  pushL (fun x => .int (g x)) a (leadNonneg g a len) ++
    if leadNonneg g a len < len then [.int (g (a + leadNonneg g a len) * 2)] else []

/-- **`S` 個の窓（`j` 番目の窓は `j` 番目から `K` 個）で積むものを、前の窓から順につないだもの**。 -/
def consPush (g : Nat → Int) (K S : Nat) : List Value := ((List.range S).map fun j => winPush g j K).flatten

theorem consPush_succ (g : Nat → Int) (K S : Nat) : consPush g K (S + 1) = consPush g K S ++ winPush g S K := by
  simp [consPush, List.range_succ]

theorem restore_wx_set {E : Env} (hw : List.lookup "w" E = none) (hx : List.lookup "x" E = none) (a b : Value) :
    restoreVars E ["w", "x"] ((E.set "w" a).set "x" b) = E := by
  have hw' := List.lookup_eq_none_iff.1 hw
  have hx' := List.lookup_eq_none_iff.1 hx
  simp only [restoreVars, hw, hx, Env.set, List.filter_cons, List.filter_filter]
  simp
  intro a' b' hab
  have h1 := hw' _ hab
  have h2 := hx' _ hab
  simp at h1 h2
  exact ⟨fun h => h2 h.symm, fun h => h1 h.symm, fun h => h2 h.symm, fun h => h1 h.symm⟩

/-- **外のブロックの1回分**: 外の環境 `E0`（`r` が番地 `ra` の配列を指し、`w`・`x`・`y` を持たない）に窓の配列（番地 `q`、
`t` 番目は整数 `g (a + t)`）を `w` として束ねてブロックの本体を走らせると、`r` の配列の後ろに `winPush g a ps.length` を積む。
環境は `w`・`x` を戻せば `E0` に戻り、出力と frames は変えない。前提は、負の要素の2倍が整数のモードに収まること。 -/
theorem win_push {call : Callee} {c : Ctx} {E0 : Env} {F : List Env} {out : List String} {H : Heap} {ra q : Nat}
    {rs ps : List Value} {g : Nat → Int} {a : Nat}
    (hq : arrGet H q = some ps) (hps : ∀ t (ht : t < ps.length), ps[t] = .int (g (a + t)))
    (hra : arrGet H ra = some rs) (hqr : q ≠ ra) (hr : E0.lookup "r" = .ref "Array" ra)
    (hw : List.lookup "w" E0 = none) (hx : List.lookup "x" E0 = none) (hy : ∀ x ∈ E0, x.1 ≠ "y")
    (hfit2 : ∀ t, t < ps.length → Fits c.mode (g (a + t) * 2)) (hfuel : ps.length < c.fuel) :
    ∃ v Ef, (do
      let _ ← assign "x" (← sendBlock call (← var "w") "each" [] (blockM ["y"] ["y"] (do
        let _ ← if (← binop .lt (← var "y") (← lit 0)).truthy then (do
            breakM (← binop .mul (← var "y") (← lit 2))
          ) else (do
            pure .nil
          )
        dispatch call (← var "r") "<<" [← var "y"]
      )))
      if (← isAM "Integer" (← var "x")).truthy then
        dispatch call (← var "r") "<<" [← var "x"]
      else
        pure .nil : RubyM Value) c { env := E0.set "w" (.ref "Array" q), out := out, heap := H, frames := F } =
      (.ok v, { env := Ef, out := out, heap := H.set ra (.arr (rs ++ winPush g a ps.length)), frames := F }) ∧
      restoreVars E0 ["w", "x"] Ef = E0 := by
  obtain ⟨Ex, hEx⟩ : ∃ Ex, E0.set "w" (.ref "Array" q) = Ex := ⟨_, rfl⟩
  rw [hEx]
  have hlw : Ex.lookup "w" = .ref "Array" q := by rw [← hEx]; exact Env.lookup_set_self _ _ _
  have hlr : Ex.lookup "r" = .ref "Array" ra := by rw [← hEx, Env.lookup_set_of_ne _ _ (by decide)]; exact hr
  have hEy : ∀ x ∈ Ex, x.1 ≠ "y" := by
    intro z hz
    rw [← hEx] at hz
    simp only [Env.set, List.mem_cons, List.mem_filter] at hz
    rcases hz with rfl | ⟨hz, -⟩
    · simp
    · exact hy z hz
  have hral : ra < H.length := arrGet_lt hra
  simp only [RubyM.bind_run, var_run, hlw, bindO_ok]
  let g' : Nat → Value := fun x => .int (g x)
  let u0 := leadNonneg g a ps.length
  obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (0 ≤ g x)) a ps.length
  have hu0 : u0 ≤ ps.length := leadCount_le _ _ _
  let cbN : RubyM Value := do
    if (← binop .lt (← var "y") (← lit 0)).truthy then breakM (← binop .mul (← var "y") (← lit 2)) else pure .nil
  have heval : ∀ t (ht : t < ps.length),
      cbN c (pushStN "y" Ex H ra rs g' a t ps[t] out F) =
      if g (a + t) < 0 then (.error (.brk (.int (g (a + t) * 2))), pushStN "y" Ex H ra rs g' a t ps[t] out F)
      else (.ok .nil, pushStN "y" Ex H ra rs g' a t ps[t] out F) := by
    intro t ht
    rw [hps t ht]
    simp only [cbN, pushStN, RubyM.bind_run, var_run, Env.lookup_set_self, bindO_ok, lit_run (fits_zero' c.mode)]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
    simp only [liftE, bindO_ok]
    by_cases hg : g (a + t) < 0
    · have h2 := hfit2 t ht
      simp only [hg, decide_true, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, Env.lookup_set_self, bindO_ok,
        lit_run (fits_of_or (.inr ⟨by decide, by decide⟩) : Fits c.mode 2)]
      rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_mul h2]
      simp [liftE, breakM_run]
    · simp [hg, Value.truthy]
  obtain ⟨vin, hin, hvA, hvK⟩ := elems_each_push_untilN (y := "y") (by decide) (call := call) (c := c) (H := H)
    (out := out) (frames := F) (E := Ex) (rs := rs) (g := g') (a := a) (u0 := u0) (cb := cbN) (ge := var "y")
    (w := .int (g (a + u0) * 2)) hq hra hqr hu0
    (fun t ht hlt => ⟨.nil, by
      rw [heval t ht]
      have := hlead t hlt
      simp only [decide_eq_true_eq] at this
      simp [show ¬ g (a + t) < 0 by omega]⟩)
    (fun h => by
      rw [heval _ h]
      have := hnext h
      simp only [decide_eq_false_iff_not, Int.not_le] at this
      simp [u0, leadNonneg, this])
    (fun t ht _ => by simp [pushStN, var_run, Env.lookup_set_self, hps t ht, g'])
    hlr hEy hfuel
  simp only [cbN, bind_assoc, RubyM.ite_bind, blockM] at hin
  simp only [bind_assoc, blockM]
  rw [hin]
  simp only [bindO_ok, assign_run, isAM_run, Env.lookup_set_self]
  have hrx : (Ex.set "x" vin).lookup "r" = .ref "Array" ra := by
    rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlr
  by_cases hbr : u0 < ps.length
  · have hvin := hvK hbr
    subst hvin
    have hx' : isAVH (H.set ra (.arr (rs ++ pushL g' a u0))) (.int (g (a + u0) * 2)) "Integer" = true := rfl
    simp only [hx', Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hrx, bindO_ok, Env.lookup_set_self, dispatch_array]
    rw [arr_shovel_run rfl (arrGet_set_self (by simpa using hral) _)]
    have hwp : winPush g a ps.length = pushL g' a u0 ++ [.int (g (a + u0) * 2)] := by
      simp only [winPush, show leadNonneg g a ps.length = u0 from rfl, hbr, ↓reduceIte]; rfl
    simp only [St.setHeap, List.set_set, hwp, List.append_assoc]
    refine ⟨_, _, rfl, ?_⟩
    rw [← hEx]; exact restore_wx_set hw hx _ _
  · have hvin := hvA (by omega)
    subst hvin
    have hx' : isAVH (H.set ra (.arr (rs ++ pushL g' a u0))) (.ref "Array" q) "Integer" = false := rfl
    simp only [hx', Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.pure_run]
    have hwp : winPush g a ps.length = pushL g' a u0 := by
      simp only [winPush, show leadNonneg g a ps.length = u0 from rfl, hbr, ↓reduceIte, List.append_nil]; rfl
    rw [hwp]
    refine ⟨_, _, rfl, ?_⟩
    rw [← hEx]; exact restore_wx_set hw hx _ _

/-- **`arr_cons_break_push` の仕様**: 番地 `aa` の配列 `xs`（`L = xs.length`）の `j` 番目が整数 `g j` のとき、
`arr_cons_break_push(a, k)` は新しい配列を返し、その中身は、`L + 1 - k` 個の窓（`j` 番目から `k` 個）のそれぞれで、前から 0 以上で
続く要素と、そのあとに負の要素があればその2倍を積んだもの（`winPush`）を、前の窓から順につないだもの（`consPush`）。出力は変えない。
前提は、`0 < k < 2^62`（`each_cons` の引数の範囲）、`L` が繰り返しの上限より小さいこと、要素の2倍が整数のモードに収まること。 -/
theorem arr_cons_break_push_call (kk aa : Nat) (xs : List Value) (k : Int) (c : Ctx) (st : St) (g : Nat → Int)
    (ha : arrGet st.heap aa = some xs) (hx : ∀ j (hj : j < xs.length), xs[j] = .int (g j))
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : xs.length < c.fuel)
    (hfit2 : ∀ j, j < xs.length → Fits c.mode (g j * 2)) :
    ∃ r st', table cbMs (kk + 8) "arr_cons_break_push" [.ref "Array" aa, .int k] c st =
      (.ok (.ref "Array" r), st') ∧ arrGet st'.heap r = some (consPush g k.toNat (xs.length + 1 - k.toNat)) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, xs.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit2 ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : aa < st.heap.length := arrGet_lt ha
  have hb : ∃ ra S2, denote (table cbMs (kk + 7)) ConsBreakPush.«arr_cons_break_push».body c
        { st with env := ["a", "k"].zip [Value.ref "Array" aa, .int K] } =
        (.ok (.ref "Array" ra), S2) ∧ arrGet S2.heap ra = some (consPush g K S) ∧ S2.out = st.out := by
    rw [ConsBreakPush.Code.«arr_cons_break_push_eq»]
    simp only [ConsBreakPush.Code.«arr_cons_break_push», RubyM.bind_run]
    simp only [List.zip, List.zipWith]
    let ra := st.heap.length
    let H4 : Heap := st.heap ++ [.arr []]
    let E0 : Env := [("r", Value.ref "Array" ra), ("a", Value.ref "Array" aa), ("k", Value.int K)]
    have hE0 : Env.set [("a", Value.ref "Array" aa), ("k", Value.int K)] "r" (.ref "Array" ra) = E0 := by
      simp [E0, Env.set]
    simp only [bindO_ok, assign_run, arrLit, allocO]
    erw [hE0]
    have hla : E0.lookup "a" = .ref "Array" aa := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp only [var_run, hla, hlk, bindO_ok]
    rw [sendBlock_array_enum _ _ (by decide)]
    simp only [blockM, methodKey, show ("Array" ++ "#" ++ "each_cons") = "Array#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    have hra0 : arrGet H4 ra = some (consPush g K 0) := by simp [H4, ra, arrGet, consPush]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ arrGet s.heap ra = some (consPush g K i)
    obtain ⟨r, s', hrun, hcase⟩ := arr_each_cons_stopsGEF (W := (· = ra)) (k := kk + 4) (p := aa) (h := H4)
      (cbMs_nodef _ (by simp)) (by simp only [ra]; omega) (arrGet_append_list ha _) hK hK' (by rw [hL]; exact hfuel)
      (fun j hj => by simp only [H4, ra, List.length_append, List.length_singleton] at hj ⊢; omega)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => ⟨h.1, h.2.1, arrGet_append_list h.2.2 t⟩) ⟨rfl, rfl, hra0⟩
      (by
        intro i hil s v ⟨ho, hfr, hrs⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨⟨q, rfl, hqg⟩, q', hq', hqle⟩ := hR
        cases hq'
        obtain ⟨ps, hpsd⟩ : ∃ ps, (xs.drop i).take K = ps := ⟨_, rfl⟩
        rw [hpsd] at hqg
        have hpl : ps.length = K := by
          subst hpsd; simp only [List.length_take, List.length_drop, hL]; omega
        have hps : ∀ t (ht : t < ps.length), ps[t] = .int (g (i + t)) := by
          intro t ht
          have ht' : i + t < L := by rw [hpl] at ht; omega
          subst hpsd
          simp only [List.getElem_take, List.getElem_drop]
          exact hx _ (by omega)
        have hqr : q ≠ ra := by simp only [H4, List.length_append, List.length_singleton] at hqle; omega
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp only [hbind]
        obtain ⟨v1, Ef, hw1, hrest⟩ := win_push (call := table cbMs (kk + 7)) (c := c) (E0 := E0) (F := st.frames)
          (out := s.out) (a := i) hqg hps hrs hqr (by simp [E0, Env.lookup, List.lookup]) (by simp [E0, List.lookup])
          (by simp [E0, List.lookup]) (by simp [E0])
          (fun t ht => hfit2 (i + t) (by rw [hpl] at ht; omega)) (by rw [hpl]; omega)
        erw [hw1]
        simp only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ra)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w", "x"] Ef :: st.frames = E0 :: st.frames
          rw [hrest]
        · rw [arrGet_set_self (arrGet_lt hrs), consPush_succ, hpl])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hrs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ra, { s' with env := E0, frames := st.frames }, ?_, hrs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ra, S2, hb, hra, ho⟩ := hb
  exact ⟨ra, _, table_call (m := ConsBreakPush.«arr_cons_break_push») rfl rfl hb, hra, ho⟩

/-- **`range_cons_break_push` の仕様**: Range `lo..hi`（要素の数 `L`、`j` 番目は `lo + j`）について、
`range_cons_break_push(lo, hi, k)` は新しい配列を返し、その中身は、`L + 1 - k` 個の窓（`j` 番目から `k` 個）のそれぞれで積んだもの
（`winPush`）を前の窓から順につないだもの（`consPush`）。出力は変えない。前提は、`0 < k < 2^62`、`L` が繰り返しの上限より
小さいこと、要素の2倍が整数のモードに収まること。 -/
theorem range_cons_break_push_call (kk : Nat) (lo hi k : Int) (c : Ctx) (st : St)
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : rangeLen lo hi false < c.fuel)
    (hfit2 : ∀ j : Nat, j < rangeLen lo hi false → Fits c.mode ((lo + j) * 2)) :
    ∃ r st', table cbMs (kk + 8) "range_cons_break_push" [.int lo, .int hi, .int k] c st =
      (.ok (.ref "Array" r), st') ∧
      arrGet st'.heap r = some (consPush (fun j => lo + j) k.toNat (rangeLen lo hi false + 1 - k.toNat)) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp only [Int.toNat_natCast]
  obtain ⟨g, hg⟩ : ∃ g : Nat → Int, (fun j : Nat => lo + j) = g := ⟨_, rfl⟩
  rw [hg]
  have hgj : ∀ j : Nat, g j = lo + j := fun j => by rw [← hg]
  obtain ⟨L, hL⟩ : ∃ L, rangeLen lo hi false = L := ⟨_, rfl⟩
  rw [hL] at hfuel hfit2 ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hb : ∃ ra S2, denote (table cbMs (kk + 7)) ConsBreakPush.«range_cons_break_push».body c
        { st with env := ["lo", "hi", "k"].zip [Value.int lo, .int hi, .int K] } =
        (.ok (.ref "Array" ra), S2) ∧ arrGet S2.heap ra = some (consPush g K S) ∧ S2.out = st.out := by
    rw [ConsBreakPush.Code.«range_cons_break_push_eq»]
    simp only [ConsBreakPush.Code.«range_cons_break_push», RubyM.bind_run]
    simp only [List.zip, List.zipWith]
    let ra := st.heap.length
    let H4 : Heap := st.heap ++ [.arr []]
    let E0 : Env := [("r", Value.ref "Array" ra), ("lo", Value.int lo), ("hi", Value.int hi), ("k", Value.int K)]
    have hE0 : Env.set [("lo", Value.int lo), ("hi", Value.int hi), ("k", Value.int K)] "r" (.ref "Array" ra) = E0 := by
      simp [E0, Env.set]
    simp only [bindO_ok, assign_run, arrLit, allocO]
    erw [hE0]
    have hlo : E0.lookup "lo" = .int lo := by simp [E0, Env.lookup, List.lookup]
    have hhi : E0.lookup "hi" = .int hi := by simp [E0, Env.lookup, List.lookup]
    simp only [var_run, hlo, hhi, bindO_ok]
    rw [rangeM_run, bindO_ok]
    rw [sendBlock_range_enum _ _ _ _ (by decide)]
    simp only [blockM, methodKey, show ("Range" ++ "#" ++ "each_cons") = "Range#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    have hra0 : arrGet H4 ra = some (consPush g K 0) := by simp [H4, ra, arrGet, consPush]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ arrGet s.heap ra = some (consPush g K i)
    obtain ⟨r, s', hrun, hcase⟩ := range_each_cons_stopsGEF (W := (· = ra)) (k := kk + 4) (lo := lo) (up := hi)
      (x := false) (h := H4) (cbMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel)
      (fun j hj => by simp only [H4, List.length_append, List.length_singleton] at hj ⊢; omega)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h) (fun i s t h => ⟨h.1, h.2.1, arrGet_append_list h.2.2 t⟩) ⟨rfl, rfl, hra0⟩
      (by
        intro i hil s v ⟨ho, hfr, hrs⟩ _ hR
        rw [hL, hSd] at hil
        obtain ⟨⟨q, rfl, hqg⟩, q', hq', hqle⟩ := hR
        cases hq'
        obtain ⟨ps, hpsd⟩ : ∃ ps, ((rangeVals lo hi false).drop i).take K = ps := ⟨_, rfl⟩
        rw [hpsd] at hqg
        have hpl : ps.length = K := by
          subst hpsd; simp only [List.length_take, List.length_drop, rangeVals_length, hL]; omega
        have hps : ∀ t (ht : t < ps.length), ps[t] = .int (g (i + t)) := by
          intro t ht
          have ht' : i + t < L := by rw [hpl] at ht; omega
          subst hpsd
          simp only [List.getElem_take, List.getElem_drop]
          rw [rangeVals_getElem, hgj]
        have hqr : q ≠ ra := by simp only [H4, List.length_append, List.length_singleton] at hqle; omega
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp only [hbind]
        obtain ⟨v1, Ef, hw1, hrest⟩ := win_push (call := table cbMs (kk + 7)) (c := c) (E0 := E0) (F := st.frames)
          (out := s.out) (a := i) hqg hps hrs hqr (by simp [E0, Env.lookup, List.lookup]) (by simp [E0, List.lookup])
          (by simp [E0, List.lookup]) (by simp [E0])
          (fun t ht => by rw [hgj]; exact hfit2 (i + t) (by rw [hpl] at ht; omega)) (by rw [hpl]; omega)
        erw [hw1]
        simp only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ra)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w", "x"] Ef :: st.frames = E0 :: st.frames
          rw [hrest]
        · rw [arrGet_set_self (arrGet_lt hrs), consPush_succ, hpl])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hrs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ra, { s' with env := E0, frames := st.frames }, ?_, hrs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ra, S2, hb, hra, ho⟩ := hb
  exact ⟨ra, _, table_call (m := ConsBreakPush.«range_cons_break_push») rfl rfl hb, hra, ho⟩

end SpinelSem.Specs.ConsBreakPush
