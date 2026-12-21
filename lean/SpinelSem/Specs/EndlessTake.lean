import SpinelSem.SpecSupport
import SpinelSem.FromRuby.EndlessTake
import SpinelSem.EndlessTakeLemmas
import SpinelSem.ChunkReservedLemmas
import SpinelSem.SliceErrLemmas
import SpinelSem.Specs.ChunkKeys

/-!
# tests/programs/endless_take.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`EndlessTake.Code.<メソッド名>`）と、
それが評価器と一致すること（`EndlessTake.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/EndlessTake.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.EndlessTake

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/endless_take.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel EndlessTake.program =
      { stdout := "[3, 5, 7, 9]\n[5]\n[0, 7, 14]\n10\n-6\n10\n[1, 4, 7, 10, 13, 16, 19]\n[-10, -6, -2, 2]\n[]\n[2, 2, 1]\nerror: negative\n[1, 3, 5]\n8\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 終わりのない `step` の `take`・`find`・`take_while` と、`chunk` のブロックの例外

`take_k` は `a.step(nil, s).take(k)`、`next_multiple` は `a.step(nil, 1).find { |x| x % m == 0 }`、`below` は
`a.step(nil, s).take_while { |x| x < lim }`。どれも終わりのない ArithmeticSequence を途中で止める（`EndlessTakeLemmas.lean`）。
`chunk_sizes` は、ブロックが負の数で ArgumentError を起こす `chunk` の Enumerator の `map`（`enumr_chunk_map_errG`）。
-/

/-- endless_take.rb のメソッド表。 -/
def etMs : Methods :=
  [EndlessTake.«take_k», EndlessTake.«next_multiple», EndlessTake.«below», EndlessTake.«chunk_sizes»]

theorem etMs_free : EnumrFree etMs := by
  intro f hf
  simp only [enumrNextNames, List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

theorem etMs_nodef (f : String) (hf : f ∈ ["Integer#step", "Enumerator#take", "Enumerator#%each_pack&", "Array#%aseq_y&",
    "Enumerator#find&", "Enumerator#take_while&", "Enumerator#map&", "Array#%chunk_y&", "Array#%chunk_p&", "Array#%chunk_e",
    procCallName]) : NoDef etMs f := by
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-- **`take_k` の呼び出しの仕様**: `take_k(a, s, n)`（`s ≠ 0`、`n ≥ 1`）は新しい配列 `[a, a + s, ..., a + (n - 1) * s]` を返す。
出力は変えず、呼び出す前からあるヒープのオブジェクトも変えない。値が Fixnum の範囲に収まり、`n` が繰り返しの上限を越えないこと。 -/
theorem take_k_call (kk : Nat) (a s : Int) (n : Nat) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hfa : fixnumOk a = true) (hfs : fixnumOk s = true) (hfix : ∀ i < n, fixnumOk (a + i * s) = true)
    (hn : 0 < n) (hfuel : n ≤ c.fuel) :
    ∃ st', table etMs (kk + 6) "take_k" [.int a, .int s, .int n] c st = (.ok (.ref "Array" (st.heap.length + 2)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 2) = some ((List.range n).map (fun i => .int (a + i * s))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table etMs (kk + 5)) EndlessTake.«take_k».body c
      { st with env := ["a", "s", "k"].zip [Value.int a, Value.int s, Value.int n] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 2) = some ((List.range n).map (fun i => .int (a + i * s))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessTake.Code.«take_k_eq»]
    simp only [EndlessTake.Code.«take_k», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := kk + 3) (a := a) (s := s) (c := c)
      (st := { st with env := ["a", "s", "k"].zip [Value.int a, Value.int s, Value.int n] }) etMs_free
      (etMs_nodef _ (by simp)) hs
    simp only [List.zip, List.zipWith] at hd hes
    rw [hd]
    simp only [bindO_ok]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [dispatch_ref _ _ (by decide) (by decide) (by decide)]
    simp only [methodKey, show ("Enumerator" ++ "#" ++ "take") = "Enumerator#take" from rfl]
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    have hHl : H.length = st.heap.length + 2 := by simp [H]
    have hw : arrGet H st.heap.length = some [.int a, .int a, .nil, .int s, .bool false] := by simp [H, arrGet]
    obtain ⟨s', hrun, -, ho, hva, hu⟩ := enumr_aseq_inf_take (k := kk) (st := { st with
        env := [("a", Value.int a), ("s", Value.int s), ("k", Value.int n)], heap := H }) (.inr rfl)
      etMs_free (etMs_nodef _ (by simp)) (etMs_nodef _ (by simp)) hf hrecv hmeth hw hs hfa hfs hfix hn hfuel
    simp only [hHl] at hrun hva hu
    refine ⟨s', hrun, ho, hva, ?_⟩
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    exact h1.trans (HeapUpd.mono (fun j hj => by omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessTake.«take_k») rfl rfl hb, ho, hq, hu⟩

/-- 1つの引数 `|x|` のブロック（本体 `body`）の1回: 渡された値を `x` に入れて本体を動かし、その値を返す。
ほかのローカル変数（メソッドの引数）は、ブロックのあとも変わらない。 -/
theorem x_blk_step {body : RubyM Value} (c : Ctx) {s : St} {E : Env} {F : List Env} {v w : Value} {H' : Heap}
    (hF : s.frames = E :: F) (hr : List.lookup "x" E = none)
    (hbody : body c { s with env := E.set "x" v, frames := F } = (.ok w, { s with env := E.set "x" v, frames := F, heap := H' })) :
    ∃ E', yieldBlkO ["x"] ["x"] (body c) [v] s = (.ok w, { s with heap := H', frames := E' :: F }) ∧
      List.lookup "x" E' = none ∧ ∀ z, z ≠ "x" → List.lookup z E' = List.lookup z E := by
  refine ⟨restoreVars E ["x"] (E.set "x" v), ?_, ?_, ?_⟩
  · rw [yieldBlkO_cons hF]
    simp [bindParams, yieldArgs_one, hbody, handleO, retToO, excO]
  · exact restoreVars_lookup_none _ hr _ (.inr (by simp))
  · intro z hz
    rw [restoreVars_lookup_notin _ (by simp [hz]), lookup_set_ne _ _ hz]

/-- `x % m == 0` のブロックの本体（`m` は正で Fixnum の範囲。Ruby の `%` は `Int.emod` と同じ）。 -/
theorem modEq_body (c : Ctx) {s : St} {n m : Int} (hv : List.lookup "x" s.env = some (.int n))
    (hmv : List.lookup "m" s.env = some (.int m)) (hm : 0 < m) (hm' : m ≤ int64Max) :
    (do binop .eq (← binop .mod (← var "x") (← var "m")) (← lit 0) : RubyM Value) c s =
      (.ok (.bool (decide (n % m = 0))), s) := by
  have h0 : evalLit c.mode 0 = .ok (.int 0) := by cases c.mode <;> rfl
  have hfm : n.fmod m = n % m := Int.fmod_eq_emod_of_nonneg n (by omega)
  have hlo := Int.emod_nonneg n (b := m) (by omega)
  have hhi := Int.emod_lt_of_pos n hm
  have hfit : Fits c.mode (n.fmod m) := fits_of_le (by rw [hfm]; unfold int64Min; omega) (by rw [hfm]; omega)
  simp [h0, RubyM.bind_run, var_run, Env.lookup_of_lookup hv, Env.lookup_of_lookup hmv, lit, binop_run,
    evalBinOp_mod (by omega) hfit, evalBinOp_eq, liftE, hfm]

/-- **`next_multiple` の呼び出しの仕様**: `m` が正のとき、`next_multiple(a, m)` は `a` 以上で最初の `m` の倍数 `a + K` を返す
（`a, a + 1, ..., a + K - 1` は倍数でない）。出力とヒープは変えない。値が Fixnum の範囲に収まり、`K` が繰り返しの上限より
小さいこと。 -/
theorem next_multiple_call (k : Nat) (a m : Int) (K : Nat) (c : Ctx) (st : St) (hm : 0 < m) (hm' : m ≤ int64Max)
    (hK : (a + K) % m = 0) (hpre : ∀ i < K, (a + i) % m ≠ 0)
    (hfix : ∀ i ≤ K, fixnumOk (a + i) = true) (hfuel : K < c.fuel) :
    ∃ st', table etMs (k + 6) "next_multiple" [.int a, .int m] c st = (.ok (.int (a + K)), st') ∧
      st'.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  have hb : ∃ S2, denote (table etMs (k + 5)) EndlessTake.«next_multiple».body c
      { st with env := ["a", "m"].zip [Value.int a, Value.int m] } = (.ok (.int (a + K)), S2) ∧
      S2.out = st.out ∧ HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessTake.Code.«next_multiple_eq»]
    simp only [EndlessTake.Code.«next_multiple», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl]
    have hl1 : evalLit c.mode 1 = .ok (.int 1) := by cases c.mode <;> rfl
    simp only [lit, hl1, liftE, bindO_ok]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := k + 3) (a := a) (s := 1) (c := c)
      (st := { st with env := [("a", Value.int a), ("m", Value.int m)] }) etMs_free (etMs_nodef _ (by simp)) (by decide)
    rw [hd]
    simp only [bindO_ok]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int 1, Value.bool false], HeapObj.fields fs]
    let E0 : Env := [("a", Value.int a), ("m", Value.int m)]
    let F0 := st.frames
    have hw : arrGet H st.heap.length = some [.int a, .int a, .nil, .int 1, .bool false] := by simp [H, arrGet]
    have hfind := enumr_aseq_inf_find (k := k) (N := K) (st := St.mk E0 st.out H (E0 :: F0)) etMs_free
      (etMs_nodef _ (by simp)) (etMs_nodef _ (by simp)) hf hrecv hmeth hw (by decide)
      (by simpa using hfix 0 (Nat.zero_le _)) (by decide) (fun i hi => by simpa using hfix i hi) hfuel
      (yieldBlkO ["x"] ["x"] ((do binop .eq (← binop .mod (← var "x") (← var "m")) (← lit 0) : RubyM Value) c))
      (fun i x => x.out = st.out ∧ i ≤ K ∧ ∃ E F, x.frames = E :: F ∧ List.lookup "x" E = none ∧
        List.lookup "m" E = some (.int m))
      (fun v x => v = .int (a + K) ∧ x.out = st.out ∧ ∃ E F, x.frames = E :: F)
      (fun _ _ _ h => h) (fun _ _ _ h => h) (fun _ _ _ h => h)
      ⟨rfl, Nat.zero_le _, E0, F0, rfl, rfl, rfl⟩
      (fun x ⟨_, h, _⟩ => by omega)
      (by
        intro i hi x ⟨ho, hiK, E, F, hF, hEx, hEm⟩ _
        obtain ⟨E', hy, hEx', hEz'⟩ := x_blk_step (H' := x.heap) c hF hEx
          (modEq_body c (s := { x with env := E.set "x" (.int (a + i * 1)), frames := F }) (lookup_set_self _ _ _)
            (by dsimp only; rw [lookup_set_ne _ _ (by decide)]; exact hEm) hm hm')
        refine ⟨_, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ?_⟩
        by_cases hik : i < K
        · have hp := hpre i hik
          simp only [Int.mul_one, Value.truthy, hp, decide_false, Bool.false_eq_true, ite_false]
          exact ⟨ho, by omega, E', F, rfl, hEx', by rw [hEz' "m" (by decide)]; exact hEm⟩
        · have hiK' : i = K := by omega
          subst hiK'
          simp only [Int.mul_one, Value.truthy, hK, decide_true, ite_true]
          exact ⟨by simp, ho, E', F, rfl⟩)
    obtain ⟨v, s', hrun, -, hu, rfl, ho, E, F, hF⟩ := hfind
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    simp only [show ("Enumerator#" ++ "find") = "Enumerator#find" from rfl]
    refine ⟨_, hcb, ho, ?_⟩
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int 1, Value.bool false], HeapObj.fields fs]
    exact h1.trans (HeapUpd.mono (fun j hj => hj.elim) hu)
  obtain ⟨S2, hb, ho, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessTake.«next_multiple») rfl rfl hb, ho, hu⟩

/-- `x < lim` のブロックの本体。 -/
theorem lt_body (c : Ctx) {s : St} {n l : Int} (hv : List.lookup "x" s.env = some (.int n))
    (hl : List.lookup "lim" s.env = some (.int l)) :
    (do binop .lt (← var "x") (← var "lim") : RubyM Value) c s = (.ok (.bool (decide (n < l))), s) := by
  simp [RubyM.bind_run, var_run, Env.lookup_of_lookup hv, Env.lookup_of_lookup hl, binop_run, evalBinOp_lt, liftE]

/-- **`below` の呼び出しの仕様**: `below(a, s, lim)`（`s ≠ 0`）は新しい配列 `[a, a + s, ..., a + (K - 1) * s]` を返す。`K` は
`a + i * s < lim` がはじめて成り立たなくなる添字。出力は変えず、呼び出す前からあるヒープのオブジェクトも変えない。値が Fixnum の
範囲に収まり、`K` が繰り返しの上限より小さいこと。 -/
theorem below_call (k : Nat) (a s lim : Int) (K : Nat) (c : Ctx) (st : St) (hs : s ≠ 0)
    (hpre : ∀ i < K, a + i * s < lim) (hK : lim ≤ a + K * s)
    (hfs : fixnumOk s = true) (hfix : ∀ i ≤ K, fixnumOk (a + i * s) = true) (hfuel : K < c.fuel) :
    ∃ st', table etMs (k + 6) "below" [.int a, .int s, .int lim] c st = (.ok (.ref "Array" (st.heap.length + 2)), st') ∧
      st'.out = st.out ∧ arrGet st'.heap (st.heap.length + 2) = some ((List.range K).map (fun i => .int (a + i * s))) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap st'.heap := by
  let f : Nat → Value := fun i => .int (a + i * s)
  have hb : ∃ S2, denote (table etMs (k + 5)) EndlessTake.«below».body c
      { st with env := ["a", "s", "lim"].zip [Value.int a, Value.int s, Value.int lim] } =
        (.ok (.ref "Array" (st.heap.length + 2)), S2) ∧
      S2.out = st.out ∧ arrGet S2.heap (st.heap.length + 2) = some ((List.range K).map f) ∧
      HeapUpd (fun j => st.heap.length ≤ j) st.heap S2.heap := by
    rw [EndlessTake.Code.«below_eq»]
    simp only [EndlessTake.Code.«below», RubyM.bind_run, var_run, bindO_ok]
    simp only [Env.lookup, List.zip, List.zipWith, List.lookup, show ("a" == "a") = true from rfl,
      show ("s" == "a") = false from rfl, show ("s" == "s") = true from rfl]
    obtain ⟨fs, hd, hes⟩ := int_step_inf_aseq (k := k + 3) (a := a) (s := s) (c := c)
      (st := { st with env := [("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim)] }) etMs_free
      (etMs_nodef _ (by simp)) hs
    rw [hd]
    simp only [bindO_ok]
    obtain ⟨fs', hf, hrecv, hmeth, -⟩ := hes
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    try simp only [blockM, methodKey, show ("Enumerator" ++ "#") = "Enumerator#" from rfl]
    let H := st.heap ++ [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    let E0 : Env := [("a", Value.int a), ("s", Value.int s), ("lim", Value.int lim)]
    let F0 := st.frames
    have hHl : H.length = st.heap.length + 2 := by simp [H]
    have hw : arrGet H st.heap.length = some [.int a, .int a, .nil, .int s, .bool false] := by simp [H, arrGet]
    have htw := enumr_aseq_inf_take_while (k := k) (N := K) (st := St.mk E0 st.out H (E0 :: F0)) etMs_free
      (etMs_nodef _ (by simp)) (etMs_nodef _ (by simp)) hf hrecv hmeth hw hs
      (by simpa using hfix 0 (Nat.zero_le _)) hfs hfix hfuel
      (yieldBlkO ["x"] ["x"] ((do binop .lt (← var "x") (← var "lim") : RubyM Value) c))
      (fun i vs x => x.out = st.out ∧ i ≤ K ∧ vs = (List.range i).map f ∧ ∃ E F, x.frames = E :: F ∧
        List.lookup "x" E = none ∧ List.lookup "lim" E = some (.int lim))
      (fun vs x => x.out = st.out ∧ vs = (List.range K).map f ∧ ∃ E F, x.frames = E :: F)
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ h => h)
      ⟨rfl, Nat.zero_le _, rfl, E0, F0, rfl, rfl, rfl⟩
      (fun vs x ⟨_, h, _⟩ => by omega)
      (by
        intro i hi vs x ⟨ho, hiK, hvs, E, F, hF, hEx, hEl⟩ _ _
        obtain ⟨E', hy, hEx', hEz'⟩ := x_blk_step (H' := x.heap) c hF hEx
          (lt_body c (s := { x with env := E.set "x" (.int (a + i * s)), frames := F }) (lookup_set_self _ _ _)
            (by dsimp only; rw [lookup_set_ne _ _ (by decide)]; exact hEl))
        refine ⟨_, _, hy, rfl, by simp [hF], ⟨[], by simp⟩, ?_⟩
        by_cases hik : i < K
        · have hp := hpre i hik
          simp only [Value.truthy, hp, decide_true, ite_true]
          refine ⟨ho, by omega, by rw [hvs, List.range_succ, List.map_append]; rfl, E', F, rfl, hEx', ?_⟩
          rw [hEz' "lim" (by decide)]; exact hEl
        · have hiK' : i = K := by omega
          subst hiK'
          have hp : ¬ a + i * s < lim := by omega
          simp only [Value.truthy, hp, decide_false, Bool.false_eq_true, ite_false]
          exact ⟨ho, hvs, E', F, rfl⟩)
    obtain ⟨vs, s', hrun, -, hva, hu, ho, hvs, E, F, hF⟩ := htw
    have hcb := callBlockO_ok (st := St.mk E0 st.out H F0) hrun hF
    rw [hHl] at hcb hva
    simp only [show ("Enumerator#" ++ "take_while") = "Enumerator#take_while" from rfl]
    refine ⟨_, hcb, ho, by rw [hva, hvs], ?_⟩
    have h1 := HeapUpd.append (fun j => st.heap.length ≤ j) st.heap
      [HeapObj.arr [Value.int a, Value.int a, Value.nil, Value.int s, Value.bool false], HeapObj.fields fs]
    exact h1.trans (HeapUpd.mono (fun j hj => by simp [H] at hj; omega) hu)
  obtain ⟨S2, hb, ho, hq, hu⟩ := hb
  exact ⟨_, table_call (m := EndlessTake.«below») rfl rfl hb, ho, hq, hu⟩

/-! #### `chunk_sizes`（ブロックが ArgumentError を起こす `chunk` の Enumerator の `map`） -/

open SpinelSem.Specs.ChunkKeys (pair_blk_step)

/-- `chunk` のブロックの本体（`raise ArgumentError, "negative" if x < 0; x.even?`）。 -/
def ckBody : Expr :=
  .seq (.ite (.binop .lt (.var "x") (.int 0)) (.raiseC "ArgumentError" (.str "negative")) .nil) (.send (.var "x") "even?" [])

/-- 0 以上の数のキー（`x.even?`）。 -/
def evenKey (n : Int) : Value := .bool (decide (n % 2 = 0))

/-- ブロックの Proc を 0 以上の Integer で呼ぶと、状態を変えずに `x.even?` を返す。 -/
theorem ck_proc_ok {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int) (hn : 0 ≤ n)
    (hh : s.heap[L]? = some (.proc false ["x"] ckBody P0)) :
    table etMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.ok (evenKey n), s) := by
  obtain ⟨h1, h2, h3⟩ := etMs_nodef procCallName (by simp)
  have h0 : ¬ n < 0 := by omega
  have hb : denote (table etMs k') ckBody c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.ok (evenKey n), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    simp [ckBody, denote, rubym, bindParams, var_run, Env.lookup_set_self, h0, evenKey, binop, binopO,
      evalBinOp, intBinOp, liftE, dispatch, dispatchO, primSendO, evalSend_even, denoteArgs_nil]
    have hbm : isBuiltinMethod (Value.int n).className "even?" = true := by
      simp [Value.className, isBuiltinMethod, builtinMethodNames]
    simp [hbm]
    rfl
  rw [table_proc_call h1 h2 h3 hh hb]

/-- ブロックの Proc を負の Integer で呼ぶと、状態を変えずに ArgumentError で止まる。 -/
theorem ck_proc_err {k' L : Nat} {P0 : Env} {c' : Ctx} {s : St} (n : Int) (hn : n < 0)
    (hh : s.heap[L]? = some (.proc false ["x"] ckBody P0)) :
    table etMs (k' + 1) procCallName [.ref "Proc" L, .int n] c' s = (.error (.exc "ArgumentError" "negative"), s) := by
  obtain ⟨h1, h2, h3⟩ := etMs_nodef procCallName (by simp)
  have hb : denote (table etMs k') ckBody c'
      { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) } =
      (.error (.exc "ArgumentError" "negative"), { s with env := bindParams P0 ["x"] (yieldArgs ["x"] [.int n] s.heap) }) := by
    rw [yieldArgs_one]
    simp [ckBody, denote, rubym, bindParams, var_run, Env.lookup_set_self, binop, binopO, liftE, evalBinOp_lt, hn]
  have := table_proc_call_exc h1 h2 h3 hh hb
  simpa using this

/-- **`chunk_sizes` が ArgumentError で止まる**: `xs` に負の数があれば、
`xs.chunk { |x| raise ArgumentError, "negative" if x < 0; x.even? }.map { |_k, v| v.size }` は ArgumentError で止まり、
出力は変わらない（最初の負の数より前で閉じた区切りの長さは、値を捨てるブロックで求めるだけ）。 -/
theorem chunk_sizes_err (k pa : Nat) (xs : List Int) (c : Ctx) (st : St)
    (ha : arrGet st.heap pa = some (xs.map .int)) (hfuel : xs.length < c.fuel) (hneg : ∃ x ∈ xs, x < 0) :
    ∃ st', table etMs (k + 6) "chunk_sizes" [.ref "Array" pa] c st = (.error (.exc "ArgumentError" "negative"), st') ∧
      st'.out = st.out := by
  have hb : ∃ S2, denote (table etMs (k + 5)) EndlessTake.«chunk_sizes».body c
      { st with env := ["xs"].zip [Value.ref "Array" pa] } = (.error (.exc "ArgumentError" "negative"), S2) ∧
      S2.out = st.out := by
    rw [EndlessTake.Code.«chunk_sizes_eq»]
    simp only [EndlessTake.Code.«chunk_sizes», RubyM.bind_run, var_run, bindO_ok]
    simp [procM, procLitO, ensureCells, allocO, List.lookup, ctorKey, Env.lookup]
    let L := st.heap.length
    let P0 : Env := procEnv [("xs", Value.ref "Array" pa)] []
    let S1 : St := St.mk [("xs", Value.ref "Array" pa)] st.out (st.heap ++ [HeapObj.proc false ["x"] ckBody P0]) st.frames
    obtain ⟨fs, hd, hfs, hrecv, hmeth⟩ := arr_chunk_enumr (ms := etMs) (k := k + 3) (b := pa) (p := L) (c := c) (st := S1)
      etMs_free (etMs_nodef _ (by simp))
    simp only [show Expr.seq ((Expr.binop BinOp.lt (Expr.var "x") (Expr.int 0)).ite
        (Expr.raiseC "ArgumentError" (Expr.str "negative")) Expr.nil) ((Expr.var "x").send "even?" []) = ckBody from rfl]
    rw [hd]
    simp only [bindO_ok]
    rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
    simp only [blockM, methodKey]
    let j := xs.findIdx (fun n => decide (n < 0))
    have hj : j < xs.length := List.findIdx_lt_length_of_exists (by obtain ⟨x, hx, hx0⟩ := hneg; exact ⟨x, hx, by simpa using hx0⟩)
    have hjneg : xs[j] < 0 := by simpa using List.findIdx_getElem (w := hj)
    have hpre : ∀ i (hi : i < j), ¬ xs[i]'(by omega) < 0 := by
      intro i hi; simpa using List.not_of_lt_findIdx hi
    let ys : List Value := xs.map .int
    let ks : List Value := (xs.take j).map evenKey
    let H : Heap := S1.heap ++ [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs]
    have hw : arrGet H S1.heap.length = some [.ref "Array" pa, .ref "Proc" L] := by simp [H, arrGet]
    have ha' : arrGet H pa = some ys := by
      have := arrGet_append_list ha ([HeapObj.proc false ["x"] ckBody P0] ++
        [HeapObj.arr [Value.ref "Array" pa, Value.ref "Proc" L], HeapObj.fields fs])
      simpa [H, S1] using this
    have hkl : ks.length = j := by simp [ks]; omega
    have hL : ys.length = xs.length := by simp [ys]
    have hH : H[L]? = some (.proc false ["x"] ckBody P0) := by
      simp [H, S1, L]
    have hkey : ∀ i (hi : i < ks.length) k' (c' : Ctx) (s : St), c'.mode = c.mode →
        HeapUpd (fun j => H.length ≤ j) H s.heap →
        table etMs (k' + 1) procCallName [.ref "Proc" L, ys[i]'(by omega)] c' s = (.ok ks[i], s) := by
      intro i hi k' c' s _ hu
      have hh := hu.getElem? (by simp [H, S1, L]) hH
      have hyi : ys[i]'(by omega) = .int (xs[i]'(by omega)) := by simp [ys]
      have hki : ks[i] = evenKey (xs[i]'(by omega)) := by simp [ks]
      rw [hyi, hki]
      exact ck_proc_ok _ (by have := hpre i (by omega); omega) hh
    have hstop : ChunkStop (fun j => H.length ≤ j) etMs c.mode H L (ys[ks.length]'(by omega))
        (.exc "ArgumentError" "negative") := by
      refine .inr ⟨"ArgumentError", "negative", .nil, rfl, fun k' c' s _ hu => ⟨s, ?_, rfl, [], by simp⟩⟩
      have hh := hu.getElem? (by simp [H, S1, L]) hH
      have hyi : ys[ks.length]'(by omega) = .int (xs[j]) := by simp [ys, hkl]
      rw [hyi]
      exact ck_proc_err _ hjneg hh
    have hck : ∀ v ∈ ks, ChunkKey v := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
      have hki : ks[i] = evenKey (xs[i]'(by omega)) := by simp [ks]
      rw [hki]
      exact .inl (.inl (.inr (.inl ⟨_, rfl⟩)))
    let Y : Blk := yieldBlkO ["_k", "v"] ["_k", "v"] ((do dispatch (table etMs (k + 5)) (← var "v") "size" [] : RubyM Value)
      { c with blk := c.blk })
    let E0 := S1.env
    let F0 := S1.frames
    let J : Nat → List Value → St → Prop := fun _ _ s => s.out = st.out ∧ (∃ E, s.frames = E :: F0 ∧
      List.lookup "_k" E = none ∧ List.lookup "v" E = none)
    have hmap := enumr_chunk_map_errG (ms := etMs) (k := k) (a := S1.heap.length + 1) (w := S1.heap.length) (b := pa)
      (p := L) (c := c) (h := H) (ys := ys) (ks := ks) (etMs_nodef _ (by simp)) (etMs_nodef _ (by simp))
      (etMs_nodef _ (by simp)) (etMs_nodef _ (by simp)) hfs hrecv hmeth hw ha' (by omega) (by omega) hkey hstop hck
      Y (St.mk E0 S1.out H (E0 :: F0)) J rfl
      (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
      ⟨rfl, ⟨E0, rfl, by simp [E0, S1], by simp [E0, S1]⟩⟩ (by
        intro i hi vs s v ⟨ho, ⟨E, hF, hEa, hEb⟩⟩ _ _ ⟨hi', q, r, hvq, hq, hr⟩
        subst hvq
        obtain ⟨E', hy, hEa', hEb', -⟩ := pair_blk_step (body := fun c s =>
            (do dispatch (table etMs (k + 5)) (← var "v") "size" [] : RubyM Value) c s)
          { c with blk := c.blk } hF hEa hEb hq (H' := s.heap) (w := .int (((chunkAccK (ks.zip ys)).2[i]'hi').2.length : Int))
          (by simp [RubyM.bind_run, var_run, Env.lookup_set_self, dispatch_array, arraySendO, hr])
        exact ⟨_, _, hy, rfl, ⟨[], by simp⟩, ho, ⟨E', rfl, hEa', hEb'⟩⟩)
    obtain ⟨s', hrun, -, vs, e', F', ho, -⟩ := hmap
    have hcb := callBlockO_exc (st := St.mk E0 S1.out H F0) hrun
    simp only [show ("Enumerator" ++ "#" ++ "map") = "Enumerator#map" from rfl]
    erw [hcb]
    exact ⟨_, rfl, by simpa [popFrameSt, excFix] using ho⟩
  obtain ⟨S2, hb, ho⟩ := hb
  exact ⟨_, table_call_error (m := EndlessTake.«chunk_sizes») rfl rfl hb, by simp [ho]⟩

end SpinelSem.Specs.EndlessTake
