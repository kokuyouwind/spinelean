import SpinelSem.SpecSupport
import SpinelSem.FromRuby.UniqReceiverMut
import SpinelSem.UniqEnumLemmas

/-!
# tests/programs/uniq_receiver_mut.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`UniqReceiverMut.Code.<メソッド名>`）と、
それが評価器と一致すること（`UniqReceiverMut.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/UniqReceiverMut.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.UniqReceiverMut

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/uniq_receiver_mut.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel UniqReceiverMut.program =
      { stdout := "[[[1, 10], [2, 0]], {1 => 10, 2 => 0, 3 => 0, 4 => 0}]\n[[[7, 1]], {7 => 1}]\n[[[1, 3], [2, 4]], {1 => 6, 2 => 8, 3 => 12, 4 => 14}]\n[\"can't add a new key into hash during iteration\", {1 => 10, 2 => 20, 0 => -1}]\ncan't add a new key into hash during iteration\n2\n[[1, 1]]\n[[1, 2], [1, 2]]\n[[1, 12, 10], [1, 5, 12, 10, 50]]\n3\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階92: 受け手に新しいキーを足すブロックの Hash#uniq

`hash_uniq_raise(h)` のブロック `{ |k, v| h[k + 100] = v; v }` は、`uniq` が回している Hash そのものに新しいキーを足そうとする。
`each` の間なので RuntimeError になる（`hashIterAddError`）。一般の仕様 `hash_uniq_blk_end` の「ブロックが例外を起こす」側を使い、
1回目のブロックで止まること、`uniq` も同じ例外で止まること、Hash は元のまま（`each` の数も元に戻る）であることを示す。
-/

/-- uniq_receiver_mut.rb のメソッド表（トップレベルのメソッドと `Bag`）。 -/
def urmMs : Methods := [UniqReceiverMut.«hash_uniq_zero_next», UniqReceiverMut.«hash_uniq_double»,
  UniqReceiverMut.«hash_uniq_add_key», UniqReceiverMut.«hash_uniq_raise», UniqReceiverMut.«hash_uniq_add_first»,
  UniqReceiverMut.«bag_uniq_pop», UniqReceiverMut.«bag_uniq_grow», UniqReceiverMut.«bag_uniq_raise»] ++
  UniqReceiverMut.«Bag».methodsIn []

theorem urmMs_huniq : NoDef urmMs "Hash#uniq&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- `hash_uniq_raise` のブロックの本体。 -/
def raiseBody (call : Callee) : RubyM Value := do
  let _ ← dispatch call (← var "h") "[]=" [← binop .add (← var "k") (← lit 100), ← var "v"]
  var "v"

/-- `hash_uniq_raise` のブロック `{ |k, v| h[k + 100] = v; v }` の1回: 組の配列 `[k0, v0]`（番地 `p`）を分解して受け、`each` の
途中の Hash（番地 `a`、`each` の数が 0 でない）にまだないキー `k0 + 100` を足そうとして RuntimeError で止まる。ヒープと出力は変えない。 -/
theorem raise_blk_step (call : Callee) (c : Ctx) {s : St} {E : Env} {F : List Env} {p a : Nat} {k0 : Int} {v0 : Value}
    {es : List (Value × Value)} {d : Value} {m : Nat}
    (hF : s.frames = E :: F) (hh : List.lookup "h" E = some (.ref "Hash" a)) (hp : arrGet s.heap p = some [.int k0, v0])
    (ha : s.heap[a]? = some (.hash es d (m + 1))) (hin : hashLookup es (.int (k0 + 100)) = none)
    (hfit : Fits c.mode (k0 + 100)) :
    ∃ s', yieldBlkO ["k", "v"] ["k", "v"] (raiseBody call c) [.ref "Array" p] s = (.error hashIterAddError, s') ∧
      s'.heap = s.heap ∧ s'.out = s.out := by
  rw [yieldBlkO_cons hF]
  have hsh : Env.lookup ((E.set "k" (.int k0)).set "v" v0) "h" = .ref "Hash" a := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_of_ne _ _ (by decide)]; simp [env_lookup_eq, hh]
  have hkk : Env.lookup ((E.set "k" (.int k0)).set "v" v0) "k" = .int k0 := by
    rw [Env.lookup_set_of_ne _ _ (by decide), Env.lookup_set_self]
  have hg : hashGet s.heap a = some (es, d, m + 1) := by simp [hashGet, ha]
  have h100 : Fits c.mode 100 := fits_of_or (by cases c.mode <;> simp)
  simp [raiseBody, yieldArgs, hp, bindParams, RubyM.bind_run, bindO_ok, var_run, hsh, hkk, dispatch,
    dispatchO, enumFallback, builtinEnumPlainNames, hashSendO, hg, binop, binopO, evalBinOp_add hfit, lit_run h100, liftE,
    hashKeyIn, hashKeyLike, isNaNKey, hin, retToO, handleO, excO, hashIterAddError, hashKeyOk]

/-- **`hash_uniq_raise` の仕様**: 先頭の組のキーが Integer `k0` で、キー `k0 + 100` がまだない Hash（番地 `a`、組 `es`）について、
`hash_uniq_raise(h)`（`h.uniq { |k, v| h[k + 100] = v; v }`）は、1回目のブロックで RuntimeError（each の間に新しいキーを足した）で
止まる。出力は変えず、Hash は元のまま（組も `each` の数も同じ）。前提は、組の数が繰り返しの上限より小さく、Spinel モードでは
`k0 + 100` が Integer に収まること。 -/
theorem hash_uniq_raise_call (k a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k0 : Int) (v0 : Value)
    (c : Ctx) (st : St) (ha : hashGet st.heap a = some (es, d, n)) (h0 : es[0]? = some (.int k0, v0))
    (hin : hashLookup es (.int (k0 + 100)) = none) (hfit : Fits c.mode (k0 + 100)) (hfuel : es.length < c.fuel) :
    ∃ st', table urmMs (k + 2) "hash_uniq_raise" [.ref "Hash" a] c st = (.error hashIterAddError, st') ∧
      st'.out = st.out ∧ st'.heap[a]? = some (.hash es d n) := by
  have hb : ∃ S2, denote (table urmMs (k + 1)) UniqReceiverMut.«hash_uniq_raise».body c
      { st with env := ["h"].zip [Value.ref "Hash" a] } = (.error hashIterAddError, S2) ∧ S2.out = st.out ∧
      S2.heap[a]? = some (.hash es d n) := by
    rw [UniqReceiverMut.Code.«hash_uniq_raise_eq»]
    simp only [UniqReceiverMut.Code.«hash_uniq_raise», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Hash" "uniq" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup]
    simp only [blockM]
    let E0 : Env := [("h", .ref "Hash" a)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"] (raiseBody (table urmMs (k + 1)) c)) }
    let J : Nat → St → Prop := fun i s => i = 0 ∧ s.out = st.out ∧ s.frames = E0 :: st.frames ∧
      ∃ m, s.heap[a]? = some (.hash es d m)
    let Q : Error → St → Prop := fun e s => e = hashIterAddError ∧ s.out = st.out ∧ ∃ m, s.heap[a]? = some (.hash es d m)
    have hA := heap_of_hashGet ha
    have hlt : a < st.heap.length := (List.getElem?_eq_some_iff.1 hA).1
    have hes0 : 0 < es.length := by
      rcases Nat.eq_zero_or_pos es.length with h | h
      · rw [List.length_eq_zero_iff.1 h] at h0; cases h0
      · exact h
    have hset : ∀ (H : Heap) j o (m : Nat), H[a]? = some (.hash es d m) → j ≠ a → (H.set j o)[a]? = some (.hash es d m) :=
      fun H j o m h hj => by rw [List.getElem?_set_ne hj]; exact h
    have hlen : (List.replicate es.length (Value.int 0)).length = es.length := List.length_replicate
    rcases hash_uniq_blk_end (ms := urmMs) (k := k) (c := c') (st := { S0 with frames := E0 :: st.frames })
      (W := fun _ => False) (J := J) (Q := Q) (es0 := es) (es := es) (ks := List.replicate es.length (.int 0))
      urmMs_huniq rfl ha rfl hfuel hlen
      (fun v hv => by rw [(List.mem_replicate.1 hv).2]; rfl)
      (by rw [List.countP_eq_zero.2 (fun v hv => by rw [(List.mem_replicate.1 hv).2]; decide)]; omega)
      (fun _ h => h.elim) (fun _ _ _ h => h)
      (fun _ _ t ⟨h1, h2, h3, m, h4⟩ => ⟨h1, h2, h3, m, by
        simp only; rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 h4).1]; exact h4⟩)
      (fun _ _ j _ ⟨h1, h2, h3, m, h4⟩ hj => ⟨h1, h2, h3, m, hset _ _ _ _ h4 (by simp [S0] at hj; omega)⟩)
      (fun _ s es' m m' ⟨h1, h2, h3, m0, h4⟩ h5 => by
        rw [h4] at h5; obtain rfl : es = es' := by injection h5 with h5; injection h5
        exact ⟨h1, h2, h3, m', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h4).1⟩)
      (fun _ _ _ _ h => h)
      (fun _ s es' m m' ⟨h1, h2, m0, h4⟩ h5 => by
        rw [h4] at h5; obtain rfl : es = es' := by injection h5 with h5; injection h5
        exact ⟨h1, h2, m', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h4).1⟩)
      ⟨rfl, rfl, rfl, n, hA⟩
      (fun i hi s es' m ⟨h1, _, _, m0, h4⟩ h5 => by
        rw [h4] at h5; obtain rfl : es = es' := by injection h5 with h5; injection h5
        exact List.getElem?_eq_getElem hi)
      (by
        intro i hi s p es' ⟨hi0, ho, hF, m0, h4⟩ _ hsa hp
        subst hi0
        rw [hsa] at h4
        have hee : es' = es := by injection h4 with h4; injection h4
        subst es'
        have he0 : es[0] = (.int k0, v0) := by rw [List.getElem?_eq_getElem hes0] at h0; injection h0
        rw [he0] at hp
        obtain ⟨s', hrun, hh', ho'⟩ := raise_blk_step (table urmMs (k + 1)) c hF rfl hp hsa hin hfit
        refine .inr ⟨s', es, "RuntimeError", "can't add a new key into hash during iteration", .nil, hrun, ?_, ?_, rfl,
          ho'.trans ho, n + 1, ?_⟩
        · rw [hh']; exact HeapUpd.refl _ _
        · rw [hh']; exact hsa
        · rw [hh']; exact hsa) with
      ⟨_, _, _, _, _, _, _, _, hJ⟩ | ⟨e, s', hrun, -, ⟨es', hsa⟩, rfl, ho, m, hm⟩
    · exact absurd hJ.1 (by omega)
    · rw [hsa] at hm
      have hee : es' = es := by injection hm with hm; injection hm
      subst es'
      have hcb := callBlockO_exc (st := S0) hrun
      refine ⟨_, hcb, ho, ?_⟩
      simpa [excFix, popFrameSt] using hsa
  obtain ⟨S2, hb, ho, hsa⟩ := hb
  exact ⟨_, table_call_error (m := UniqReceiverMut.«hash_uniq_raise») rfl rfl hb (by simp [hashIterAddError]), by simpa [excFix,
    hashIterAddError] using ho, by simpa [excFix, hashIterAddError] using hsa⟩

end SpinelSem.Specs.UniqReceiverMut
