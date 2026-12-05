import SpinelSem.SpecSupport
import SpinelSem.FromRuby.GroupRaise
import SpinelSem.Specs.UniqReceiverMut
import SpinelSem.GroupHashLemmas

/-!
# tests/programs/group_raise.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`GroupRaise.Code.<メソッド名>`）と、
それが評価器と一致すること（`GroupRaise.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/GroupRaise.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.GroupRaise

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/group_raise.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel GroupRaise.program =
      { stdout := "can't add a new key into hash during iteration\n[\"can't add a new key into hash during iteration\", {1 => 10, 2 => 20, 0 => -1}]\n[\"can't add a new key into hash during iteration\", {5 => \"a\", 0 => -1}]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-!
### 段階101: 受け手に新しいキーを足すブロックの Hash#group_by

`hash_group_raise(h)` のブロック `{ |k, v| h[k + 100] = v; v }` は `hash_uniq_raise`（uniq_receiver_mut.rb）と同じなので、ブロックの
1回は `UniqReceiverMut.raise_blk_step` を使う。一般の仕様 `hash_group_by_blk_end`（段階98）の「ブロックが例外を起こす」側から、
1回目のブロックで止まること、`group_by` も同じ例外で止まること、Hash は元のまま（`each` の数も元に戻る）であることを示す。
-/

/-- group_raise.rb のメソッド表。 -/
def grMs : Methods := [GroupRaise.«hash_group_raise», GroupRaise.«hash_group_rescue»]

theorem grMs_hgroup : NoDef grMs "Hash#group_by&" :=
  ⟨by with_unfolding_all rfl, by with_unfolding_all rfl, by with_unfolding_all rfl⟩

/-- **`hash_group_raise` の仕様**: 先頭の組のキーが Integer `k0` で、キー `k0 + 100` がまだない Hash（番地 `a`、組 `es`）について、
`hash_group_raise(h)`（`h.group_by { |k, v| h[k + 100] = v; v }`）は、1回目のブロックで RuntimeError（each の間に新しいキーを
足した）で止まる。出力は変えず、Hash は元のまま（組も `each` の数も同じ）。前提は、組の数が繰り返しの上限より小さく、Spinel モード
では `k0 + 100` が Integer に収まること。 -/
theorem hash_group_raise_call (k a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k0 : Int) (v0 : Value)
    (c : Ctx) (st : St) (ha : hashGet st.heap a = some (es, d, n)) (h0 : es[0]? = some (.int k0, v0))
    (hin : hashLookup es (.int (k0 + 100)) = none) (hfit : Fits c.mode (k0 + 100)) (hfuel : es.length < c.fuel) :
    ∃ st', table grMs (k + 2) "hash_group_raise" [.ref "Hash" a] c st = (.error hashIterAddError, st') ∧
      st'.out = st.out ∧ st'.heap[a]? = some (.hash es d n) := by
  have hb : ∃ S2, denote (table grMs (k + 1)) GroupRaise.«hash_group_raise».body c
      { st with env := ["h"].zip [Value.ref "Hash" a] } = (.error hashIterAddError, S2) ∧ S2.out = st.out ∧
      S2.heap[a]? = some (.hash es d n) := by
    rw [GroupRaise.Code.«hash_group_raise_eq»]
    simp only [GroupRaise.Code.«hash_group_raise», RubyM.bind_run, var_run, bindO_ok]
    have hfb : enumFallback "Hash" "group_by" true = true := by decide
    simp [sendBlock, blockDispatchO, hfb, Env.lookup]
    simp only [blockM]
    let E0 : Env := [("h", .ref "Hash" a)]
    let S0 : St := ⟨E0, st.out, st.heap, st.frames⟩
    let c' : Ctx := { c with blk := some (yieldBlkO ["k", "v"] ["k", "v"]
      (UniqReceiverMut.raiseBody (table grMs (k + 1)) c)) }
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
    rcases hash_group_by_blk_end (ms := grMs) (k := k) (c := c') (st := { S0 with frames := E0 :: st.frames })
      (W := fun _ => False) (J := J) (Q := Q) (es0 := es) (es := es) (ks := List.replicate es.length (.int 0))
      grMs_hgroup rfl ha rfl hfuel hlen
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
        obtain ⟨s', hrun, hh', ho'⟩ := UniqReceiverMut.raise_blk_step (table grMs (k + 1)) c hF rfl hp hsa hin hfit
        refine .inr ⟨s', es, "RuntimeError", "can't add a new key into hash during iteration", .nil, hrun, ?_, ?_, rfl,
          ho'.trans ho, n + 1, ?_⟩
        · rw [hh']; exact HeapUpd.refl _ _
        · rw [hh']; exact hsa
        · rw [hh']; exact hsa) with
      ⟨_, _, _, _, _, _, _, _, _, _, hJ⟩ | ⟨e, s', hrun, -, ⟨es', hsa⟩, rfl, ho, m, hm⟩
    · exact absurd hJ.1 (by omega)
    · rw [hsa] at hm
      have hee : es' = es := by injection hm with hm; injection hm
      subst es'
      have hcb := callBlockO_exc (st := S0) hrun
      refine ⟨_, hcb, ho, ?_⟩
      simpa [excFix, popFrameSt] using hsa
  obtain ⟨S2, hb, ho, hsa⟩ := hb
  exact ⟨_, table_call_error (m := GroupRaise.«hash_group_raise») rfl rfl hb (by simp [hashIterAddError]), by simpa [excFix,
    hashIterAddError] using ho, by simpa [excFix, hashIterAddError] using hsa⟩

end SpinelSem.Specs.GroupRaise
