import SpinelSem.EnumerableLemmas

/-!
# `each` が `yield` の値を使うクラスの Enumerable の補題

docs/decisions/2026-12-24-enumerable-block-value.md。`each` が `yield` の値を使いうるクラスには、ブロックの値を CRuby に合わせた本体
（`MethodDef.blkVals`）が写る。`EachYields`（`EnumerableLemmas.lean`）はブロックの値について何も言わないので、値を見て途中で抜ける
`each` には示せない。`EachYieldsNil` は、値が nil のブロックに限ってすべての要素を渡すことを述べる。

- `EachYields.nil`: `EachYields` を満たす `each` は `EachYieldsNil` も満たす
- `enum_count_nil_call`: `each` が `xs` を渡すなら、`count` は `xs.length`
-/

namespace SpinelSem

/-- **値が nil のブロックについての `each` の高階の仕様**: `EachYields` のうち、ブロック `y` の値がいつも nil のとき。 -/
def EachYieldsNil (ms : Methods) (k : Nat) (C : String) (v : Value) (xs : List Value) (c : Ctx) : Prop :=
  ∀ (y : Blk) (st : St) (J : Nat → St → Prop),
    (∀ i s (e : Env), J i s → J i { s with env := e }) → J 0 st →
    (∀ i (hi : i < xs.length) s, J i s → s.heap = st.heap →
      ∃ s', y [xs[i]] s = (.ok .nil, s') ∧ s'.env = s.env ∧ s'.heap = s.heap ∧ J (i + 1) s') →
    ∃ r s', table ms (k + 1) (blockName (methodKey C "each")) [v] { c with blk := some y } st = (.ok r, s') ∧
      s'.env = st.env ∧ s'.heap = st.heap ∧ J xs.length s'

theorem EachYields.nil {ms : Methods} {k : Nat} {C : String} {v : Value} {xs : List Value} {c : Ctx}
    (h : EachYields ms k C v xs c) : EachYieldsNil ms k C v xs c :=
  fun y st J hJ h0 hy => h y st J hJ h0 fun i hi s hs hh => ⟨.nil, hy i hi s hs hh⟩

/-- 要素から探す前の確かめ（`nanSearchE`）には `each` がないので、ブロックの本体の書き換えで変わらない。 -/
@[simp] theorem nanSearchE_mapEachBody (g : Expr → Expr) : nanSearchE.mapEachBody g = nanSearchE := rfl

/-- **`count` の一般の仕様**（引数とブロックなし、ブロックの値を nil にした本体）: `each` が `xs` を順に渡すなら、`count` は
`xs.length` を返し、状態を変えない。 -/
theorem enum_count_nil_call {ms : Methods} {k : Nat} {C : String} {fs : List (String × Value)} {xs : List Value} {c : Ctx} {st : St}
    (hf : ms.find? (methodKey C "count") = some { enumCountM C with
      body := (enumCountM C).body.mapEachBody fun b => .seq b .nil })
    (he : EachYieldsNil ms k C (.obj C fs) xs c)
    (hfit : ∀ i, i ≤ xs.length → Fits c.mode (i : Int)) :
    table ms (k + 2) (methodKey C "count") [.obj C fs] c st = (.ok (.int xs.length), st) := by
  rw [table_succ]
  simp only [invokeO, invokeDefO, hf]
  simp [enumCountM, enumMethod, MethodDef.optOk, MethodDef.withDefaults, withHomeO, catchRetO, enumFoldE, enumEachE,
    Expr.mapEachBody, defaultsPrefix, Expr.hasProcRet, Expr.hasProcRetList, outOfModelE, enumOptU]
  generalize hB : Expr.seq _ _ = B
  have key : ∃ S, denote (table ms (k+1)) B c { env := [(selfKey, Value.obj C fs)], out := st.out, heap := st.heap, frames := st.frames } = (.ok (.int xs.length), S) ∧ S.out = st.out ∧ S.heap = st.heap := by
    subst hB
    simp [rubym, denote, selfVal, evalSelf, liftE, Env.set, List.lookup, Env.lookup, selfKey, cmpA, enumR, enumU, denoteArgs_nil]
    rw [sendBlock_obj _ _ _ (by decide)]
    generalize hY : yieldBlkO _ _ _ = Y
    let E0 : Env := [("%r", Value.int 0), ("%a", Value.nil), ("%u", Value.bool true), ("self", Value.obj C fs)]
    let J : Nat → St → Prop := fun i s => s.heap = st.heap ∧ s.out = st.out ∧ ∃ E, s.frames = E :: st.frames ∧
      List.lookup "%r" E = some (.int i) ∧ List.lookup blockMarker E = none ∧
      List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧ List.lookup "%c" E = none
    have hE := he Y { env := E0, out := st.out, heap := st.heap, frames := E0 :: st.frames } J
      (fun i s e h => h) ⟨rfl, rfl, E0, rfl, by simp [E0], by simp [E0, blockMarker], by simp [E0], by simp [E0], by simp [E0]⟩ ?step
    case step =>
      intro i hi s ⟨hsh, hso, E, hsf, hr, hm, hx, hy, hc⟩ _
      subst hY
      rw [yieldBlkO_cons hsf]
      have hf1 : Fits c.mode ((i : Int) + 1) := by exact_mod_cast hfit (i+1) (by omega)
      have hm1 : List.lookup blockMarker (E.set "%x" xs[i]) = none := by
        rw [lookup_set_ne _ _ (by decide)]; exact hm
      simp [blockM, yieldArgs_one, bindParams, blockGivenM_run, hm1, rubym, enumX, enumY, cmpVar,
        Env.lookup_set_of_ne, Env.lookup_of_lookup hr, evalBinOp_add hf1]
      refine ⟨_, rfl, rfl, rfl, hsh, hso, _, rfl, ?_, ?_, ?_, ?_, ?_⟩ <;>
        simp only [restoreVars, hx, hy, hc]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_set_self]
        simp
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide),
          lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hm]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_ne _ (by decide), lookup_filter_self]
      · rw [lookup_filter_ne _ (by decide), lookup_filter_self]
      · rw [lookup_filter_self]
    obtain ⟨r, s', hcall, hse, hsh, -, hso, E, hsf, hr, -⟩ := hE
    have hcb : { c with blk := some Y } = ({ mode := c.mode, fuel := c.fuel, blk := some Y } : Ctx) := rfl
    rw [callBlockO_ok (by rw [← hcb]; exact hcall) hsf]
    simp [hr]
    exact ⟨hso, hsh⟩
  obtain ⟨S, h1, h2, h3⟩ := key
  rw [h1]; cases st; simp_all

end SpinelSem
