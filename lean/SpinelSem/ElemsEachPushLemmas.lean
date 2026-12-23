import SpinelSem.ArrFindLemmas
import SpinelSem.BuiltinLemmas

/-!
# 配列を `each` で回し、内のブロックが外の配列に積み、`break` で抜ける形

docs/decisions/2026-12-10-cons-break-push.md。`elems_each_add_untilN` の、内のブロックの本体が足し算（`t += ge`）でなく、
外の配列への `r << ge` の形。ブロックはローカル変数を変えず、ヒープの番地 `ra` の配列だけを書き換える。

- `pushL g a u`: `g a`, `g (a + 1)`, …, `g (a + u - 1)` を並べた列
- `elems_each_push_untilN`: `ps.each { |y| break w if cond; r << ge }` は、条件が成り立つ最初の要素の前までの `ge` の値を
  `r` の配列に順に積み、`break` したら `w` を返す
-/

namespace SpinelSem

/-- **`a` 番目から `u` 個を並べた列**: `g a`, `g (a + 1)`, …, `g (a + u - 1)`。 -/
def pushL (g : Nat → Value) (a u : Nat) : List Value := (List.range u).map fun t => g (a + t)

@[simp] theorem pushL_zero (g : Nat → Value) (a : Nat) : pushL g a 0 = [] := rfl

theorem pushL_succ (g : Nat → Value) (a u : Nat) : pushL g a (u + 1) = pushL g a u ++ [g (a + u)] := by
  simp [pushL, List.range_succ]

/-- 番地 `ra` の配列を、いまの中身で書き換えても、ヒープは変わらない。 -/
theorem heap_set_arrGet {H : Heap} {ra : Nat} {rs : List Value} (h : arrGet H ra = some rs) :
    H.set ra (.arr rs) = H := by
  have hl := arrGet_lt h
  have hg : H[ra]? = some (.arr rs) := by
    unfold arrGet at h
    split at h
    · rename_i xs hx; cases h; exact hx
    · cases h
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  by_cases hi : ra = i
  · subst hi
    rw [List.getElem?_eq_getElem hl] at hg
    simp [hl, Option.some.inj hg]
  · simp [hi]

/-- 内のブロックの `t` 回目の状態: 環境に `y` を束ね、番地 `ra` の配列は `t` 個積んだあとのもの。 -/
abbrev pushStN (y : String) (E : Env) (H : Heap) (ra : Nat) (rs : List Value) (g : Nat → Value) (a t : Nat) (kv : Value)
    (out : List String) (frames : List Env) : St :=
  { env := E.set y kv, out := out, heap := H.set ra (.arr (rs ++ pushL g a t)), frames := frames }

/-- **配列を `each` で回し、一般の条件で値を持つ `break` をし、外の配列に積む**: 番地 `q` の配列 `ps`（要素は何でもよい）を
`ps.each { |y| break w if cond; r << ge }` で回すと、条件が成り立つ最初の要素（`u0` 番目）の手前までの `g` を、変数 `r` が指す
番地 `ra` の配列（はじめの中身 `rs`）の後ろに順に積む。条件と `break` の部分 `cb`（`if cond then break w else nil`）は、`u0` より前の
要素では状態を変えずに値を返し、`u0` 番目の要素では状態を変えずに `break w` すること。積む式 `ge` は、`u0` より前の `t` 番目の要素で、
状態を変えずに `g (a + t)` を返すこと。環境・出力・frames は変えない。結果の値は、回し切れば（`u0 = ps.length`）配列、`break` したら `w`。
ブロックの引数の名前 `y` は `r` でなく外の環境にない名前、`r` の配列は回す配列と別の番地のもの。 -/
theorem elems_each_push_untilN {y : String} (hy : y ≠ "r") {call : Callee} {c : Ctx} {H : Heap} {q ra : Nat}
    {ps rs : List Value} {E : Env} {out : List String} {frames : List Env} {g : Nat → Value} {a u0 : Nat}
    {cb ge : RubyM Value} {w : Value}
    (hq : arrGet H q = some ps) (hra : arrGet H ra = some rs) (hqr : q ≠ ra)
    (hu0 : u0 ≤ ps.length)
    (hgo : ∀ t (ht : t < ps.length), t < u0 →
      ∃ v, cb c (pushStN y E H ra rs g a t ps[t] out frames) = (.ok v, pushStN y E H ra rs g a t ps[t] out frames))
    (hstop : ∀ (h : u0 < ps.length),
      cb c (pushStN y E H ra rs g a u0 ps[u0] out frames) =
        (.error (.brk w), pushStN y E H ra rs g a u0 ps[u0] out frames))
    (hge : ∀ t (ht : t < ps.length), t < u0 →
      ge c (pushStN y E H ra rs g a t ps[t] out frames) = (.ok (g (a + t)), pushStN y E H ra rs g a t ps[t] out frames))
    (hr : E.lookup "r" = .ref "Array" ra) (hkv : ∀ x ∈ E, x.1 ≠ y) (hfuel : ps.length < c.fuel) :
    ∃ v, sendBlock call (.ref "Array" q) "each" [] (blockM [y] [y] (do
        let _ ← cb
        dispatch call (← var "r") "<<" [← ge])) c
      { env := E, out := out, heap := H, frames := frames } =
      (.ok v, { env := E, out := out, heap := H.set ra (.arr (rs ++ pushL g a u0)), frames := frames }) ∧
      (u0 = ps.length → v = .ref "Array" q) ∧ (u0 < ps.length → v = w) := by
  have hral : ra < H.length := arrGet_lt hra
  let Su : Nat → St := fun u => { env := E, out := out, heap := H.set ra (.arr (rs ++ pushL g a u)), frames := frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [y] [y] (do
        let _ ← cb
        dispatch call (← var "r") "<<" [← ge])).run ws c s
  have hkvl : List.lookup y E = none := by
    rw [List.lookup_eq_none_iff]
    intro z hz
    simpa using fun h => hkv z hz h.symm
  have hrest : ∀ v, restoreVars E [y] (E.set y v) = E := fun v => restore_set_of_none hkvl
  let I : Nat → St → Prop := fun u s => u ≤ u0 ∧ s = Su u
  let Q : Error → St → Prop := fun e s => e = .brk w ∧ s = Su u0 ∧ u0 < ps.length
  have hstep : ∀ u (hu : u < ps.length) s, I u s →
      (∃ v s', blk [ps[u]] s = (.ok v, s') ∧ I (u + 1) s') ∨ (∃ e s', blk [ps[u]] s = (.error e, s') ∧ Q e s') := by
    intro u hu s ⟨hu0', hs⟩
    subst hs
    simp only [blk, Block.run, blockM, blockO, List.length_singleton, Nat.le_refl, and_self, true_or, ↓reduceIte,
      bindParams, List.headD_cons, RubyM.bind_run, Su]
    by_cases hbr : u = u0
    · -- 条件に当たる要素: break で内の each を抜ける
      subst hbr
      right
      rw [hstop hu]
      simp only [bindO_error, handleO_brk, excO_error]
      refine ⟨_, _, rfl, rfl, ?_, hu⟩
      simp [excFix, hrest, Su]
    · -- 積んで進む
      have hlt : u < u0 := by omega
      obtain ⟨v0, hcb⟩ := hgo u hu hlt
      left
      have hlr : (E.set y ps[u]).lookup "r" = .ref "Array" ra := by
        rw [Env.lookup_set_of_ne _ _ (Ne.symm hy)]; exact hr
      rw [hcb]
      simp only [bindO_ok, var_run, hlr]
      rw [hge u hu hlt]
      simp only [bindO_ok, dispatch_array]
      rw [arr_shovel_run rfl (arrGet_set_self (by simpa using hral) _)]
      simp only [handleO, excO, St.setHeap, List.set_set]
      refine ⟨_, _, rfl, by omega, ?_⟩
      simp [hrest, Su, pushL_succ]
  have h00 : Su 0 = { env := E, out := out, heap := H, frames := frames } := by
    simp [Su, heap_set_arrGet hra]
  have hh : ∀ i s, I i s → arrGet s.heap q = some ps := fun i s ⟨_, hs⟩ => by
    subst hs; simp only [Su]; rw [arrGet_set_ne (Ne.symm hqr)]; exact hq
  rcases each_arr_stops (mode := c.mode) (blk := blk) (ys := ps) (bound := c.fuel) (st := Su 0) I Q
      hh hstep hfuel ⟨Nat.zero_le _, rfl⟩ with ⟨s', h, hlen, hs'⟩ | ⟨e, s', h, he, hs'⟩
  · have : u0 = ps.length := by omega
    refine ⟨.ref "Array" q, ?_, fun _ => rfl, fun h => absurd h (by omega)⟩
    rw [sendBlock_array, ← h00]
    refine h.trans ?_
    rw [hs', this]
  · obtain ⟨hs', hlt⟩ := hs'
    subst he
    refine ⟨w, ?_, fun h => absurd h (by omega), fun _ => rfl⟩
    rw [sendBlock_array, ← h00]
    refine h.trans ?_
    rw [hs']
    rfl

end SpinelSem
