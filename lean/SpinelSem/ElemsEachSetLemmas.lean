import SpinelSem.HashLemmas
import SpinelSem.YieldProtocol

/-!
# 配列を `each` で回し、内のブロックが別の Hash に `Hash#[]=` で書き、`break` で抜ける形

docs/decisions/2026-12-10-hash-slice-cons-inner-set.md。`elems_each_push_untilN` の、内のブロックの本体が外の配列への `r << ge` でなく、
外の Hash への `g[ke] = ge` の形。ブロックはローカル変数を変えず、ヒープの番地 `ga` の Hash だけを書き換える。

- `setL es kg vg a u`: 組の列 `es` に、`kg a` から `vg a` への対応、`kg (a + 1)` から `vg (a + 1)` への対応、… と `u` 個を
  前から順に `hashInsert` で書いた組の列（同じキーが2回来れば後の値、`Hash#[]=` と同じ）
- `elems_each_hset_untilN`: `ps.each { |y| break w if cond; g[ke] = ge }` は、条件が成り立つ最初の要素の前までの対応を
  `g` の Hash に順に書き、`break` したら `w` を返す
-/

namespace SpinelSem

/-- **`a` 番目から `u` 個の対応を前から順に書いた組の列**: `es` に `kg (a + t)` から `vg (a + t)` への対応を
`t = 0, 1, …, u - 1` の順に `hashInsert` で書く。 -/
def setL (es : List (Value × Value)) (kg vg : Nat → Value) (a u : Nat) : List (Value × Value) :=
  (List.range u).foldl (fun es t => hashInsert es (kg (a + t)) (vg (a + t))) es

@[simp] theorem setL_zero (es : List (Value × Value)) (kg vg : Nat → Value) (a : Nat) : setL es kg vg a 0 = es := rfl

theorem setL_succ (es : List (Value × Value)) (kg vg : Nat → Value) (a u : Nat) :
    setL es kg vg a (u + 1) = hashInsert (setL es kg vg a u) (kg (a + u)) (vg (a + u)) := by
  simp [setL, List.range_succ, List.foldl_append]

theorem hashGet_lt_length {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (ha : hashGet h a = some (es, d, n)) : a < h.length := by
  refine Nat.lt_of_not_le (fun hc => ?_)
  simp [hashGet, List.getElem?_eq_none hc] at ha

theorem hashGet_set_same {H : Heap} {b : Nat} (hb : b < H.length) (o : List (Value × Value)) (d : Value) (n : Nat) :
    hashGet (H.set b (.hash o d n)) b = some (o, d, n) := by
  simp [hashGet, hb]

/-- 書き換えてよい番地 `W` の外の Hash は、`HeapUpd W` で変わらない。 -/
theorem HeapUpd.hashGet_of_not {W : Nat → Prop} {H H' : Heap} {b : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (hu : HeapUpd W H H') (hb : ¬ W b) (ha : hashGet H b = some (es, d, n)) : hashGet H' b = some (es, d, n) := by
  have hl := hashGet_lt_length ha
  unfold SpinelSem.hashGet at ha ⊢; rw [hu.2 b hl hb]; exact ha

/-- 番地 `ga` の Hash を、いまの中身で書き換えても、ヒープは変わらない。 -/
theorem heap_set_hashGet {H : Heap} {ga : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (h : hashGet H ga = some (es, d, n)) : H.set ga (.hash es d n) = H := by
  have hl := hashGet_lt_length h
  have hg : H[ga]? = some (.hash es d n) := by
    unfold hashGet at h
    split at h
    · rename_i es' d' n' hx; cases h; exact hx
    · cases h
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_set]
  by_cases hi : ga = i
  · subst hi
    rw [List.getElem?_eq_getElem hl] at hg
    simp [hl, Option.some.inj hg]
  · simp [hi]

/-- 内のブロックの `t` 回目の状態: 環境に `y` を束ね、番地 `ga` の Hash は `t` 個書いたあとのもの。 -/
abbrev hsetStN (y : String) (E : Env) (H : Heap) (ga : Nat) (es : List (Value × Value)) (d : Value) (kg vg : Nat → Value)
    (a t : Nat) (kv : Value) (out : List String) (frames : List Env) : St :=
  { env := E.set y kv, out := out, heap := H.set ga (.hash (setL es kg vg a t) d 0), frames := frames }

/-- **配列を `each` で回し、一般の条件で値を持つ `break` をし、外の Hash に書く**: 番地 `q` の配列 `ps`（要素は何でもよい）を
`ps.each { |y| break w if cond; g[ke] = ge }` で回すと、条件が成り立つ最初の要素（`u0` 番目）の手前までの、`kg` から `vg` への対応を、
変数 `g` が指す番地 `ga` の Hash（はじめの組の列 `es`、既定値 `d`、回している `each` はない）に前から順に書く。条件と `break` の部分
`cb`（`if cond then break w else nil`）は、`u0` より前の要素では状態を変えずに値を返し、`u0` 番目の要素では状態を変えずに `break w`
すること。キーの式 `ke` と値の式 `ge` は、`u0` より前の `t` 番目の要素で、状態を変えずに `kg (a + t)`・`vg (a + t)` を返すこと。
キーは Hash のキーにできるもの（`hashKeyOk`）。環境・出力・frames は変えない。結果の値は、回し切れば（`u0 = ps.length`）配列、
`break` したら `w`。ブロックの引数の名前 `y` は `g` でなく外の環境にない名前、`g` の Hash は回す配列と別の番地のもの。 -/
theorem elems_each_hset_untilN {y : String} (hy : y ≠ "g") {call : Callee} {c : Ctx} {H : Heap} {q ga : Nat}
    {ps : List Value} {es : List (Value × Value)} {d : Value} {E : Env} {out : List String} {frames : List Env}
    {kg vg : Nat → Value} {a u0 : Nat} {cb ke ge : RubyM Value} {w : Value}
    (hq : arrGet H q = some ps) (hga : hashGet H ga = some (es, d, 0)) (hqg : q ≠ ga)
    (hu0 : u0 ≤ ps.length)
    (hgo : ∀ t (ht : t < ps.length), t < u0 →
      ∃ v, cb c (hsetStN y E H ga es d kg vg a t ps[t] out frames) =
        (.ok v, hsetStN y E H ga es d kg vg a t ps[t] out frames))
    (hstop : ∀ (h : u0 < ps.length),
      cb c (hsetStN y E H ga es d kg vg a u0 ps[u0] out frames) =
        (.error (.brk w), hsetStN y E H ga es d kg vg a u0 ps[u0] out frames))
    (hke : ∀ t (ht : t < ps.length), t < u0 →
      ke c (hsetStN y E H ga es d kg vg a t ps[t] out frames) =
        (.ok (kg (a + t)), hsetStN y E H ga es d kg vg a t ps[t] out frames))
    (hge : ∀ t (ht : t < ps.length), t < u0 →
      ge c (hsetStN y E H ga es d kg vg a t ps[t] out frames) =
        (.ok (vg (a + t)), hsetStN y E H ga es d kg vg a t ps[t] out frames))
    (hkok : ∀ t, t < u0 → hashKeyOk (kg (a + t)) = true)
    (hg : E.lookup "g" = .ref "Hash" ga) (hkv : ∀ x ∈ E, x.1 ≠ y) (hfuel : ps.length < c.fuel) :
    ∃ v, sendBlock call (.ref "Array" q) "each" [] (blockM [y] [y] (do
        let _ ← cb
        dispatch call (← var "g") "[]=" [← ke, ← ge])) c
      { env := E, out := out, heap := H, frames := frames } =
      (.ok v, { env := E, out := out, heap := H.set ga (.hash (setL es kg vg a u0) d 0), frames := frames }) ∧
      (u0 = ps.length → v = .ref "Array" q) ∧ (u0 < ps.length → v = w) := by
  have hgal : ga < H.length := hashGet_lt_length hga
  let Su : Nat → St := fun u => { env := E, out := out, heap := H.set ga (.hash (setL es kg vg a u) d 0), frames := frames }
  let blk : List Value → St → Outcome Value := fun ws s =>
    (blockM [y] [y] (do
        let _ ← cb
        dispatch call (← var "g") "[]=" [← ke, ← ge])).run ws c s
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
    · -- Hash に書いて進む
      have hlt : u < u0 := by omega
      obtain ⟨v0, hcb⟩ := hgo u hu hlt
      left
      have hlg : (E.set y ps[u]).lookup "g" = .ref "Hash" ga := by
        rw [Env.lookup_set_of_ne _ _ (Ne.symm hy)]; exact hg
      rw [hcb]
      simp only [bindO_ok, var_run, hlg]
      rw [hke u hu hlt]
      simp only [bindO_ok]
      rw [hge u hu hlt]
      have : PlainKeyArg [kg (a + u), vg (a + u)] := .of_ok (hkok u hlt) _
      simp only [bindO_ok, dispatch_hash]
      rw [hash_set (st := hsetStN y E H ga es d kg vg a u ps[u] out frames)
        (hashGet_set_same (by simpa using hgal) _ _ _) (hkok u hlt)]
      simp only [handleO, excO, St.setHeap, List.set_set]
      refine ⟨_, _, rfl, by omega, ?_⟩
      simp [hrest, Su, setL_succ]
  have h00 : Su 0 = { env := E, out := out, heap := H, frames := frames } := by
    simp [Su, heap_set_hashGet hga]
  have hh : ∀ i s, I i s → arrGet s.heap q = some ps := fun i s ⟨_, hs⟩ => by
    subst hs; simp only [Su]; rw [arrGet_set_ne (Ne.symm hqg)]; exact hq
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
