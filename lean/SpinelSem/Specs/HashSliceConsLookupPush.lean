import SpinelSem.SpecSupport
import SpinelSem.FromRuby.HashSliceConsLookupPush
import SpinelSem.ElemsEachPushLemmas
import SpinelSem.HashSliceConsWiRevLemmas
import SpinelSem.ExcLemmas

/-!
# tests/programs/hash_slice_cons_lookup_push.rb の定理

`bin/spinelean add` が作ったひな形。ファイル全体の出力の定理（`program_output`）は、
意味論の評価器を決めた fuel で `decide +kernel` で計算して証明する。

メソッドの仕様は「メソッドの仕様（ここから下は手で書き足す）」の見出しの下に書き足す。Ruby のメソッドを読める Lean のコードにしたもの（`HashSliceConsLookupPush.Code.<メソッド名>`）と、
それが評価器と一致すること（`HashSliceConsLookupPush.Code.<メソッド名>_eq`）は `lean/SpinelSem/FromRuby/HashSliceConsLookupPush.lean` にある。
書き方は docs/spinelean-spec-guide.md、例は `lean/SpinelSem/Specs/Fib.lean`（fib）や `lean/SpinelSem/Specs/ShowTable.lean`。
仕様の証明に使う補題のファイルは、2行目の import の下に足してよい。
見出しより上は `bin/spinelean specs` が Ruby のファイルと一致するか確かめ、`bin/spinelean specs --update` が作り直す。
-/

namespace SpinelSem.Specs.HashSliceConsLookupPush

open SpinelSem SpinelSem.FromRuby

/-- **tests/programs/hash_slice_cons_lookup_push.rb 全体の出力**（CRuby モードと Spinel モードで同じ） -/
theorem program_output (m : IntMode) :
    ∃ N, ∀ fuel, N ≤ fuel → runProgram m fuel HashSliceConsLookupPush.program =
      { stdout := "[2, 5, 6, 7, 1]\n[2, 4]\n[]\n[1, 20, 4]\n[2, 5, 5, 6, 7, 7]\n[]\n[]\n[1, 20, 20]\n", error := none } := by
  cases m
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)
  · exact program_output_of_run (F := 100) (by decide +kernel) (by simp)

/-! ## メソッドの仕様（ここから下は手で書き足す） -/

/-- hash_slice_cons_lookup_push.rb のメソッド表。 -/
def hlMs : Methods := [HashSliceConsLookupPush.«hash_slice_lookup_push», HashSliceConsLookupPush.«hash_cons_lookup_push»]

theorem hlMs_nodef (f : String) (hf : f ∈ ["Hash#each_slice&", "Hash#each_cons&"]) : NoDef hlMs f := by
  simp -implicitDefEqProofs only [List.mem_cons, List.mem_nil_iff, or_false] at hf
  rcases hf with rfl | rfl <;> refine ⟨?_, ?_, ?_⟩ <;> with_unfolding_all rfl

/-!
### Hash の区切り・窓ごとに、受け手の Hash を引いた値を積み、値が負の組ではそのキーを積む

どちらのメソッドも、区切り・窓 `w` を `w.each { |kv| break kv[0] if h[kv[0]] < 0; r << h[kv[0]] }` で回し、`break` した値（整数）なら
`r` に積む。内のブロックは、回している最中の受け手の Hash `h` を読む。外は `hash_each_slice_stopsETH`・`hash_each_cons_stopsETH` で、
区切り・窓を渡すときに Hash の組と既定値が変わっていないこと（`HashHas`。動いている `each` の数だけは変わっている）を受け取る。
キーが重ならないので、`h[キー]` はその組の値になる（`lookup_nodup`）。
-/

/-- **`a` 番目から `len` 個の組のうち、引いた値を積む組の数**: 前から値 `vf` が 0 以上で続く組の数。 -/
def leadNonnegV (vf : Nat → Int) (a len : Nat) : Nat :=
  leadCount (fun x => decide (0 ≤ vf x)) a len

/-- **`a` 番目から `len` 個の組で積むもの**: 前から値が 0 以上で続く組の値と、その次の組（あれば値は負）のキー。 -/
def winPushVK (kf vf : Nat → Int) (a len : Nat) : List Value :=
  pushL (fun x => .int (vf x)) a (leadNonnegV vf a len) ++
    if leadNonnegV vf a len < len then [.int (kf (a + leadNonnegV vf a len))] else []

/-- **`S` 個の区切り（`j` 番目の区切りは `j * K` 番目から `min K (L - j * K)` 個）で積むものを、前の区切りから順につないだもの**。 -/
def slicePushVK (kf vf : Nat → Int) (L K S : Nat) : List Value :=
  ((List.range S).map fun j => winPushVK kf vf (j * K) (min K (L - j * K))).flatten

/-- **`S` 個の窓（`j` 番目の窓は `j` 番目から `K` 個）で積むものを、前の窓から順につないだもの**。 -/
def consPushVK (kf vf : Nat → Int) (K S : Nat) : List Value :=
  ((List.range S).map fun j => winPushVK kf vf j K).flatten

theorem slicePushVK_succ (kf vf : Nat → Int) (L K S : Nat) :
    slicePushVK kf vf L K (S + 1) = slicePushVK kf vf L K S ++ winPushVK kf vf (S * K) (min K (L - S * K)) := by
  simp [slicePushVK, List.range_succ]

theorem consPushVK_succ (kf vf : Nat → Int) (K S : Nat) :
    consPushVK kf vf K (S + 1) = consPushVK kf vf K S ++ winPushVK kf vf S K := by
  simp [consPushVK, List.range_succ]

/-- キーが重ならない組の列では、`j` 番目のキーで引くと `j` 番目の値。 -/
theorem lookup_nodup {es : List (Value × Value)} (hnd : (es.map Prod.fst).Nodup) (j : Nat) (hj : j < es.length) :
    es.lookup es[j].1 = some es[j].2 := by
  induction es generalizing j with
  | nil => simp at hj
  | cons e es ih =>
    simp -implicitDefEqProofs only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    cases j with
    | zero => simp [List.lookup]
    | succ j =>
      have hj' : j < es.length := by simpa using hj
      have hne : (es[j].1 == e.1) = false := by
        rw [beq_eq_false_iff_ne]
        intro h
        exact hnd.1 ⟨es[j], List.getElem_mem hj', h⟩
      simp -implicitDefEqProofs only [List.getElem_cons_succ, List.lookup, hne]
      exact ih hnd.2 j hj'

theorem hashGet_set_ne' {H : Heap} {ra ha : Nat} (o : HeapObj) (hne : ra ≠ ha) : hashGet (H.set ra o) ha = hashGet H ha := by
  simp [hashGet, List.getElem?_set_ne hne]

theorem restore_wx_set {E : Env} (hw : List.lookup "w" E = none) (hx : List.lookup "x" E = none) (a b : Value) :
    restoreVars E ["w", "x"] ((E.set "w" a).set "x" b) = E := by
  have hw' := List.lookup_eq_none_iff.1 hw
  have hx' := List.lookup_eq_none_iff.1 hx
  simp -implicitDefEqProofs only [restoreVars, hw, hx, Env.set, List.filter_cons, List.filter_filter]
  simp
  intro a' b' hab
  have h1 := hw' _ hab
  have h2 := hx' _ hab
  simp at h1 h2
  exact ⟨fun h => h2 h.symm, fun h => h1 h.symm, fun h => h2 h.symm, fun h => h1 h.symm⟩

/-- **外のブロックの1回分**: 外の環境 `E0`（`r` が番地 `ra` の配列、`h` が番地 `ha` の Hash を指し、`w`・`x`・`kv` を持たない）に
区切り・窓の配列（番地 `q`、`t` 番目は、`r` の配列と別の番地の、整数の組 `[kf (a + t), vf (a + t)]` の配列）を `w` として束ねて
ブロックの本体を走らせると、`r` の配列の後ろに `winPushVK kf vf a ps.length` を積む。Hash の組 `es` をキー `kf (a + t)` で引くと
`vf (a + t)` であること（`hlk`）を使う。環境は `w`・`x` を戻せば `E0` に戻り、出力と frames は変えない。 -/
theorem win_lookup_push {call : Callee} {c : Ctx} {E0 : Env} {F : List Env} {out : List String} {H : Heap} {ra q ha : Nat}
    {rs ps : List Value} {es : List (Value × Value)} {d : Value} {m0 : Nat} {kf vf : Nat → Int} {a : Nat}
    (hq : arrGet H q = some ps)
    (hps : ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧ p ≠ ra ∧
      arrGet H p = some [.int (kf (a + t)), .int (vf (a + t))])
    (hlk : ∀ t (_ht : t < ps.length), es.lookup (.int (kf (a + t))) = some (.int (vf (a + t))))
    (hha : hashGet H ha = some (es, d, m0)) (hhr : ha ≠ ra)
    (hra : arrGet H ra = some rs) (hqr : q ≠ ra) (hr : E0.lookup "r" = .ref "Array" ra) (hh : E0.lookup "h" = .ref "Hash" ha)
    (hw : List.lookup "w" E0 = none) (hx : List.lookup "x" E0 = none) (hy : ∀ x ∈ E0, x.1 ≠ "kv")
    (hfuel : ps.length < c.fuel) :
    ∃ v Ef, (do
      let _ ← assign "x" (← sendBlock call (← var "w") "each" [] (blockM ["kv"] ["kv"] (do
        let _ ← if (← binop .lt (← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]) (← lit 0)).truthy then (do
            breakM (← dispatch call (← var "kv") "[]" [← lit 0])
          ) else (do
            pure .nil
          )
        dispatch call (← var "r") "<<" [← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]]
      )))
      if (← isAM "Integer" (← var "x")).truthy then
        dispatch call (← var "r") "<<" [← var "x"]
      else
        pure .nil : RubyM Value) c { env := E0.set "w" (.ref "Array" q), out := out, heap := H, frames := F } =
      (.ok v, { env := Ef, out := out, heap := H.set ra (.arr (rs ++ winPushVK kf vf a ps.length)), frames := F }) ∧
      restoreVars E0 ["w", "x"] Ef = E0 := by
  obtain ⟨Ex, hEx⟩ : ∃ Ex, E0.set "w" (.ref "Array" q) = Ex := ⟨_, rfl⟩
  rw [hEx]
  have hlw : Ex.lookup "w" = .ref "Array" q := by rw [← hEx]; exact Env.lookup_set_self _ _ _
  have hlr : Ex.lookup "r" = .ref "Array" ra := by rw [← hEx, Env.lookup_set_of_ne _ _ (by decide)]; exact hr
  have hlh : Ex.lookup "h" = .ref "Hash" ha := by rw [← hEx, Env.lookup_set_of_ne _ _ (by decide)]; exact hh
  have hEy : ∀ x ∈ Ex, x.1 ≠ "kv" := by
    intro z hz
    rw [← hEx] at hz
    simp -implicitDefEqProofs only [Env.set, List.mem_cons, List.mem_filter] at hz
    rcases hz with rfl | ⟨hz, -⟩
    · simp
    · exact hy z hz
  have hral : ra < H.length := arrGet_lt hra
  simp -implicitDefEqProofs only [RubyM.bind_run, var_run, hlw, bindO_ok]
  let g' : Nat → Value := fun x => .int (vf x)
  let u0 := leadNonnegV vf a ps.length
  obtain ⟨hlead, hnext⟩ := leadCount_spec (fun x => decide (0 ≤ vf x)) a ps.length
  have hu0 : u0 ≤ ps.length := leadCount_le _ _ _
  let cbN : RubyM Value := do
    if (← binop .lt (← dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]) (← lit 0)).truthy
    then breakM (← dispatch call (← var "kv") "[]" [← lit 0]) else pure .nil
  let geN : RubyM Value := do dispatch call (← var "h") "[]" [← dispatch call (← var "kv") "[]" [← lit 0]]
  have hget : ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧
      arrGet (H.set ra (.arr (rs ++ pushL g' a t))) p = some [.int (kf (a + t)), .int (vf (a + t))] := by
    intro t ht
    obtain ⟨p, hpt, hpr, hpg⟩ := hps t ht
    exact ⟨p, hpt, by rw [arrGet_set_ne (Ne.symm hpr)]; exact hpg⟩
  -- 積みかけの状態でも Hash は変わらない。`h[kf (a + t)]` は `vf (a + t)`
  have hlook : ∀ t (ht : t < ps.length) (st : St), st.heap = H.set ra (.arr (rs ++ pushL g' a t)) →
      dispatch call (.ref "Hash" ha) "[]" [.int (kf (a + t))] c st = (.ok (.int (vf (a + t))), st) := by
    intro t ht st hst
    have hg : hashGet st.heap ha = some (es, d, m0) := by rw [hst, hashGet_set_ne' _ (Ne.symm hhr)]; exact hha
    rw [dispatch_hash, hash_get hg (by rfl), hashLookup_int, hlk t ht]
    rfl
  have heval : ∀ t (ht : t < ps.length),
      cbN c (pushStN "kv" Ex H ra rs g' a t ps[t] out F) =
      if vf (a + t) < 0 then (.error (.brk (.int (kf (a + t)))), pushStN "kv" Ex H ra rs g' a t ps[t] out F)
      else (.ok .nil, pushStN "kv" Ex H ra rs g' a t ps[t] out F) := by
    intro t ht
    obtain ⟨p, hpt, hpg⟩ := hget t ht
    have hkp : (Ex.set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p := Env.lookup_set_self _ _ _
    have hhp : (Ex.set "kv" (.ref "Array" p)).lookup "h" = .ref "Hash" ha := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlh
    simp -implicitDefEqProofs only [cbN, pushStN, hpt, RubyM.bind_run, var_run, hkp, hhp, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
    rw [arr_index_run (by rfl) hpg, arrIndex_pair_zero]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [hlook t ht _ rfl]
    simp -implicitDefEqProofs only [bindO_ok]
    rw [binop_run _ _ _ (by intro _ _ h; cases h), evalBinOp_lt]
    simp -implicitDefEqProofs only [liftE, bindO_ok]
    by_cases hg : vf (a + t) < 0
    · simp -implicitDefEqProofs only [hg, decide_true, Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hkp, bindO_ok,
        lit_run (fits_zero' c.mode), dispatch_array]
      rw [arr_index_run (by rfl) hpg, arrIndex_pair_zero]
      simp [breakM_run]
    · simp [hg, Value.truthy]
  have hge : ∀ t (ht : t < ps.length), t < u0 →
      geN c (pushStN "kv" Ex H ra rs g' a t ps[t] out F) = (.ok (g' (a + t)), pushStN "kv" Ex H ra rs g' a t ps[t] out F) := by
    intro t ht _
    obtain ⟨p, hpt, hpg⟩ := hget t ht
    have hkp : (Ex.set "kv" (.ref "Array" p)).lookup "kv" = .ref "Array" p := Env.lookup_set_self _ _ _
    have hhp : (Ex.set "kv" (.ref "Array" p)).lookup "h" = .ref "Hash" ha := by
      rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlh
    simp -implicitDefEqProofs only [geN, pushStN, hpt, RubyM.bind_run, var_run, hkp, hhp, bindO_ok, lit_run (fits_zero' c.mode), dispatch_array]
    rw [arr_index_run (by rfl) hpg, arrIndex_pair_zero]
    simp -implicitDefEqProofs only [bindO_ok]
    exact hlook t ht _ rfl
  obtain ⟨vin, hin, hvA, hvK⟩ := elems_each_push_untilN (y := "kv") (by decide) (call := call) (c := c) (H := H)
    (out := out) (frames := F) (E := Ex) (rs := rs) (g := g') (a := a) (u0 := u0) (cb := cbN) (ge := geN)
    (w := .int (kf (a + u0))) hq hra hqr hu0
    (fun t ht hlt => ⟨.nil, by
      rw [heval t ht]
      have := hlead t hlt
      simp -implicitDefEqProofs only [decide_eq_true_eq] at this
      simp [show ¬ vf (a + t) < 0 by omega]⟩)
    (fun h => by
      rw [heval _ h]
      have := hnext h
      simp -implicitDefEqProofs only [decide_eq_false_iff_not, Int.not_le] at this
      simp [u0, leadNonnegV, this])
    hge hlr hEy hfuel
  simp -implicitDefEqProofs only [cbN, geN, bind_assoc, RubyM.ite_bind, blockM] at hin
  simp -implicitDefEqProofs only [bind_assoc, blockM]
  rw [hin]
  simp -implicitDefEqProofs only [bindO_ok, assign_run, isAM_run, Env.lookup_set_self]
  have hrx : (Ex.set "x" vin).lookup "r" = .ref "Array" ra := by
    rw [Env.lookup_set_of_ne _ _ (by decide)]; exact hlr
  by_cases hbr : u0 < ps.length
  · have hvin := hvK hbr
    subst hvin
    have hx' : isAVH (H.set ra (.arr (rs ++ pushL g' a u0))) (.int (kf (a + u0))) "Integer" = true := rfl
    simp -implicitDefEqProofs only [hx', Value.truthy, ↓reduceIte, RubyM.bind_run, var_run, hrx, bindO_ok, Env.lookup_set_self, dispatch_array]
    rw [arr_shovel_run rfl (arrGet_set_self (by simpa using hral) _)]
    have hwp : winPushVK kf vf a ps.length = pushL g' a u0 ++ [.int (kf (a + u0))] := by
      simp -implicitDefEqProofs only [winPushVK, show leadNonnegV vf a ps.length = u0 from rfl, hbr, ↓reduceIte]; rfl
    simp -implicitDefEqProofs only [St.setHeap, List.set_set, hwp, List.append_assoc]
    refine ⟨_, _, rfl, ?_⟩
    rw [← hEx]; exact restore_wx_set hw hx _ _
  · have hvin := hvA (by omega)
    subst hvin
    have hx' : isAVH (H.set ra (.arr (rs ++ pushL g' a u0))) (.ref "Array" q) "Integer" = false := rfl
    simp -implicitDefEqProofs only [hx', Value.truthy, Bool.false_eq_true, ↓reduceIte, RubyM.pure_run]
    have hwp : winPushVK kf vf a ps.length = pushL g' a u0 := by
      simp -implicitDefEqProofs only [winPushVK, show leadNonnegV vf a ps.length = u0 from rfl, hbr, ↓reduceIte, List.append_nil]; rfl
    rw [hwp]
    refine ⟨_, _, rfl, ?_⟩
    rw [← hEx]; exact restore_wx_set hw hx _ _

/-- 区切り・窓の組の配列の関係（`assocR`）から、`win_lookup_push` の前提の形を取り出す。組の配列は番地 `L0` 以上なので、
`L0` より前の番地 `ra` とは別。キーが重ならなければ、組のキーで Hash を引くと組の値。 -/
theorem assocR_kv {es : List (Value × Value)} {L0 ra j : Nat} {H : Heap} {v : Value} {kf vf : Nat → Int}
    (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j)) (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j))
    (hnd : (es.map Prod.fst).Nodup) (hra : ra < L0) (hr : assocR es L0 j H v) :
    (∃ p, v = .ref "Array" p ∧ p ≠ ra ∧ arrGet H p = some [.int (kf j), .int (vf j)]) ∧
      es.lookup (.int (kf j)) = some (.int (vf j)) := by
  obtain ⟨p, kv, he, hpv, hpL, hpg⟩ := hr
  have hjt : j < es.length := (List.getElem?_eq_some_iff.1 he).1
  have hkv : kv = es[j] := by
    rw [List.getElem?_eq_getElem hjt] at he
    exact (Option.some.inj he).symm
  subst hkv
  refine ⟨⟨p, hpv, by omega, by rw [hpg, hkey _ hjt, hv _ hjt]⟩, ?_⟩
  rw [← hkey _ hjt, ← hv _ hjt]
  exact lookup_nodup hnd j hjt

theorem hashGet_lt' {h : Heap} {a : Nat} {es : List (Value × Value)} {d : Value} {n : Nat}
    (ha : hashGet h a = some (es, d, n)) : a < h.length := by
  refine Nat.lt_of_not_le (fun hc => ?_)
  simp [hashGet, List.getElem?_eq_none hc] at ha

/-- **`hash_slice_lookup_push` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_slice_lookup_push(h, k)` は新しい配列を返し、その中身は、組を `k` 個ずつに区切った `sliceLen L k` 個の区切りのそれぞれで、
前から値が 0 以上で続く組の値（ブロックの中で受け手の Hash を引いたもの）と、そのあとに値が負の組があればそのキーを積んだもの
（`winPushVK`）を、前の区切りから順につないだもの（`slicePushVK`）。出力は変えない。前提は、キーが重ならないこと（`hnd`）、
`0 < k < 2^62`（`each_slice` の引数の範囲）と、`L` が繰り返しの上限より小さいこと。 -/
theorem hash_slice_lookup_push_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hnd : (es.map Prod.fst).Nodup)
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ r st', table hlMs (kk + 8) "hash_slice_lookup_push" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Array" r), st') ∧
      arrGet st'.heap r = some (slicePushVK kf vf es.length k.toNat (sliceLen es.length k.toNat)) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  obtain ⟨S, hSd⟩ : ∃ S, sliceLen L K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : ha < st.heap.length := hashGet_lt' hh
  have hb : ∃ ra S2, denote (table hlMs (kk + 7)) HashSliceConsLookupPush.«hash_slice_lookup_push».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Array" ra), S2) ∧ arrGet S2.heap ra = some (slicePushVK kf vf L K S) ∧ S2.out = st.out := by
    rw [HashSliceConsLookupPush.Code.«hash_slice_lookup_push_eq»]
    simp -implicitDefEqProofs only [HashSliceConsLookupPush.Code.«hash_slice_lookup_push», RubyM.bind_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    let ra := st.heap.length
    let H4 : Heap := st.heap ++ [.arr []]
    let E0 : Env := [("r", Value.ref "Array" ra), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
    have hE0 : Env.set [("h", Value.ref "Hash" ha), ("k", Value.int K)] "r" (.ref "Array" ra) = E0 := by
      simp [E0, Env.set]
    simp -implicitDefEqProofs only [bindO_ok, assign_run, arrLit, allocO]
    erw [hE0]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [var_run, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_slice") = "Hash#each_slice" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    have hra0 : arrGet H4 ra = some (slicePushVK kf vf L K 0) := by simp [H4, ra, arrGet, slicePushVK]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ arrGet s.heap ra = some (slicePushVK kf vf L K i)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_slice_stopsETH (W := (· = ra)) (k := kk + 4) (a := ha) (h := H4)
      (hlMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) (by simp -implicitDefEqProofs only [ra]; omega)
      (fun j hj => by simp -implicitDefEqProofs only [H4, ra, List.length_append, List.length_singleton] at hj ⊢; omega)
      (hashGet_append_left hh)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h)
      (fun i s t h hT => ⟨h.1, h.2.1, HeapUpd.arrGet hT (by simp -implicitDefEqProofs only [ra]; omega) h.2.2⟩)
      (fun _ _ _ h _ _ => h) ⟨rfl, rfl, hra0⟩
      (by
        intro i hil s v ⟨ho, hfr, hrs⟩ _ ⟨hR, m0, hhs⟩
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        rw [hL] at hpl
        have hqr : q ≠ ra := by simp -implicitDefEqProofs only [H4, List.length_append, List.length_singleton] at hqL; omega
        have hps : ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧ p ≠ ra ∧
            arrGet s.heap p = some [.int (kf (i * K + t)), .int (vf (i * K + t))] :=
          fun t ht => (assocR_kv hkey hv hnd (by simp [H4, ra]) (hp t ht)).1
        have hlk : ∀ t (ht : t < ps.length), es.lookup (.int (kf (i * K + t))) = some (.int (vf (i * K + t))) :=
          fun t ht => (assocR_kv (ra := ra) hkey hv hnd (by simp [H4, ra]) (hp t ht)).2
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp -implicitDefEqProofs only [hbind]
        obtain ⟨v1, Ef, hw1, hrest⟩ := win_lookup_push (call := table hlMs (kk + 7)) (c := c) (E0 := E0) (F := st.frames)
          (out := s.out) (a := i * K) hqg hps hlk hhs (by simp -implicitDefEqProofs only [ra]; omega) hrs hqr (by simp [E0, Env.lookup, List.lookup])
          (by simp [E0, Env.lookup, List.lookup]) (by simp [E0, List.lookup])
          (by simp [E0, List.lookup]) (by simp [E0]) (by rw [hpl]; omega)
        erw [hw1]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ra)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w", "x"] Ef :: st.frames = E0 :: st.frames
          rw [hrest]
        · rw [arrGet_set_self (arrGet_lt hrs), slicePushVK_succ, hpl])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hrs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ra, { s' with env := E0, frames := st.frames }, ?_, hrs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ra, S2, hb, hra, ho⟩ := hb
  exact ⟨ra, _, table_call (m := HashSliceConsLookupPush.«hash_slice_lookup_push») rfl rfl hb, hra, ho⟩

/-- **`hash_cons_lookup_push` の仕様**: 番地 `ha` の Hash（組の列 `es`、`L = es.length`）のキーが整数 `kf j`、値が整数 `vf j` のとき、
`hash_cons_lookup_push(h, k)` は新しい配列を返し、その中身は、`L + 1 - k` 個の窓（`j` 番目から `k` 個の組）のそれぞれで積んだもの
（`winPushVK`）を、前の窓から順につないだもの（`consPushVK`）。出力は変えない。前提は、キーが重ならないこと（`hnd`）、
`0 < k < 2^62`（`each_cons` の引数の範囲）と、`L` が繰り返しの上限より小さいこと。 -/
theorem hash_cons_lookup_push_call (kk ha : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Int) (c : Ctx)
    (st : St) (kf vf : Nat → Int)
    (hh : hashGet st.heap ha = some (es, d, n)) (hkey : ∀ j (hj : j < es.length), es[j].1 = .int (kf j))
    (hv : ∀ j (hj : j < es.length), es[j].2 = .int (vf j)) (hnd : (es.map Prod.fst).Nodup)
    (hk : 0 < k) (hk' : k < 2 ^ 62) (hfuel : es.length < c.fuel) :
    ∃ r st', table hlMs (kk + 8) "hash_cons_lookup_push" [.ref "Hash" ha, .int k] c st =
      (.ok (.ref "Array" r), st') ∧
      arrGet st'.heap r = some (consPushVK kf vf k.toNat (es.length + 1 - k.toNat)) ∧
      st'.out = st.out := by
  obtain ⟨K, rfl⟩ : ∃ K : Nat, k = (K : Int) := ⟨k.toNat, by omega⟩
  have hK : 0 < K := by omega
  have hK' : K < 2 ^ 62 := by omega
  simp -implicitDefEqProofs only [Int.toNat_natCast]
  obtain ⟨L, hL⟩ : ∃ L, es.length = L := ⟨_, rfl⟩
  rw [hL] at hfuel ⊢
  obtain ⟨S, hSd⟩ : ∃ S, L + 1 - K = S := ⟨_, rfl⟩
  rw [hSd]
  have hal : ha < st.heap.length := hashGet_lt' hh
  have hb : ∃ ra S2, denote (table hlMs (kk + 7)) HashSliceConsLookupPush.«hash_cons_lookup_push».body c
        { st with env := ["h", "k"].zip [Value.ref "Hash" ha, .int K] } =
        (.ok (.ref "Array" ra), S2) ∧ arrGet S2.heap ra = some (consPushVK kf vf K S) ∧ S2.out = st.out := by
    rw [HashSliceConsLookupPush.Code.«hash_cons_lookup_push_eq»]
    simp -implicitDefEqProofs only [HashSliceConsLookupPush.Code.«hash_cons_lookup_push», RubyM.bind_run]
    simp -implicitDefEqProofs only [List.zip, List.zipWith]
    let ra := st.heap.length
    let H4 : Heap := st.heap ++ [.arr []]
    let E0 : Env := [("r", Value.ref "Array" ra), ("h", Value.ref "Hash" ha), ("k", Value.int K)]
    have hE0 : Env.set [("h", Value.ref "Hash" ha), ("k", Value.int K)] "r" (.ref "Array" ra) = E0 := by
      simp [E0, Env.set]
    simp -implicitDefEqProofs only [bindO_ok, assign_run, arrLit, allocO]
    erw [hE0]
    have hlh : E0.lookup "h" = .ref "Hash" ha := by simp [E0, Env.lookup, List.lookup]
    have hlk : E0.lookup "k" = .int K := by simp [E0, Env.lookup, List.lookup]
    simp -implicitDefEqProofs only [var_run, hlh, hlk, bindO_ok]
    rw [sendBlock_hash_enum _ _ (by decide)]
    simp -implicitDefEqProofs only [blockM, methodKey, show ("Hash" ++ "#" ++ "each_cons") = "Hash#each_cons" from rfl]
    generalize hY : yieldBlkO _ _ _ = Y
    have hra0 : arrGet H4 ra = some (consPushVK kf vf K 0) := by simp [H4, ra, arrGet, consPushVK]
    let J : Nat → St → Prop := fun i s =>
      s.out = st.out ∧ s.frames = E0 :: st.frames ∧ arrGet s.heap ra = some (consPushVK kf vf K i)
    obtain ⟨r, s', hrun, hcase⟩ := hash_each_cons_stopsETH (W := (· = ra)) (k := kk + 4) (a := ha) (h := H4)
      (hlMs_nodef _ (by simp)) hK hK' (by rw [hL]; exact hfuel) (by simp -implicitDefEqProofs only [ra]; omega)
      (fun j hj => by simp -implicitDefEqProofs only [H4, ra, List.length_append, List.length_singleton] at hj ⊢; omega)
      (hashGet_append_left hh)
      Y { env := E0, out := st.out, heap := H4, frames := E0 :: st.frames } J (fun _ _ => False) trivial
      (HeapUpd.refl _ _) (fun i s e h => h)
      (fun i s t h hT => ⟨h.1, h.2.1, HeapUpd.arrGet hT (by simp -implicitDefEqProofs only [ra]; omega) h.2.2⟩)
      (fun _ _ _ h _ _ => h) ⟨rfl, rfl, hra0⟩
      (by
        intro i hil s v ⟨ho, hfr, hrs⟩ _ ⟨hR, m0, hhs⟩
        rw [hL, hSd] at hil
        obtain ⟨q, ps, rfl, hqL, hqg, hpl, hp⟩ := hR
        have hqr : q ≠ ra := by simp -implicitDefEqProofs only [H4, List.length_append, List.length_singleton] at hqL; omega
        have hps : ∀ t (ht : t < ps.length), ∃ p, ps[t] = .ref "Array" p ∧ p ≠ ra ∧
            arrGet s.heap p = some [.int (kf (i + t)), .int (vf (i + t))] :=
          fun t ht => (assocR_kv hkey hv hnd (by simp [H4, ra]) (hp t ht)).1
        have hlk : ∀ t (ht : t < ps.length), es.lookup (.int (kf (i + t))) = some (.int (vf (i + t))) :=
          fun t ht => (assocR_kv (ra := ra) hkey hv hnd (by simp [H4, ra]) (hp t ht)).2
        subst hY
        rw [yieldBlkO_cons hfr]
        have hbind : bindParams E0 ["w"] (yieldArgs ["w"] [Value.ref "Array" q] s.heap) = E0.set "w" (.ref "Array" q) := by
          simp [yieldArgs, bindParams]
        simp -implicitDefEqProofs only [hbind]
        obtain ⟨v1, Ef, hw1, hrest⟩ := win_lookup_push (call := table hlMs (kk + 7)) (c := c) (E0 := E0) (F := st.frames)
          (out := s.out) (a := i) hqg hps hlk hhs (by simp -implicitDefEqProofs only [ra]; omega) hrs hqr (by simp [E0, Env.lookup, List.lookup])
          (by simp [E0, Env.lookup, List.lookup]) (by simp [E0, List.lookup])
          (by simp [E0, List.lookup]) (by simp [E0]) (by rw [hpl]; omega)
        erw [hw1]
        simp -implicitDefEqProofs only [retToO, handleO, excO]
        left
        refine ⟨_, _, rfl, rfl, HeapUpd.set (W := (· = ra)) rfl _, ho, ?_, ?_⟩
        · show restoreVars E0 ["w", "x"] Ef :: st.frames = E0 :: st.frames
          rw [hrest]
        · rw [arrGet_set_self (arrGet_lt hrs), consPushVK_succ, hpl])
    rw [hL, hSd] at hcase
    rcases hcase with ⟨v', rfl, -, -, ho, hfr, hrs⟩ | ⟨e, rfl, hf⟩
    · have hcb := callBlockO_ok (st := ⟨E0, st.out, H4, st.frames⟩) hrun hfr
      erw [hcb]
      refine ⟨ra, { s' with env := E0, frames := st.frames }, ?_, hrs, ho⟩
      simp [bindO, E0, Env.lookup, List.lookup]
    · exact hf.elim
  obtain ⟨ra, S2, hb, hra, ho⟩ := hb
  exact ⟨ra, _, table_call (m := HashSliceConsLookupPush.«hash_cons_lookup_push») rfl rfl hb, hra, ho⟩

end SpinelSem.Specs.HashSliceConsLookupPush
