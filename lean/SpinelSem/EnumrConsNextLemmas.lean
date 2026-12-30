import SpinelSem.EnumrCallLemmas
import SpinelSem.EnumrSliceNextLemmas

/-!
# Enumerator を受け手にした `each_cons` の一般の仕様と `next`

docs/decisions/2026-12-07-enumerator-cons-next.md。`each_slice`（`EnumrSliceNextLemmas.lean`）と同じ組み立てで、
`each_cons(n)` の本体（窓が `n` 個なら先頭を落とした写しを作り、値を足し、`n` 個になったら写しを `yield`）をたどる。

- `copy_run`: 配列の写し `enumCopyE` を1つの式として
- `cons_blk_stepE`・`cons_blk_step`・`ConsInv`: `%each_pack` に渡すブロックの1回ぶんと不変条件（組み立てかけの窓 `consPart`）
- `enumr_each_cons_stopsW`: Enumerator の `each_cons(n) { ... }` は、受け手の値の列 `ys` の窓 `(ys.drop j).take n` を
  `ys.length + 1 - n` 個順に渡す
- `enumr_cons_enumr_packStopsW`: その Enumerator の `%each_pack` も同じ
- `times_cons_next`・`times_cons_next_end`: `n.times.each_cons(m)` の `next` と StopIteration
-/

namespace SpinelSem

/-- 配列の写しの `while`: `%j` 番目までを写したところから、最後まで写す。 -/
theorem copy_loop {call : Callee} {c : Ctx} {E : Env} {out : List String} {H : Heap} {F : List Env} {q : Nat} {L : List Value}
    {dst src : String} {st : Nat} (hsrc : List.lookup src E = some (.ref "Array" q)) (hds : src ≠ dst) (hjs : src ≠ enumJ)
    (hdj : dst ≠ enumJ) (hq : arrGet H q = some L) (hL : L.length < 2 ^ 62) :
    ∀ m j, L.length - j = m → st ≤ j → j ≤ L.length → ∀ i, m < i →
    whileLoop (denote call (.binop .lt (.var enumJ) (.send (.var src) "length" [])))
      (denote call (.seq (enumPushE dst (.send (.var src) "[]" [.var enumJ])) (.assign enumJ (.binop .add (.var enumJ) (.int 1)))))
      c i (St.mk ((E.set dst (.ref "Array" H.length)).set enumJ (.int j)) out (H ++ [.arr ((L.take j).drop st)]) F) =
      (.ok .nil, St.mk ((E.set dst (.ref "Array" H.length)).set enumJ (.int L.length)) out (H ++ [.arr (L.drop st)]) F) := by
  have hq' : ∀ t : Heap, arrGet (H ++ t) q = some L := fun t => arrGet_append_list hq t
  have hs2 : ∀ v, Env.lookup ((E.set dst (.ref "Array" H.length)).set enumJ v) src = .ref "Array" q :=
    fun v => Env.lookup_of_lookup (by rw [lookup_set_ne _ _ hjs, lookup_set_ne _ _ hds, hsrc])
  have hd2 : ∀ v, Env.lookup ((E.set dst (.ref "Array" H.length)).set enumJ v) dst = .ref "Array" H.length :=
    fun v => Env.lookup_of_lookup (by rw [lookup_set_ne _ _ hdj, lookup_set_self])
  have hcond : ∀ j : Nat, ∀ X : List Value, denote call (.binop .lt (.var enumJ) (.send (.var src) "length" [])) c
      (St.mk ((E.set dst (.ref "Array" H.length)).set enumJ (.int j)) out (H ++ [.arr X]) F) =
      (.ok (.bool (decide ((j : Int) < (L.length : Int)))),
        St.mk ((E.set dst (.ref "Array" H.length)).set enumJ (.int j)) out (H ++ [.arr X]) F) := by
    intro j X
    simp [denote, rubym, var, denoteArgs_nil, hs2, dispatch_array, arraySendO, hq', binop, binopO, evalBinOp, intBinOp, liftE]
  intro m
  induction m with
  | zero =>
    intro j hm hsj hjl i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hj : j = L.length := by omega
    subst hj
    rw [whileLoop_succ, hcond]
    simp
  | succ m ih =>
    intro j hm hsj hjl i hi
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hjL : j < L.length := by omega
    have hidx : arrIndexE L j = .ok L[j] := arrIndexE_natCast hjL
    have hg : arrGet (H ++ [HeapObj.arr ((L.take j).drop st)]) H.length = some ((L.take j).drop st) := by
      simp [arrGet]
    have hset : (H ++ [HeapObj.arr ((L.take j).drop st)]).set H.length (.arr ((L.take j).drop st ++ [L[j]])) =
        H ++ [.arr ((L.take (j + 1)).drop st)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hjL, List.drop_append_of_le_length (by simp; omega)]
      simp
    have hck : c.mode.checkArgs "+" [(j : Int), 1] ((j : Int) + 1) = .ok (.int ((j : Int) + 1)) :=
      checkArgs_of_fits (fits_of_nonneg (by omega) (by omega)) _ _
    have hbody : denote call (.seq (enumPushE dst (.send (.var src) "[]" [.var enumJ]))
          (.assign enumJ (.binop .add (.var enumJ) (.int 1)))) c
        (St.mk ((E.set dst (.ref "Array" H.length)).set enumJ (.int j)) out (H ++ [.arr ((L.take j).drop st)]) F) =
        (.ok (.int ((j : Int) + 1)),
          St.mk ((E.set dst (.ref "Array" H.length)).set enumJ (.int (j + 1))) out (H ++ [.arr ((L.take (j + 1)).drop st)]) F) := by
      simp [denote, rubym, var, denoteArgs_nil, denoteArgs_cons, hs2, hd2, dispatch_array, arraySendO, hq',
        binop, binopO, evalBinOp, intBinOp, liftE, enumPushE, hidx, hg, St.setHeap, hset, hck, Env.set_set]
    rw [whileLoop_succ, hcond]
    simp only [bindO_ok, show decide ((j : Int) < (L.length : Int)) = true by simp; omega]
    simp [Value.truthy, hbody, handleO]
    exact ih (j + 1) (by omega) (by omega) (by omega) i (by omega)

/-- **配列の写し**（`enumCopyE`）: `src` の配列（番地 `q`、中身 `L`）の `st` 番目から後ろを、ヒープの末尾に作る新しい配列 `dst` に写す。 -/
theorem copy_run {call : Callee} {c : Ctx} {E : Env} {out : List String} {H : Heap} {F : List Env} {q : Nat} {L : List Value}
    {dst src : String} {st : Nat} (hsrc : List.lookup src E = some (.ref "Array" q)) (hds : src ≠ dst) (hjs : src ≠ enumJ)
    (hdj : dst ≠ enumJ) (hq : arrGet H q = some L) (hs : st ≤ L.length) (hL : L.length < 2 ^ 62) (hfuel : L.length < c.fuel) :
    denote call (enumCopyE dst src st) c (St.mk E out H F) =
      (.ok .nil, St.mk ((E.set dst (.ref "Array" H.length)).set enumJ (.int L.length)) out (H ++ [.arr (L.drop st)]) F) := by
  have h := copy_loop (call := call) (c := c) (out := out) (F := F) (st := st) hsrc hds hjs hdj hq hL (L.length - st) st rfl
    (Nat.le_refl _) hs c.fuel (by omega)
  simp only [List.drop_take_self] at h
  have hl : evalLit c.mode (st : Int) = .ok (.int st) := evalLit_of_fits (fits_of_nonneg (by omega) (by omega))
  simp [denote, rubym] at h
  simp [enumCopyE, denote, rubym, arrLit, allocO, denoteArgs_nil, lit, whileM, hl, liftE, h]

/-! ## `each_cons` のブロックの部品 -/

/-- `%r.length == %a`。 -/
abbrev consLenEqE : Expr := .binop .eq (.send (.var enumR) "length" []) (.var cmpA)

theorem consLenEq_run {call : Callee} {c : Ctx} {E : Env} {out : List String} {S : Heap} {F : List Env} {q n : Nat}
    {L : List Value} (hr : List.lookup "%r" E = some (.ref "Array" q)) (ha : List.lookup "%a" E = some (.int n))
    (hq : arrGet S q = some L) :
    denote call consLenEqE c (St.mk E out S F) = (.ok (.bool (decide (L.length = n))), St.mk E out S F) := by
  simp [denote, rubym, var, denoteArgs_nil, enumR, cmpA, Env.lookup_of_lookup hr, Env.lookup_of_lookup ha,
    dispatch_array, arraySendO, hq, binop, binopO, evalBinOp, intBinOp, liftE, Int.natCast_inj]

/-- 窓が `n` 個たまっていれば、先頭を落とした写しを新しい配列にし、`%r` をそれにする。 -/
theorem consShift_run {call : Callee} {c : Ctx} {E : Env} {out : List String} {S : Heap} {F : List Env} {q n : Nat}
    {L : List Value} (hr : List.lookup "%r" E = some (.ref "Array" q)) (ha : List.lookup "%a" E = some (.int n))
    (hq : arrGet S q = some L) (hn0 : 0 < n) (hfuel : L.length < c.fuel) (hL : L.length < 2 ^ 62) :
    denote call (.ite consLenEqE (.seq (enumCopyE enumW enumR 1) (.assign enumR (.var enumW))) .nil) c (St.mk E out S F) =
      if L.length = n then
        (.ok (.ref "Array" S.length),
          St.mk (((E.set enumW (.ref "Array" S.length)).set enumJ (.int L.length)).set enumR (.ref "Array" S.length)) out
            (S ++ [.arr (L.drop 1)]) F)
      else (.ok .nil, St.mk E out S F) := by
  rw [denote_ite, consLenEq_run hr ha hq]
  by_cases hn : L.length = n
  · have h1 : 1 ≤ L.length := by omega
    have hc := copy_run (call := call) (c := c) (out := out) (F := F) (dst := enumW) (src := enumR) (st := 1) hr (by decide)
      (by decide) (by decide) hq h1 hL hfuel
    simp only [Int.natCast_one] at hc
    simp only [hn, decide_true, bindO_ok, Value.truthy, ite_true]
    rw [denote_seq, hc]
    simp [denote, rubym, var, enumR, enumW, enumJ, hn]
  · simp [hn, Value.truthy, denote]

/-- `%r << %x`。 -/
theorem consPush_run {call : Callee} {c : Ctx} {E : Env} {out : List String} {S : Heap} {F : List Env} {q : Nat}
    {L : List Value} {v : Value} (hr : List.lookup "%r" E = some (.ref "Array" q)) (hx : List.lookup "%x" E = some v)
    (hq : arrGet S q = some L) :
    denote call (enumPushE enumR (.var enumX)) c (St.mk E out S F) =
      (.ok (.ref "Array" q), St.mk E out (S.set q (.arr (L ++ [v]))) F) := by
  simp [enumPushE, denote, rubym, var, denoteArgs_nil, denoteArgs_cons, enumR, enumX, Env.lookup_of_lookup hr,
    Env.lookup_of_lookup hx, dispatch_array, arraySendO, hq, St.setHeap]

/-- 窓が `n` 個たまっていれば、写しを新しい配列にして利用者のブロックに渡す。 -/
theorem consEmit_run {call : Callee} {c : Ctx} {Y : Blk} {E : Env} {out : List String} {S : Heap} {F : List Env} {q n : Nat}
    {L : List Value} (hc : c.blk = some Y) (hm : List.lookup blockMarker E = some (.bool true))
    (hr : List.lookup "%r" E = some (.ref "Array" q)) (ha : List.lookup "%a" E = some (.int n))
    (hq : arrGet S q = some L) (hfuel : L.length < c.fuel) (hL : L.length < 2 ^ 62) :
    denote call (.ite consLenEqE (.seq (enumCopyE enumW enumR 0) (.yield [.var enumW])) .nil) c (St.mk E out S F) =
      if L.length = n then
        Y [.ref "Array" S.length] (St.mk ((E.set enumW (.ref "Array" S.length)).set enumJ (.int L.length)) out (S ++ [.arr L]) F)
      else (.ok .nil, St.mk E out S F) := by
  rw [denote_ite, consLenEq_run hr ha hq]
  by_cases hn : L.length = n
  · subst hn
    have hcp := copy_run (call := call) (c := c) (out := out) (F := F) (dst := enumW) (src := enumR) (st := 0) hr (by decide)
      (by decide) (by decide) hq (Nat.zero_le _) hL hfuel
    simp only [Int.natCast_zero, List.drop_zero] at hcp
    simp only [decide_true, bindO_ok, Value.truthy, ite_true]
    rw [denote_seq, hcp]
    have hm' : List.lookup blockMarker ((E.set enumW (.ref "Array" S.length)).set enumJ (.int L.length)) = some (.bool true) := by
      rw [lookup_set_ne _ _ (by decide), lookup_set_ne _ _ (by decide), hm]
    simp [denote, rubym, var, denoteArgs_cons, denoteArgs_nil, enumW, enumJ]
    have := yieldM_run (st := St.mk ((E.set enumW (.ref "Array" S.length)).set enumJ (.int L.length)) out (S ++ [.arr L]) F)
      hc hm' [.ref "Array" S.length]
    simpa [enumW, enumJ] using this
  · simp [hn, Value.truthy, denote]

/-! ## Enumerator の `each_cons(n) { ... }`（Enumerable の本体） -/

/-- `each_cons` の `%each_pack` に渡すブロックの本体: 窓が `n` 個なら先頭を落とした写しにし、`%x` を足し、`n` 個になったら写しを `yield`。 -/
def consBlkE : Expr :=
  .seq (.ite consLenEqE (.seq (enumCopyE enumW enumR 1) (.assign enumR (.var enumW))) .nil)
    (.seq (enumPushE enumR (.var enumX)) (.ite consLenEqE (.seq (enumCopyE enumW enumR 0) (.yield [.var enumW])) .nil))

/-- Enumerator の `each_cons` の本体（Enumerable の `each_cons` の `each` を `%each_pack` にし、ブロックなしなら Enumerator を作る形）。 -/
def enumrEachConsBody : Expr :=
  .seq (.assign "%mixed" .nil) <| enumSizeArgE "each_cons" "invalid size" (.ite .blockGiven
    (.seq (.assign enumR (.arr []))
      (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar] consBlkE) .self))
    (enumrNewE "each_cons" (.var cmpA)))

theorem builtinEnumTarget_enumrEachCons :
    builtinEnumTarget? "Enumerator#each_cons&" =
      some (enumMethod "Enumerator" "each_cons" [cmpA] [] enumrEachConsBody, true) := by
  kernel_rfl

/-! ## 窓の途中（`each_cons` の本体が組み立てかけの配列） -/

/-- `ys` の先頭 `i` 個のうち、最後の `n` 個（`i < n` なら全部）。 -/
def consPart (ys : List Value) (n i : Nat) : List Value := (ys.take i).drop (i - n)

theorem consPart_length {ys : List Value} {n i : Nat} (hi : i ≤ ys.length) : (consPart ys n i).length = i - (i - n) := by
  unfold consPart; rw [List.length_drop, List.length_take, Nat.min_eq_left hi]

theorem consPart_zero {ys : List Value} {n : Nat} : consPart ys n 0 = [] := by simp [consPart]

theorem consPart_succ_lt {ys : List Value} {n i : Nat} (hi : i < ys.length) (hn : i < n) :
    consPart ys n (i + 1) = consPart ys n i ++ [ys[i]] := by
  have h1 : i + 1 - n = 0 := by omega
  have h2 : i - n = 0 := by omega
  unfold consPart
  rw [h1, h2, List.drop_zero, List.drop_zero, List.take_add_one, List.getElem?_eq_getElem hi]
  rfl

theorem consPart_succ_ge {ys : List Value} {n i : Nat} (hi : i < ys.length) (hn : n ≤ i) (hn0 : 0 < n) :
    (consPart ys n i).drop 1 ++ [ys[i]] = consPart ys n (i + 1) := by
  have hle : i + 1 - n ≤ (ys.take i).length := by simp; omega
  simp only [consPart, List.drop_drop, List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]
  rw [List.drop_append_of_le_length hle, show i - n + 1 = i + 1 - n by omega]

/-- `n` 個たまった窓は、`ys` の `i + 1 - n` 番目からの `n` 個。 -/
theorem consPart_win {ys : List Value} {n i : Nat} (hn : n ≤ i) :
    consPart ys n i = (ys.drop (i - n)).take n := by
  rw [consPart, List.drop_take, show i - (i - n) = n by omega]

/-- `each_cons(n)` の `j` 番目の窓: ヒープの配列で、中身は `ys` の `j` 番目からの `n` 個。 -/
def eachConsR (ys : List Value) (n : Nat) : Nat → Heap → Value → Prop :=
  fun j H v => ∃ q, v = .ref "Array" q ∧ arrGet H q = some ((ys.drop j).take n)

/-- `each_cons` の `%each_pack` に渡すブロックの不変条件: `i` 個を受け取ったあと。メソッドのローカル変数 `E`（`frames` の先頭）の
`%r` は組み立てかけの窓 `consPart ys n i` の配列（番地 `q`。呼び出しの後で作った番地なので、利用者のブロックは書き換えない）。
`i < n` のあいだは、窓の配列は利用者のブロックを最後に呼んだ後に作ったもの（`H1` より後ろ）。利用者のブロックの不変条件 `J` は、
それまでに渡した窓の数 `i + 1 - n` について、窓の配列を作る前のヒープ `H1` で成り立つ。窓の配列の番地 `q` は、中の
`%each_pack` に渡すブロックが書き換えてよい番地 `Wq` に入る（以前は `Wq q` が `h.length ≤ q` と同じ）。 -/
def ConsInv (J : Nat → St → Prop) (ys : List Value) (n a : Nat) (h : Heap) (Wq : Nat → Prop) (i : Nat) (s : St) : Prop :=
  ∃ E F E2 H1 t q, s.frames = E :: F ∧ List.lookup "%r" E = some (.ref "Array" q) ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    List.lookup "%c" E = none ∧ List.lookup "%a" E = some (.int n) ∧ List.lookup "self" E = some (.ref "Enumerator" a) ∧
    s.heap = H1 ++ t ∧ (i < n → H1.length ≤ q) ∧ h.length ≤ q ∧ Wq q ∧ arrGet s.heap q = some (consPart ys n i) ∧
    i ≤ ys.length ∧ J (i + 1 - n) { env := E2, out := s.out, heap := H1, frames := F }

theorem ConsInv.env {J : Nat → St → Prop} {ys : List Value} {n a : Nat} {h : Heap} {Wq : Nat → Prop} {i : Nat} {s : St}
    (hs : ConsInv J ys n a h Wq i s) (e : Env) : ConsInv J ys n a h Wq i { s with env := e } := by
  obtain ⟨E, F, E2, H1, t, q, hF, rest⟩ := hs
  exact ⟨E, F, E2, H1, t, q, hF, rest⟩

theorem ConsInv.append {J : Nat → St → Prop} {ys : List Value} {n a : Nat} {h : Heap} {Wq : Nat → Prop} {i : Nat} {s : St}
    (hs : ConsInv J ys n a h Wq i s) (t2 : Heap) : ConsInv J ys n a h Wq i { s with heap := s.heap ++ t2 } := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hWq, hg, hi, hJ⟩ := hs
  exact ⟨E, F, E2, H1, t ++ t2, q, hF, h1, h2, h3, h4, h5, h6, h7, by simp [hH], hq1, hq2, hWq, arrGet_append_list hg t2, hi, hJ⟩

/-- `ConsInv` の、本体の `self` を任意の値 `sv` にした形（配列の `each_cons` では `self` が配列）。
`ConsInv J ys n a` は `ConsInvV J ys n (.ref "Enumerator" a)` と定義の上で同じ。 -/
def ConsInvV (J : Nat → St → Prop) (ys : List Value) (n : Nat) (sv : Value) (h : Heap) (Wq : Nat → Prop) (i : Nat) (s : St) :
    Prop :=
  ∃ E F E2 H1 t q, s.frames = E :: F ∧ List.lookup "%r" E = some (.ref "Array" q) ∧
    List.lookup blockMarker E = some (.bool true) ∧ List.lookup "%x" E = none ∧ List.lookup "%y" E = none ∧
    List.lookup "%c" E = none ∧ List.lookup "%a" E = some (.int n) ∧ List.lookup "self" E = some sv ∧
    s.heap = H1 ++ t ∧ (i < n → H1.length ≤ q) ∧ h.length ≤ q ∧ Wq q ∧ arrGet s.heap q = some (consPart ys n i) ∧
    i ≤ ys.length ∧ J (i + 1 - n) { env := E2, out := s.out, heap := H1, frames := F }

theorem ConsInvV.env {J : Nat → St → Prop} {ys : List Value} {n : Nat} {sv : Value} {h : Heap} {Wq : Nat → Prop} {i : Nat}
    {s : St} (hs : ConsInvV J ys n sv h Wq i s) (e : Env) : ConsInvV J ys n sv h Wq i { s with env := e } := by
  obtain ⟨E, F, E2, H1, t, q, hF, rest⟩ := hs
  exact ⟨E, F, E2, H1, t, q, hF, rest⟩

theorem ConsInvV.append {J : Nat → St → Prop} {ys : List Value} {n : Nat} {sv : Value} {h : Heap} {Wq : Nat → Prop} {i : Nat}
    {s : St} (hs : ConsInvV J ys n sv h Wq i s) (t2 : Heap) : ConsInvV J ys n sv h Wq i { s with heap := s.heap ++ t2 } := by
  obtain ⟨E, F, E2, H1, t, q, hF, h1, h2, h3, h4, h5, h6, h7, hH, hq1, hq2, hWq, hg, hi, hJ⟩ := hs
  exact ⟨E, F, E2, H1, t ++ t2, q, hF, h1, h2, h3, h4, h5, h6, h7, by simp [hH], hq1, hq2, hWq, arrGet_append_list hg t2, hi, hJ⟩

theorem consPart_length_le {ys : List Value} {n i : Nat} (hi : i ≤ ys.length) : (consPart ys n i).length ≤ n := by
  rw [consPart_length hi]; omega

/-- **`each_cons` の窓を組み立てるブロックの本体の1回ぶん（呼び出し元の変数を外した形）**: `cons_blk_stepEF` の中身。
`frames` の先頭 `E`（`each_cons` の本体のローカル変数）に `%x` を入れ、残りの `F` を `frames` にして本体 `consBlkE` を走らせる。
`self` は `ConsInvV` の値 `sv`（Enumerator でも配列でもよい）。成功したら、ローカル変数を戻した `E` を `frames` の先頭に積み直した
状態で `ConsInvV` が次に進む。`yield` で呼ぶ形（`cons_blk_stepEF`）と、組み込みの `each` が呼ぶ形（`cons_blk_stepB`）の共通部分。
利用者のブロックに窓の写しを渡すときのヒープは、受けたときのヒープ `s.heap` から、組み立てかけの窓の配列（`E` の `%r`）とヒープの末尾
だけを書き換えたもの（`hY` の前提。渡す値をヒープの関係で追う呼び出し側が使う）。組み立てかけの窓の配列を書き換えるのは、窓がまだ
`n` 個そろっていない回（`i < n`）だけで、そろったあとの回は先頭を落とした写しを新しく作ってから書き換える。その回は `%r` も変わらない
（結論の最後）。渡す窓は `i + 1 - n` 番目（`hY` の最後の前提）。 -/
theorem cons_blk_runEFHM {W Wu Wi Wq : Nat → Prop} {ms : Methods} {n : Nat} {sv : Value} {k : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : min n ys.length < c.fuel)
    (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWqi : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInvV J ys n sv h Wq i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j) (E : Env) (F : List Env) (hF : s.frames = E :: F)
    (hWur : ∀ j, Wu j → j < s.heap.length ∧ (i < n → ∀ q, List.lookup "%r" E = some (.ref "Array" q) → j ≠ q))
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s1 v, J j s1 → HeapUpd W h s1.heap →
      eachConsR ys n j s1.heap v → (∃ q, v = .ref "Array" q ∧ h.length ≤ q ∧ q + 1 = s1.heap.length) →
      HeapUpd (fun j => (i < n ∧ List.lookup "%r" E = some (.ref "Array" j)) ∨ s.heap.length ≤ j) s.heap s1.heap →
      j = i + 1 - n →
      (∃ v' s', Y [v] s1 = (.ok v', s') ∧ s'.env = s1.env ∧ HeapUpd (fun p => Wu p ∨ s1.heap.length ≤ p + 1) s1.heap s'.heap ∧
        J (j + 1) s') ∨
      (∃ d w s', Y [v] s1 = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s1 = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    (∃ v' s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.ok v', s') ∧
        HeapUpd (fun j => Wu j ∨ (i < n ∧ List.lookup "%r" E = some (.ref "Array" j)) ∨ s.heap.length ≤ j) s.heap s'.heap ∧
        ConsInvV J ys n sv h Wq (i + 1) { s' with frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames } ∧
        (i < n → List.lookup "%r" (restoreVars E [enumX, enumY, cmpVar] s'.env) = List.lookup "%r" E)) ∨
    (∃ d w s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) := by
  obtain ⟨E', F', E2, H1, t, q, hF', hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hWq, hg, hil, hJ⟩ := hs
  rw [hF, List.cons.injEq] at hF'
  obtain ⟨rfl, rfl⟩ := hF'
  have hql : q < s.heap.length := arrGet_lt hg
  have hcl : (consPart ys n i).length ≤ n := consPart_length_le (by omega)
  have hcl' : (consPart ys n i).length = i - (i - n) := consPart_length (by omega)
  have hr' : List.lookup "%r" (E.set "%x" ys[i]) = some (.ref "Array" q) := by rw [lookup_set_ne _ _ (by decide)]; exact hr
  have ha' : List.lookup "%a" (E.set "%x" ys[i]) = some (.int n) := by rw [lookup_set_ne _ _ (by decide)]; exact ha
  have hm' : List.lookup blockMarker (E.set "%x" ys[i]) = some (.bool true) := by rw [lookup_set_ne _ _ (by decide)]; exact hm
  have hx' : List.lookup "%x" (E.set "%x" ys[i]) = some ys[i] := lookup_set_self _ _ _
  simp only [consBlkE]
  rw [denote_seq]
  by_cases hin : i < n
  · rw [consShift_run hr' ha' hg hn (by show _ < c.fuel; omega) (by omega)]
    simp only [show (consPart ys n i).length ≠ n by omega, ite_false, bindO_ok]
    rw [denote_seq, consPush_run hr' hx' hg, bindO_ok]
    let H2 := s.heap.set q (.arr (consPart ys n i ++ [ys[i]]))
    have hg2 : arrGet H2 q = some (consPart ys n (i + 1)) := by
      rw [consPart_succ_lt hi hin]; exact arrGet_set_self hql _
    have hcl2 : (consPart ys n (i + 1)).length = i + 1 := by rw [consPart_length (by omega)]; omega
    have hu2 : HeapUpd Wi s.heap H2 := HeapUpd.set (hWqi _ hWq) _
    obtain ⟨t2, ht2⟩ := set_append_ext (t := t) (hq1 hin) (.arr (consPart ys n i ++ [ys[i]]))
    have hH2 : H2 = H1 ++ t2 := by simp only [H2, hH]; exact ht2
    rw [consEmit_run rfl hm' hr' ha' hg2 (by show _ < c.fuel; omega) (by omega)]
    by_cases hfull : i + 1 = n
    · subst hfull
      simp only [hcl2, ite_true]
      have hlt : 0 < ys.length + 1 - (i + 1) := by omega
      have hwin : consPart ys (i + 1) (i + 1) = (ys.drop 0).take (i + 1) := by
        rw [consPart_win (Nat.le_refl _), Nat.sub_self]
      let T : St := St.mk (((E.set "%x" ys[i]).set enumW (.ref "Array" H2.length)).set enumJ (.int ((i + 1 : Nat) : Int)))
        s.out (H2 ++ [.arr (consPart ys (i + 1) (i + 1))]) F
      have hJT : J 0 T := by
        have := hJe _ _ T.env (hJh _ _ (t2 ++ [.arr (consPart ys (i + 1) (i + 1))]) hJ)
        rw [Nat.sub_self] at this
        simpa [T, hH2] using this
      have hUT : HeapUpd W h T.heap := heapUpd_tail_iff.1 (((hu.trans hu2).trans (HeapUpd.append _ _ _)).mono hWin)
      have hRT : eachConsR ys (i + 1) 0 T.heap (.ref "Array" H2.length) :=
        ⟨_, rfl, by rw [← hwin]; simp [T, arrGet]⟩
      rcases hY 0 hlt T _ hJT hUT hRT
          ⟨_, rfl, by have := hu.1; simp only [H2, List.length_set]; omega, by simp [T]⟩
          ((HeapUpd.set (W := fun j => (i < i + 1 ∧ List.lookup "%r" E = some (.ref "Array" j)) ∨ s.heap.length ≤ j) (.inl ⟨hin, hr⟩) _).trans
            (HeapUpd.append _ _ _)) (by omega) with ⟨v', s3, hY2, he3, hu3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hQ⟩ |
          ⟨cl, m, rv, s3, hY2, hQ⟩
      · simp only [T] at hY2 he3 hu3
        rw [hY2]
        left
        refine ⟨v', _, rfl, ((HeapUpd.set (W := (fun j => Wu j ∨ (i < i + 1 ∧ List.lookup "%r" E = some (.ref "Array" j)) ∨ s.heap.length ≤ j)) (.inr (.inl ⟨hin, hr⟩)) _).trans
          (HeapUpd.append _ _ _)).trans (hu3.mono fun _ h => h.elim .inl (fun h => .inr (.inr (by simp [H2] at h; omega)))), ?_, ?_⟩
        refine ⟨restoreVars E [enumX, enumY, cmpVar] s3.env, s3.frames, s3.env, s3.heap, [], q, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
          by simp, fun h => absurd h (Nat.lt_irrefl _), hq2, hWq, hu3.arrGet (fun hw => hw.elim (fun hw => (hWur q hw).2 hin q hr rfl) (fun h => by simp [H2] at h; omega)) (arrGet_append_list hg2 _), by omega, ?_⟩
        all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc, he3]
        · simp [lookup_set_ne, hr, enumW, enumJ]
        · simp [lookup_set_ne, blockMarker, enumW, enumJ] at hm ⊢; exact hm
        · simp
        · simp
        · simp
        · simp [lookup_set_ne, ha, enumW, enumJ]
        · simp [lookup_set_ne, hself, enumW, enumJ]
        · rw [show i + 1 + 1 - (i + 1) = 0 + 1 by omega, ← he3]; exact hJ3
        · intro _; simp [lookup_set_ne, hr, enumW, enumJ]
      · simp only [T] at hY2
        rw [hY2]
        right; left
        exact ⟨d, w, _, rfl, hd, hQ⟩
      · simp only [T] at hY2
        rw [hY2]
        right; right
        exact ⟨cl, m, rv, _, rfl, hQ⟩
    · simp only [hcl2, hfull, ite_false]
      left
      refine ⟨.nil, _, rfl, HeapUpd.set (W := (fun j => Wu j ∨ (i < n ∧ List.lookup "%r" E = some (.ref "Array" j)) ∨ s.heap.length ≤ j)) (.inr (.inl ⟨hin, hr⟩)) _, ?_, ?_⟩
      refine ⟨restoreVars E [enumX, enumY, cmpVar] (E.set "%x" ys[i]), F, E2, H1, t2, q, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        hH2, fun _ => hq1 hin, hq2, hWq, hg2, by omega, ?_⟩
      all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc]
      · simp [lookup_set_ne, hr]
      · simp [lookup_set_ne, blockMarker] at hm ⊢; exact hm
      · simp
      · simp
      · simp
      · simp [lookup_set_ne, ha]
      · simp [lookup_set_ne, hself]
      · rw [show i + 1 + 1 - n = i + 1 - n by omega]; exact hJ
      · intro _; simp [lookup_set_ne, hr]
  · have hcn : (consPart ys n i).length = n := by omega
    rw [consShift_run hr' ha' hg hn (by show _ < c.fuel; omega) (by omega)]
    simp only [hcn, ite_true, bindO_ok]
    let S := s.heap
    let E1 : Env := (((E.set "%x" ys[i]).set enumW (.ref "Array" S.length)).set enumJ (.int n)).set enumR (.ref "Array" S.length)
    have hr1 : List.lookup "%r" E1 = some (.ref "Array" S.length) := lookup_set_self _ _ _
    have hx1 : List.lookup "%x" E1 = some ys[i] := by simp [E1, lookup_set_ne, enumR, enumJ, enumW, lookup_set_self]
    have ha1 : List.lookup "%a" E1 = some (.int n) := by simp [E1, lookup_set_ne, enumR, enumJ, enumW, ha]
    have hm1 : List.lookup blockMarker E1 = some (.bool true) := by
      simp [E1, lookup_set_ne, enumR, enumJ, enumW, blockMarker] at hm ⊢; exact hm
    have hg1 : arrGet (S ++ [.arr ((consPart ys n i).drop 1)]) S.length = some ((consPart ys n i).drop 1) := by simp [arrGet]
    rw [denote_seq, consPush_run hr1 hx1 hg1, bindO_ok]
    have hset : (S ++ [HeapObj.arr ((consPart ys n i).drop 1)]).set S.length (.arr ((consPart ys n i).drop 1 ++ [ys[i]])) =
        S ++ [.arr (consPart ys n (i + 1))] := by
      rw [← consPart_succ_ge hi (by omega) hn]; simp
    rw [hset]
    have hg3 : arrGet (S ++ [.arr (consPart ys n (i + 1))]) S.length = some (consPart ys n (i + 1)) := by simp [arrGet]
    have hcn1 : (consPart ys n (i + 1)).length = n := by rw [consPart_length (by omega)]; omega
    rw [consEmit_run rfl hm1 hr1 ha1 hg3 (by show _ < c.fuel; omega) (by omega)]
    simp only [hcn1, ite_true]
    have hlt : i + 1 - n < ys.length + 1 - n := by omega
    let T : St := St.mk ((E1.set enumW (.ref "Array" (S ++ [HeapObj.arr (consPart ys n (i + 1))]).length)).set enumJ (.int n))
      s.out ((S ++ [.arr (consPart ys n (i + 1))]) ++ [.arr (consPart ys n (i + 1))]) F
    have hJT : J (i + 1 - n) T := by
      have := hJe _ _ T.env (hJh _ _ (t ++ [HeapObj.arr (consPart ys n (i + 1)), HeapObj.arr (consPart ys n (i + 1))]) hJ)
      simpa [T, S, hH] using this
    have hUT : HeapUpd W h T.heap := by
      refine heapUpd_tail_iff.1 ((hu.trans ?_).mono hWin)
      simp only [T, S, List.append_assoc]; exact HeapUpd.append _ _ _
    have hRT : eachConsR ys n (i + 1 - n) T.heap (.ref "Array" (S ++ [HeapObj.arr (consPart ys n (i + 1))]).length) :=
      ⟨_, rfl, by rw [← consPart_win (by omega)]; simp [T, arrGet]⟩
    rcases hY (i + 1 - n) hlt T _ hJT hUT hRT
        ⟨_, rfl, by have := hu.1; simp only [S, List.length_append]; omega, by simp [T]⟩
        (by simp only [T, S, List.append_assoc]; exact HeapUpd.append _ _ _) rfl with ⟨v', s3, hY2, he3, hu3, hJ3⟩ | ⟨d, w, s3, hY2, hd, hQ⟩ |
        ⟨cl, m, rv, s3, hY2, hQ⟩
    · simp only [T] at hY2 he3 hu3
      rw [hY2]
      left
      have hu4 : HeapUpd (fun j => Wu j ∨ (i < n ∧ List.lookup "%r" E = some (.ref "Array" j)) ∨ s.heap.length ≤ j) (S ++ ([HeapObj.arr (consPart ys n (i + 1))] ++
          [HeapObj.arr (consPart ys n (i + 1))])) s3.heap := by
        simpa [List.append_assoc] using hu3.mono (W' := (fun j => Wu j ∨ (i < n ∧ List.lookup "%r" E = some (.ref "Array" j)) ∨ s.heap.length ≤ j))
          fun _ h => h.elim .inl (fun h => .inr (.inr (by simp [S] at h; omega)))
      refine ⟨v', _, rfl, (HeapUpd.append _ _ _).trans hu4, ?_, fun h => absurd h hin⟩
      refine ⟨restoreVars E [enumX, enumY, cmpVar] s3.env, s3.frames, s3.env, s3.heap, [], S.length, rfl, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, by simp, fun h => absurd h (by omega), hu.1, hfresh _ (Nat.le_refl _), hu3.arrGet (fun hw => hw.elim (fun hw => Nat.lt_irrefl _ (hWur _ hw).1) (fun h => by simp [S] at h)) (arrGet_append_list hg3 _), by omega, ?_⟩
      all_goals try simp only [enumX, enumY, cmpVar, lookup_restore_xyc hx hy hc, he3]
      · simp [E1, lookup_set_ne, enumW, enumJ, enumR, lookup_set_self]
      · simp [E1, lookup_set_ne, enumW, enumJ, enumR, blockMarker] at hm ⊢; exact hm
      · simp
      · simp
      · simp
      · simp [E1, lookup_set_ne, ha, enumW, enumJ, enumR]
      · simp [E1, lookup_set_ne, hself, enumW, enumJ, enumR]
      · rw [show i + 1 + 1 - n = i + 1 - n + 1 by omega, ← he3]; exact hJ3
    · simp only [T] at hY2
      rw [hY2]
      right; left
      exact ⟨d, w, _, rfl, hd, hQ⟩
    · simp only [T] at hY2
      rw [hY2]
      right; right
      exact ⟨cl, m, rv, _, rfl, hQ⟩

/-- `cons_blk_runEFHM` の前提 `hWur` を、呼び出しより前の番地だけを書き換えるブロック（`hWt`・`hWu`）から出す。 -/
theorem consInv_wur {J : Nat → St → Prop} {ys : List Value} {n : Nat} {sv : Value} {h : Heap} {Wq Wi W Wu : Nat → Prop} {i : Nat}
    {s : St} {E : Env} {F : List Env} (hs : ConsInvV J ys n sv h Wq i s) (hu : HeapUpd Wi h s.heap) (hF : s.frames = E :: F)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWu : ∀ j, Wu j → W j) :
    ∀ j, Wu j → j < s.heap.length ∧ (i < n → ∀ q, List.lookup "%r" E = some (.ref "Array" q) → j ≠ q) := by
  obtain ⟨E', F', E2, H1, t, q, hF', hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hWq, hg, hil, hJ⟩ := hs
  rw [hF, List.cons.injEq] at hF'
  obtain ⟨rfl, rfl⟩ := hF'
  intro j hj
  have hjl : j < h.length := Nat.lt_of_not_le fun hle => hWt j hle (hWu j hj)
  refine ⟨Nat.lt_of_lt_of_le hjl hu.1, fun _ q' hq' => ?_⟩
  rw [hr] at hq'; cases hq'; omega

/-- `cons_blk_runEFHM` の系（窓の配列を書き換えるのが `i < n` の回だけであることと、渡す窓の番号を使わない形。主張は前のまま）。 -/
theorem cons_blk_runEFHN {W Wu Wi Wq : Nat → Prop} {ms : Methods} {n : Nat} {sv : Value} {k : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : min n ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWu : ∀ j, Wu j → W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWqi : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInvV J ys n sv h Wq i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j) (E : Env) (F : List Env) (hF : s.frames = E :: F)
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s1 v, J j s1 → HeapUpd W h s1.heap →
      eachConsR ys n j s1.heap v → (∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      HeapUpd (fun j => List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s1.heap →
      (∃ v' s', Y [v] s1 = (.ok v', s') ∧ s'.env = s1.env ∧ HeapUpd Wu s1.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s1 = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s1 = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    (∃ v' s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.ok v', s') ∧
        HeapUpd (fun j => Wu j ∨ List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s'.heap ∧
        ConsInvV J ys n sv h Wq (i + 1) { s' with frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames }) ∨
    (∃ d w s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) :=
  (cons_blk_runEFHM hn hn' hfuel hWin hWqi hJe hJh i hi s hs hu hfresh E F hF (consInv_wur hs hu hF hWt hWu)
    (fun j hj s1 v hJ hu1 hR hq hrel _ => (hY j hj s1 v hJ hu1 hR (hq.imp fun _ ⟨a, b, _⟩ => ⟨a, b⟩) (hrel.mono fun _ h => h.imp_left And.right)).imp
      (fun ⟨v', s', a1, a2, a3, a4⟩ => ⟨v', s', a1, a2, a3.mono fun _ h => .inl h, a4⟩) id)).imp
    (fun ⟨v', s', h1, h2, h3, _⟩ => ⟨v', s', h1, h2.mono fun _ h => h.imp_right (Or.imp_left And.right), h3⟩) id

/-- `cons_blk_runEFHN` の系（主張は前のまま）。 -/
theorem cons_blk_runEFH {W Wu Wi Wq : Nat → Prop} {ms : Methods} {n : Nat} {sv : Value} {k : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWu : ∀ j, Wu j → W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWqi : ∀ j, Wq j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInvV J ys n sv h Wq i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wq j) (E : Env) (F : List Env) (hF : s.frames = E :: F)
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s1 v, J j s1 → HeapUpd W h s1.heap →
      eachConsR ys n j s1.heap v → (∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      HeapUpd (fun j => List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s1.heap →
      (∃ v' s', Y [v] s1 = (.ok v', s') ∧ s'.env = s1.env ∧ HeapUpd Wu s1.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s1 = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s1 = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E })) :
    (∃ v' s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.ok v', s') ∧
        HeapUpd (fun j => Wu j ∨ List.lookup "%r" E = some (.ref "Array" j) ∨ s.heap.length ≤ j) s.heap s'.heap ∧
        ConsInvV J ys n sv h Wq (i + 1) { s' with frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames }) ∨
    (∃ d w s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E }) :=
  cons_blk_runEFHN hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel) hWt hWu hWin hWqi hJe hJh i hi s hs hu hfresh E F hF hY


/-- **`each_cons` の窓を組み立てるブロックの本体の1回ぶん（呼び出し元の変数を外した形）**: `cons_blk_runEFH` の、利用者のブロックに
渡すときのヒープと受けたときのヒープの関係を使わない形（主張は変えていない）。 -/
theorem cons_blk_runEFN {W Wi : Nat → Prop} {ms : Methods} {n : Nat} {sv : Value} {k : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : min n ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s v, J j s → HeapUpd W h s.heap →
      eachConsR ys n j s.heap v → (∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInvV J ys n sv h Wi i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wi j) (E : Env) (F : List Env) (hF : s.frames = E :: F) :
    (∃ v' s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.ok v', s') ∧ HeapUpd Wi s.heap s'.heap ∧
        ConsInvV J ys n sv h Wi (i + 1) { s' with frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames }) ∨
    (∃ d w s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })  := by
  have hrq : ∀ j, List.lookup "%r" E = some (.ref "Array" j) → Wi j := by
    obtain ⟨E', F', _, _, _, q, hF', hr, -, -, -, -, -, -, -, -, -, hWq, -⟩ := hs
    rw [hF, List.cons.injEq] at hF'
    obtain ⟨rfl, rfl⟩ := hF'
    intro j hj; rw [hr] at hj; cases hj; exact hWq
  rcases cons_blk_runEFHN hn hn' hfuel hWt (fun _ h => h) hWin (fun _ h => h) hJe hJh i hi s hs hu hfresh E F hF
      (fun j hj s1 v hJ hu hR hq _ => hY j hj s1 v hJ hu hR hq) with ⟨v', s', h1, h2, h3⟩ | h | h
  · exact .inl ⟨v', s', h1, h2.mono fun j hj => hj.elim (hWW j) (fun hj => hj.elim (hrq j) (hfresh j)), h3⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

/-- `cons_blk_runEFN` の系（主張は前のまま）。 -/
theorem cons_blk_runEF {W Wi : Nat → Prop} {ms : Methods} {n : Nat} {sv : Value} {k : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s v, J j s → HeapUpd W h s.heap →
      eachConsR ys n j s.heap v → (∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInvV J ys n sv h Wi i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wi j) (E : Env) (F : List Env) (hF : s.frames = E :: F) :
    (∃ v' s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.ok v', s') ∧ HeapUpd Wi s.heap s'.heap ∧
        ConsInvV J ys n sv h Wi (i + 1) { s' with frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames }) ∨
    (∃ d w s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
    (∃ cl m rv s', denote (table ms (k + 2)) consBlkE { mode := c.mode, fuel := c.fuel, blk := some Y }
        { s with env := E.set "%x" ys[i], frames := F } = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E })  :=
  cons_blk_runEFN hn hn' (Nat.lt_of_le_of_lt (Nat.min_le_right _ _) hfuel) hWt hWin hWW hJe hJh hY i hi s hs hu hfresh E F hF

/-- **`each_cons` の `%each_pack` に渡すブロックの1回ぶん（窓の配列が新しいことつき）**: `cons_blk_stepE` の、利用者のブロックに渡す
窓の写しの番地が呼び出しの前のヒープ `h` より後ろにあることも渡す形。 -/
theorem cons_blk_stepEF {W Wi : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s v, J j s → HeapUpd W h s.heap →
      eachConsR ys n j s.heap v → (∃ q, v = .ref "Array" q ∧ h.length ≤ q) →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInv J ys n a h Wi i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wi j) :
    (∃ v' s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧
        HeapUpd Wi s.heap s'.heap ∧ ConsInv J ys n a h Wi (i + 1) s') ∨
    (∃ d w s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E, frames := s'.frames.tail }) ∨
    (∃ cl m rv s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E, frames := s'.frames.tail }) := by
  obtain ⟨E, F, _, _, _, _, hF, -⟩ := id hs
  rw [yieldBlkO_cons hF, show bindParams E [enumX] (yieldArgs [enumX] [ys[i]] s.heap) = E.set "%x" ys[i] by
    simp [bindParams, yieldArgs_one, enumX]]
  rcases cons_blk_runEF (sv := .ref "Enumerator" a) (Q := Q) (Fl := Fl) hn hn' hfuel hWt hWin hWW hJe hJh hY i hi s hs hu hfresh E F hF with
    ⟨v', s', h1, h2, h3⟩ | ⟨d, w, s', h1, h2, h3⟩ | ⟨cl, m, rv, s', h1, h2⟩
  · left
    exact ⟨v', { s' with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames },
      by rw [h1]; rfl, rfl, h2, h3⟩
  · right; left
    exact ⟨d, w, { s' with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames },
      by rw [h1]; rfl, h2, fun E' => h3 E'⟩
  · right; right
    exact ⟨cl, m, rv, { s' with env := s.env, frames := restoreVars E [enumX, enumY, cmpVar] s'.env :: s'.frames },
      by rw [h1]; rfl, fun E' => h2 E'⟩

/-- **`each_cons` の `%each_pack` に渡すブロックの1回ぶん**: `i` 番目の値を窓に足し（`n` 個たまっていれば先頭を落とした写しにしてから）、
`n` 個たまったら写しを利用者のブロックに渡す。利用者のブロックが `break` か例外で抜けたら、そのまま抜ける（例外のときは積んだ変数を戻す）。利用者のブロックは、呼び出しの後に
作った番地を書き換えない（`hWt`）。
中の `%each_pack` に渡すブロックが書き換えてよい番地を `Wi` に一般化した（以前は `Wi j` が `W j ∨ h.length ≤ j`）。
`Wi` は利用者のブロックが書き換えてよい番地 `W` を含み、呼び出しの前の番地では `W` を越えない。新しく作る窓の配列の番地
（ブロックを呼んだ時点のヒープより後ろ）は `Wi` に入る（`hfresh`）。`cons_blk_stepEF` の系。 -/
theorem cons_blk_stepE {W Wi : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s v, J j s → HeapUpd W h s.heap → eachConsR ys n j s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }) ∨
      (∃ cl m rv s', Y [v] s = (.error (.exc cl m rv), s') ∧ ∀ E : Env, Q (.exc cl m rv) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInv J ys n a h Wi i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wi j) :
    (∃ v' s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧
        HeapUpd Wi s.heap s'.heap ∧ ConsInv J ys n a h Wi (i + 1) s') ∨
    (∃ d w s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E, frames := s'.frames.tail }) ∨
    (∃ cl m rv s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.exc cl m rv), s') ∧
        ∀ E : Env, Q (.exc cl m rv) { s' with env := E, frames := s'.frames.tail }) :=
  cons_blk_stepEF hn hn' hfuel hWt hWin hWW hJe hJh (fun j hj s v hJ hu hR _ => hY j hj s v hJ hu hR) i hi s hs hu hfresh

/-- **`each_cons` の `%each_pack` に渡すブロックの1回ぶん（`break` だけで抜ける形）**: `cons_blk_stepE` の系。 -/
theorem cons_blk_step {W Wi : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {Y : Blk} {h : Heap} {ys : List Value}
    {J : Nat → St → Prop} {Q : Error → St → Prop} {Fl : Nat} (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j) (hWin : ∀ j, Wi j → W j ∨ h.length ≤ j) (hWW : ∀ j, W j → Wi j)
    (hJe : ∀ i s (e : Env), J i s → J i { s with env := e })
    (hJh : ∀ i s (t : Heap), J i s → J i { s with heap := s.heap ++ t })
    (hY : ∀ j, j < ys.length + 1 - n → ∀ s v, J j s → HeapUpd W h s.heap → eachConsR ys n j s.heap v →
      (∃ v' s', Y [v] s = (.ok v', s') ∧ s'.env = s.env ∧ HeapUpd W s.heap s'.heap ∧ J (j + 1) s') ∨
      (∃ d w s', Y [v] s = (.error (.brkOut d w), s') ∧ d < Fl ∧ ∀ E : Env, Q (.brkOut d w) { s' with env := E }))
    (i : Nat) (hi : i < ys.length) (s : St) (hs : ConsInv J ys n a h Wi i s)
    (hu : HeapUpd Wi h s.heap) (hfresh : ∀ j, s.heap.length ≤ j → Wi j) :
    (∃ v' s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.ok v', s') ∧ s'.env = s.env ∧
        HeapUpd Wi s.heap s'.heap ∧ ConsInv J ys n a h Wi (i + 1) s') ∨
    (∃ d w s', yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
        { mode := c.mode, fuel := c.fuel, blk := some Y }) [ys[i]] s = (.error (.brkOut d w), s') ∧ d < Fl ∧
        ∀ E : Env, Q (.brkOut d w) { s' with env := E, frames := s'.frames.tail }) := by
  rcases cons_blk_stepE (Q := fun e s => Q e s ∧ ∃ d w, e = .brkOut d w) (ms := ms) (k := k) (c := c) (Y := Y) hn hn' hfuel hWt hWin hWW hJe hJh
      (fun j hj s v hJ hu hR => (hY j hj s v hJ hu hR).imp id
        (fun ⟨d, w, s', h1, h2, h3⟩ => .inl ⟨d, w, s', h1, h2, fun E => ⟨h3 E, d, w, rfl⟩⟩)) i hi s hs hu hfresh with
    h | ⟨d, w, s', h1, h2, h3⟩ | ⟨cl, m, rv, s', -, hQ⟩
  · exact .inl h
  · exact .inr ⟨d, w, s', h1, h2, fun E => (h3 E).1⟩
  · obtain ⟨-, d, w, he⟩ := hQ []
    cases he

/-- **Enumerator の `each_cons(n) { ... }` の一般形**: 受け手の Enumerator の `%each_pack` が値の列 `ys` を順に渡して
終わるなら、`each_cons(n)`（`0 < n < 2^62`）は、`ys` の長さ `n` の窓 `(ys.drop j).take n` を新しい配列にして `ys.length + 1 - n` 個
順に渡す。利用者のブロックは、呼び出しの後に作った番地を書き換えない（`hWt`）。
中の `%each_pack` の約束は、呼び出す時点のヒープの長さ `L` ごとに受け取る（`enumr_each_slice_stopsG` と同じ形）。`each_cons` は
組み立てかけの窓の配列を呼び出しの時点のヒープの末尾（番地 `L - 1`）に作ってから中の `%each_pack` を（ヒープの長さ `L` で）呼ぶ。
中のブロックが書き換えてよい番地 `Win L` は、利用者のブロックの `W` と、窓の配列（最初の配列 `L - 1` と、中のブロックを呼んだ
時点より後ろに作る配列 `hfresh`）を含む。値の関係 `Rin L` は `seqR ys` より強くてよい。 -/
theorem enumr_each_cons_stopsG {W : Nat → Prop} {Win : Nat → Nat → Prop} {Rin : Nat → Nat → Heap → Value → Prop}
    {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hWin : ∀ L j, Win L j → W j ∨ h.length ≤ j) (hWW : ∀ L j, W j → Win L j)
    (hfirst : ∀ q, h.length ≤ q → Win (q + 1) q)
    (hfresh : ∀ L i H v j, h.length ≤ H.length → Rin L i H v → H.length ≤ j → Win L j)
    (hRin : ∀ L i H v, Rin L i H v → seqR ys i H v)
    (hin : ∀ L, ChunkStopsW (Win L)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (Rin L)) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) h (ys.length + 1 - n) (eachConsR ys n) := by
  intro Y st J Q hst hJe hJh hJ0 hY
  obtain ⟨h1, h2, h3⟩ := hms
  have hpr : enumrEachConsBody.hasProcRet = false := by decide
  have hpr2 : consBlkE.hasProcRet = false := by decide
  have hlt : ¬ ((4611686018427387904 : Int) ≤ (n : Int)) := by omega
  have hn0 : n ≠ 0 := by omega
  dsimp only
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_enumrEachCons]
  simp only [invokeBuiltinO, invokeBlockO, enumMethod]
  simp [enumrEachConsBody, enumSizeArgE, numNotIntE, argErrE, enumrNewE, denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, arrLit, allocO,
    Methods.find?, Expr.hasProcRet, Expr.hasProcRetList, hpr2, cmpA, isAVH, isAV, Value.className, classAncestors, objectTail,
    reservedClassNames, evalBinOp_le, evalBinOp_ge, hlt, hn0,
    withHomeO, selfVal, evalSelf, liftE, denoteArgs_nil, Env.set, Env.lookup, catchRetO, enumR, outOfModelE, bindO]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  simp only [blockM, methodKey]
  simp only [show ("Enumerator" ++ "#" ++ "%each_pack") = "Enumerator#%each_pack" from rfl]
  let q0 := st.heap.length
  let E1 : Env := [("%r", .ref "Array" q0), ("%mixed", .nil), ("%block", .bool true), ("self", .ref "Enumerator" a), ("%a", .int n)]
  let B := yieldBlkO [enumX] [enumX, enumY, cmpVar] (denote (table ms (k + 2)) consBlkE
    { mode := c.mode, fuel := c.fuel, blk := some Y })
  let Q' : Error → St → Prop := fun e s => ∃ d w, e = .brkOut d w ∧ d < st.frames.length ∧
    ∀ E : Env, Q e { s with env := E, frames := s.frames.tail }
  let L := q0 + 1
  have hJ'0 : ConsInv J ys n a h (Win L) 0 (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) := by
    refine ⟨E1, st.frames, st.env, st.heap, [.arr []], q0, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => Nat.le_refl _,
      hst.1, hfirst _ hst.1, ?_, Nat.zero_le _, ?_⟩
    · rw [consPart_zero]; simp [arrGet, q0]
    · rw [show 0 + 1 - n = 0 by omega]; simpa using hJ0
  obtain ⟨r, s', hrun, hcase⟩ := hin L B (St.mk E1 st.out (st.heap ++ [.arr []]) (E1 :: st.frames)) (ConsInv J ys n a h (Win L)) Q'
    (by simp [L, q0]) ((hst.mono (hWW L)).trans (HeapUpd.append _ _ _)) (fun _ _ e hs => hs.env e) (fun _ _ t hs => hs.append t)
    hJ'0
    (fun i hi s v hs hu hR => by
      have hfr : ∀ j, s.heap.length ≤ j → Win L j := fun j hj => hfresh L i s.heap v j hu.1 hR hj
      obtain ⟨_, hv⟩ := hRin L i s.heap v hR
      subst hv
      exact (cons_blk_step hn hn' hfuel hWt (hWin L) (hWW L) hJe hJh hY i hi s hs hu hfr).imp id
        (fun ⟨d, w, s', h1, hd, hQ⟩ => ⟨d, w, s', h1, by simp; omega, fun _ => ⟨d, w, rfl, hd, hQ⟩⟩))
  dsimp only at hrun
  rcases hcase with ⟨x, rfl, he', hu', hJL⟩ | ⟨e, rfl, d, w, rfl, hd, hQ⟩
  · obtain ⟨E, F, E2, H1, t, q, hF, hr, hm, hx, hy, hc, ha, hself, hH, hq1, hq2, hWq, hg, hil, hJ⟩ := hJL
    have hcb := callBlockO_ok (st := St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) hrun hF
    erw [hcb]
    simp [hself]
    refine ⟨_, _, ⟨rfl, rfl⟩, .inl ⟨⟨_, rfl⟩, rfl, heapUpd_tail_iff.1 (hu'.mono (hWin L)), ?_⟩⟩
    have := hJe _ _ st.env (hJh _ _ t hJ)
    rw [hH]; simpa using this
  · have hcb : callBlockO (table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a]
        { c with blk := some B }) (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) =
        (.error (.brkOut d w), popFrameSt (St.mk E1 st.out (st.heap ++ [.arr []]) st.frames) s') := by
      simp only [callBlockO]
      erw [hrun]
      simp [Nat.ne_of_lt hd]
    erw [hcb]
    exact ⟨_, _, rfl, .inr ⟨_, rfl, by simpa [popFrameSt] using hQ (s'.frames.headD E1)⟩⟩

/-- **Enumerator の `each_cons(n) { ... }`**: 受け手の Enumerator の `%each_pack` が値の列 `ys` を順に渡して終わるなら（ブロックが呼び出しの
後ろの番地を書き換えてよい形）、`each_cons(n)`（`0 < n < 2^62`）は、`ys` の長さ `n` の窓 `(ys.drop j).take n` を新しい配列にして
`ys.length + 1 - n` 個順に渡す。利用者のブロックは、呼び出しの後に作った番地を書き換えない（`hWt`）。`enumr_each_cons_stopsG` の系。 -/
theorem enumr_each_cons_stopsW {W : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hin : PackStopsW (fun j => W j ∨ h.length ≤ j)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys)) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) h (ys.length + 1 - n) (eachConsR ys n) :=
  enumr_each_cons_stopsG (Win := fun _ j => W j ∨ h.length ≤ j) (Rin := fun _ => seqR ys) hms hn hn' hfuel hWt
    (fun _ _ h => h) (fun _ _ h => .inl h) (fun _ hq => .inr hq) (fun _ _ _ _ _ hH _ hj => .inr (by omega))
    (fun _ _ _ _ h => h) (fun _ y st J Q _ => hin y st J Q)

/-- **Enumerator の `each_cons(n) { ... }`（中の `%each_pack` が呼び出しの時点のヒープの末尾を守る形）**:
中の `%each_pack` を、ヒープの長さが `L` の状態から呼ぶとき、中のブロックに番地 `L` を書き換えさせなければよい（`reverse_each` の
Enumerator は番地 `L` に作業用の配列を作る）。値を受けるときのヒープは `L` より長い。 -/
theorem enumr_each_cons_stopsL {W : Nat → Prop} {ms : Methods} {k a n : Nat} {c : Ctx} {h : Heap} {ys : List Value}
    (hms : NoDef ms "Enumerator#each_cons&") (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hin : ∀ L, ChunkStopsW (fun j => W j ∨ (h.length ≤ j ∧ j ≠ L))
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (fun i H v => seqR ys i H v ∧ L < H.length)) :
    PackStopsW W (fun y s => table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
      { c with blk := some y } s) h (ys.length + 1 - n) (eachConsR ys n) :=
  enumr_each_cons_stopsG hms hn hn' hfuel hWt (fun _ _ h => h.imp id And.left) (fun _ _ h => .inl h)
    (fun _ hq => .inr ⟨hq, by omega⟩) (fun _ _ _ _ _ hH ⟨_, hL⟩ hj => .inr ⟨by omega, by omega⟩) (fun _ _ _ _ h => h.1) hin

/-! ## Enumerator を受け手にした `each_cons(n)` の Enumerator の `%each_pack` -/

/-- 番地 `b` の Enumerator が、Enumerator（番地 `a`）の `each_cons(n)` を覚えていれば、その `%each_pack` は、受けた値をそのまま
`yield` するブロックをつけて `a` の `each_cons(n)` を呼ぶ。 -/
theorem enumr_cons_pack_unfold {ms : Methods} {k a b : Nat} {n : Int} {fs : List (String × Value)}
    {c : Ctx} {Y : Blk} {st : St} (hms0 : NoDef ms "Enumerator#%each_pack&") (hf : fieldsGet st.heap b = some fs)
    (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a) (hmeth : Env.lookup fs enumrMeth = .sym "each_cons")
    (harg : Env.lookup fs enumrArg = .int n) :
    table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some Y } st =
      blockCallEnd st.env (callBlockO (table ms (k + 3) (blockName "Enumerator#each_cons") [.ref "Enumerator" a, .int n]
        { c with blk := some (fwdBlk (table ms (k + 3)) c [enumX, enumY] Y) })
        { st with env := [("%block", .bool true), ("self", .ref "Enumerator" b)] }) := by
  obtain ⟨h1, h2, h3⟩ := hms0
  rw [table_succ]
  simp only [blockName] at h1 h2 h3 ⊢
  simp [invokeO, h1, h2, h3, procCallName, builtinEnumTarget_pack]
  simp [invokeBuiltinO, invokeBlockO, enumMethod, enumrEachE, Methods.find?]
  have hpr : (Expr.blockGiven.ite
                    ((Expr.ivar enumrMeth).caseWhen (List.map (fun k => [CasePat.sym k.fst]) enumrKinds)
                      (List.map (enumrCallE true) enumrKinds ++ [outOfModelE "Enumerator of this method"]))
                    Expr.self).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  simp [denote, blockGivenM, selfKey, blockMarker, List.lookup, rubym, ivar, ivarO, curRef, ctorKey, hf, hmeth]
  have hcs : caseSelect c.mode (Value.sym "each_cons") (enumrKinds.map (fun k => [CasePat.sym k.fst])) = .ok 11 := by
    cases c.mode <;> rfl
  simp only [hcs, caseO, pickM_denoteList_append _ (enumrKinds.map (enumrCallE true)) _ 11 (by decide)]
  rw [show (enumrKinds.map (enumrCallE true))[11]'_ = enumrCallE true ("each_cons", true, false) from rfl,
    denote_enumrCallE_each_cons _ rfl hf hrecv rfl]
  simp [denote, rubym, ivar, ivarO, curRef, ctorKey, selfKey, hf, hrecv, harg,
    denoteArgs_cons, denoteArgs_nil, List.lookup]
  rw [sendBlock_ref _ _ (by decide) (by decide) (by decide)]
  rfl

/-- **Enumerator を受け手にした `each_cons(n)` の Enumerator の `%each_pack`**: 番地 `b` の Enumerator が Enumerator（番地 `a`）の
`each_cons(n)` を覚えていて、`a` の `%each_pack` が値の列 `ys` を順に渡すなら（ブロックが呼び出しの後ろの番地を書き換えてよい形）、
`b` の `%each_pack` は `ys` の長さ `n` の窓を新しい配列にして順に渡す。 -/
theorem enumr_cons_enumr_packStopsW {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Enumerator#each_cons&") (hbW : ¬ W b)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hin : PackStopsW (fun j => W j ∨ h.length ≤ j)
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      h ys.length (seqR ys)) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      h (ys.length + 1 - n) (eachConsR ys n) :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) (enumr_each_cons_stopsW hms1 hn hn' hfuel hWt hin)
    (fun Y st hst => enumr_cons_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-- `enumr_cons_enumr_packStopsW` の、`a` の `%each_pack` の約束を呼び出しの時点のヒープの長さ `L` ごとに受け取る形（
`a` が `reverse_each` の Enumerator のとき）。 -/
theorem enumr_cons_enumr_packStopsL {W : Nat → Prop} {ms : Methods} {k a b n : Nat} {fs : List (String × Value)} {c : Ctx}
    {h : Heap} {ys : List Value}
    (hms0 : NoDef ms "Enumerator#%each_pack&") (hms1 : NoDef ms "Enumerator#each_cons&") (hbW : ¬ W b)
    (hWt : ∀ j, h.length ≤ j → ¬ W j)
    (hf : fieldsGet h b = some fs) (hrecv : Env.lookup fs enumrRecv = .ref "Enumerator" a)
    (hmeth : Env.lookup fs enumrMeth = .sym "each_cons") (harg : Env.lookup fs enumrArg = .int n)
    (hn : 0 < n) (hn' : n < 2 ^ 62) (hfuel : ys.length < c.fuel)
    (hin : ∀ L, ChunkStopsW (fun j => W j ∨ (h.length ≤ j ∧ j ≠ L))
      (fun y s => table ms (k + 2) (blockName "Enumerator#%each_pack") [.ref "Enumerator" a] { c with blk := some y } s)
      (fun s => s.heap.length = L) h ys.length (fun i H v => seqR ys i H v ∧ L < H.length)) :
    PackStopsW W (fun y s => table ms (k + 4) (blockName "Enumerator#%each_pack") [.ref "Enumerator" b] { c with blk := some y } s)
      h (ys.length + 1 - n) (eachConsR ys n) :=
  packStopsW_layer (ls := [enumX, enumY]) (table ms (k + 3)) c
    (fun E v hx hls => restore_xy_set hx (hls "%y" (by simp [enumY])) v) (enumr_each_cons_stopsL hms1 hn hn' hfuel hWt hin)
    (fun Y st hst => enumr_cons_pack_unfold hms0 (hst.fieldsGet hbW hf) hrecv hmeth harg) ⟨rfl, rfl, by simp [enumX, enumY]⟩

/-! ## `n.times.each_cons(m)` の `next` -/

/-- `n.times.each_cons(m)` の Enumerator（番地 `b`）の `%each_pack` と `%next_ok` は、`next`・`peek` の前提（深さ 2）を満たす。 -/
theorem times_cons_src {ms : Methods} {a b m : Nat} {N : Int} {fsa : List (String × Value)} {c : Ctx} {h : Heap}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_cons&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hO : EnumObj h b (.ref "Enumerator" a) (.sym "each_cons") (.int m))
    (hfa : fieldsGet h a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N) (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hfuel : (timesVals N).length < c.fuel) :
    PackSeqR ms c h b 2 ((timesVals N).length + 1 - m) (eachConsR (timesVals N) m) ∧ NextOkNilD ms h b 2 := by
  obtain ⟨fs, hf, hrecv, hmeth, harg⟩ := hO
  have hal : a < h.length := fieldsGet_lt hfa
  refine ⟨packSeqR_of_stopsW (fun k => ?_), ?_⟩
  · exact enumr_cons_enumr_packStopsW (k := k) (hms _ (by decide)) hms1 (fun h => h) (fun _ _ h => h) hf hrecv hmeth harg hm
      hm' hfuel (times_packStopsW hms (fun h => h.elim id (by omega)) hfa hra hma hfuel)
  · exact chain_nextOkNil (.inr (.inl rfl)) hms hf hrecv hmeth
      (nextOkNilD_mono (nextOkNilD_of (plain_nextOkNil hms hfa hra rfl rfl rfl rfl)) 1)
      (fun k c st hst => restartable_int (k := k + 1) hms2 (hst ▸ hfa) hra)

/-- **`n.times.each_cons(m)` の `next`**: 番地 `b` の Enumerator が `n.times` の Enumerator（番地 `a`）の `each_cons(m)` を覚え、
次に返す位置が `i`（`peek` で覚えた値がない）で、`i` が窓の数より小さければ、`next` は `i` 番目の窓 `[i, …, i + m - 1]` の
新しい配列を返し、位置を `i + 1` に進める（ほかの番地は、末尾に足すほかは変えない）。 -/
theorem times_cons_next {ms : Methods} {k a b m i : Nat} {N : Int} {fsa : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_cons&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hE : EnumSt st.heap b (.ref "Enumerator" a) (.sym "each_cons") (.int m) i none)
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hil : i < (timesVals N).length + 1 - m) (hfuel : (timesVals N).length < c.fuel)
    (hmode : c.mode = .cruby ∨ (timesVals N).length + 1 - m < 9223372036854775807) :
    ∃ q t st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" b] c st = (.ok (.ref "Array" q), st') ∧
      arrGet (st.heap ++ t) q = some (((timesVals N).drop i).take m) ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumSt st'.heap b (.ref "Enumerator" a) (.sym "each_cons") (.int m) (i + 1) none ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ b → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_cons_src hms hms1 hms2 hE.obj hfa hra hma hm hm' hfuel
  obtain ⟨v, t, st', h1, ⟨q, rfl, hq⟩, rest⟩ := enum_next_r (k := k) hms hE hpack hok hil hmode
  exact ⟨q, t, st', h1, hq, rest⟩

/-- **最後まで回った `n.times.each_cons(m)` の `next`**: 位置 `i` が窓の数以上なら、`next` は StopIteration を起こし、終わった印を立てる。 -/
theorem times_cons_next_end {ms : Methods} {k a b m i : Nat} {N : Int} {fsa : List (String × Value)} {c : Ctx} {st : St}
    (hms : EnumrFree ms) (hms1 : NoDef ms "Enumerator#each_cons&") (hms2 : NoDef ms "Enumerator#%restartable")
    (hE : EnumSt st.heap b (.ref "Enumerator" a) (.sym "each_cons") (.int m) i none)
    (hfa : fieldsGet st.heap a = some fsa) (hra : Env.lookup fsa enumrRecv = .int N)
    (hma : Env.lookup fsa enumrMeth = .sym "times")
    (hm : 0 < m) (hm' : m < 2 ^ 62) (hil : (timesVals N).length + 1 - m ≤ i) (hfuel : (timesVals N).length < c.fuel)
    (hmode : c.mode = .cruby ∨ (timesVals N).length + 1 - m < 9223372036854775807) :
    ∃ t res st', table ms (k + 5) "Enumerator#next" [.ref "Enumerator" b] c st =
        (.error (.exc "StopIteration" "iteration reached an end" res), st') ∧
      st'.env = st.env ∧ st'.out = st.out ∧ st'.frames = st.frames ∧
      EnumDone st'.heap b (.ref "Enumerator" a) (.sym "each_cons") (.int m) ∧ enumResultOf st'.heap b = res ∧
      st'.heap.length = (st.heap ++ t).length ∧ ∀ p, p ≠ b → st'.heap[p]? = (st.heap ++ t)[p]? := by
  obtain ⟨hpack, hok⟩ := times_cons_src hms hms1 hms2 hE.obj hfa hra hma hm hm' hfuel
  exact enum_next_end_r (k := k) hms hE hpack hok hil hmode

end SpinelSem
