import SpinelSem.StringRangeStepLemmas

/-!
# 段階122: String の Range の整数の幅の `step` を `break` で抜ける形（終わりのない Range を含む）

docs/decisions/2026-12-07-string-step-endless.md。段階119 で意味論に入れた `(b..e).step(k) { ... }`・`(b..).step(k) { ... }`
（CRuby 4.0.4 の `range_step` の String の枝。`rb_str_upto_each`・`rb_str_upto_endless_each` の要素を `k` 個ごとに渡す）で、
ブロックが `break` などで途中で抜ける形の一般の仕様。終わりのない Range は自分では止まらないので、こちらの形でしか言えない。

- `StrWalk.pre`: 状態から先頭の `n` 個に渡す文字列（`n` 個より前に終わるか対象外になれば none）
- `walkEveryLoop_stops`・`strStepO_breaks`: 渡す並び `ss` から `k` 個ごとに取った並びの `N` 番目までのどこかでブロックが失敗すれば、
  繰り返しはその失敗で止まる。`break v` なら呼び出しは `v` を返す
- `str_step_breaks`: 先頭の `N * k + 1` 個が `f 0, f 1, ...` なら、`i` 回目にブロックに渡すのは `f (i * k)`
- `num_pre`・`succ_pre`・`strWalkInit_*_endless`: 終わりのない Range の並び（数字だけなら `padNum w (b + i)`、ほかは `succ` を重ねた値）
- `num_step_inf_breaks`・`succ_step_inf_breaks`: 終わりのない `(b..).step(k)` の `break` で抜ける形
-/

namespace SpinelSem

/-- 状態 `w` から先頭の `n` 個に渡す文字列（`n` 個より前に終わるか、意味論の対象外になれば none）。 -/
def StrWalk.pre : StrWalk → Nat → Option (List String)
  | _, 0 => some []
  | w, n + 1 =>
    match w.step with
    | .ok (some (s, w')) => (w'.pre n).map (s :: ·)
    | _ => none

/-- **整数の幅の `step` の繰り返しが途中で止まる形**: 状態 `w` の先頭の並びを `ss` とする（上限 `n` は `ss` の長さより大きい）。
数えが `d + 1` のとき `ss` から `pickEvery k d` で取った並びの `j` 番目で、ブロックが成功して `I (i + j + 1)` を保つ（最後の要素では
成功しない）か、失敗して `Q` で止まれば、繰り返しはその失敗で止まる。 -/
theorem walkEveryLoop_stops {blk : List Value → St → Outcome Value} (k : Nat) (hk : 1 ≤ k) (I : Nat → St → Prop)
    (Q : Error → St → Prop) : ∀ (ss : List String) (n : Nat) (w : StrWalk) (d i : Nat) (st : St),
      w.pre ss.length = some ss → ss.length < n →
      (∀ j (hj : j < (pickEvery k d ss).length) s, I (i + j) s →
        (j + 1 < (pickEvery k d ss).length ∧
          ∃ v s', blk [.str (pickEvery k d ss)[j]] s = (.ok v, s') ∧ I (i + j + 1) s') ∨
        (∃ e s', blk [.str (pickEvery k d ss)[j]] s = (.error e, s') ∧ Q e s')) →
      0 < (pickEvery k d ss).length → I i st →
      ∃ e s', walkEveryLoop blk k w ((d : Int) + 1) n st = (.error e, s') ∧ Q e s'
  | [], _, _, _, _, _, _, _, _, hpos, _ => by simp at hpos
  | s :: ss, n, w, d, i, st, hp, hn, hstep, hpos, h0 => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    simp only [List.length_cons, StrWalk.pre] at hp
    cases hw : w.step with
    | error e => simp [hw] at hp
    | ok o =>
      cases o with
      | none => simp [hw] at hp
      | some p =>
        obtain ⟨s0, w'⟩ := p
        simp only [hw, Option.map_eq_some_iff, List.cons.injEq] at hp
        obtain ⟨ss', hv, rfl, rfl⟩ := hp
        cases d with
        | zero =>
          rcases hstep 0 (by simp [pickEvery]) st (by simpa using h0) with ⟨hlt, v, s1, hb, h1⟩ | ⟨e, s1, hb, hQ⟩
          · have hstep' : ∀ j (hj : j < (pickEvery k (k - 1) ss').length) s', I (i + 1 + j) s' →
                (j + 1 < (pickEvery k (k - 1) ss').length ∧
                  ∃ v s'', blk [.str (pickEvery k (k - 1) ss')[j]] s' = (.ok v, s'') ∧ I (i + 1 + j + 1) s'') ∨
                (∃ e s'', blk [.str (pickEvery k (k - 1) ss')[j]] s' = (.error e, s'') ∧ Q e s'') := by
              intro j hj s' hI
              have := hstep (j + 1) (by simp [pickEvery]; omega) s'
                (by rw [show i + (j + 1) = i + 1 + j by omega]; exact hI)
              simpa [pickEvery, show i + (j + 1) + 1 = i + 1 + j + 1 by omega] using this
            obtain ⟨e, s2, hl, hQ⟩ := walkEveryLoop_stops k hk I Q ss' n w' (k - 1) (i + 1) s1 hv
              (by simp at hn; omega) hstep' (by simp [pickEvery] at hlt; omega) (by simpa using h1)
            have hkk : ((k - 1 : Nat) : Int) + 1 = (k : Int) := by omega
            rw [hkk] at hl
            simp only [pickEvery, List.getElem_cons_zero] at hb
            exact ⟨e, s2, by simp [walkEveryLoop, hw, hb, hl], hQ⟩
          · simp only [pickEvery, List.getElem_cons_zero] at hb
            exact ⟨e, s1, by simp [walkEveryLoop, hw, hb], hQ⟩
        | succ d =>
          have hstep' : ∀ j (hj : j < (pickEvery k d ss').length) s', I (i + j) s' →
              (j + 1 < (pickEvery k d ss').length ∧
                ∃ v s'', blk [.str (pickEvery k d ss')[j]] s' = (.ok v, s'') ∧ I (i + j + 1) s'') ∨
              (∃ e s'', blk [.str (pickEvery k d ss')[j]] s' = (.error e, s'') ∧ Q e s'') := by
            simpa [pickEvery] using hstep
          obtain ⟨e, s2, hl, hQ⟩ := walkEveryLoop_stops k hk I Q ss' n w' d i st hv (by simp at hn; omega) hstep'
            (by simpa [pickEvery] using hpos) h0
          have hc : ((d + 1 : Nat) : Int) + 1 - 1 = (d : Int) + 1 := by omega
          refine ⟨e, s2, ?_, hQ⟩
          simp only [walkEveryLoop, hw, hc, hl]
          split
          · omega
          · rfl

/-- **String の Range の整数の幅 `k` の `step` を `break` で抜ける形**: 最初の状態 `w` の先頭の並びを `ss` とし（上限は `ss` の長さより
大きい）、`ss` から `k` 個ごとに取った並び（`pickEvery k 0 ss`）の `j` 番目で、ブロックが成功して不変条件を進める（最後の要素では
成功しない）か、`break v` で抜けて `Q v` なら、呼び出しは `v` を返して `Q v` で終わる。 -/
theorem strStepO_breaks {blk : List Value → St → Outcome Value} {bound : Nat} {recv : Value} {b : String} {e : Option String}
    {x : Bool} {k : Nat} {st : St} {w : StrWalk} {ss : List String} (I : Nat → St → Prop) (Q : Value → St → Prop) (hk : 1 ≤ k)
    (hfix : fixnumOk k = true) (hw : strWalkInit b e x = .ok w) (hp : w.pre ss.length = some ss) (hn : ss.length < bound)
    (hpos : 0 < (pickEvery k 0 ss).length)
    (hstep : ∀ j (hj : j < (pickEvery k 0 ss).length) s, I j s →
      (j + 1 < (pickEvery k 0 ss).length ∧ ∃ v s', blk [.str (pickEvery k 0 ss)[j]] s = (.ok v, s') ∧ I (j + 1) s') ∨
      (∃ v s', blk [.str (pickEvery k 0 ss)[j]] s = (.error (.brk v), s') ∧ Q v s'))
    (h0 : I 0 st) : ∃ v s', strStepO blk bound recv b e x k st = (.ok v, s') ∧ Q v s' := by
  let Q' : Error → St → Prop := fun e s' => ∃ v, e = .brk v ∧ Q v s'
  have hstep' : ∀ j (hj : j < (pickEvery k 0 ss).length) s, I (0 + j) s →
      (j + 1 < (pickEvery k 0 ss).length ∧
        ∃ v s', blk [.str (pickEvery k 0 ss)[j]] s = (.ok v, s') ∧ I (0 + j + 1) s') ∨
      (∃ e s', blk [.str (pickEvery k 0 ss)[j]] s = (.error e, s') ∧ Q' e s') := by
    intro j hj s hI
    rw [Nat.zero_add] at hI ⊢
    rcases hstep j hj s hI with h | ⟨v, s', h1, hQ⟩
    · exact .inl h
    · exact .inr ⟨_, s', h1, v, rfl, hQ⟩
  obtain ⟨e', s', hl, v, rfl, hQ⟩ := walkEveryLoop_stops k hk I Q' ss bound w 0 0 st hp hn hstep' hpos h0
  have hl' : walkEveryLoop blk k w 1 bound st = (.error (.brk v), s') := by simpa using hl
  exact ⟨v, s', by simp [strStepO, hfix, hw, hl', catchBrkO], hQ⟩

/-- 並び `(List.range (N * k + 1)).map f` から `k` 個ごとに取ると `N + 1` 個で、`j` 番目は `f (j * k)`。 -/
theorem pickEvery_range (f : Nat → String) (k N : Nat) (hk : 1 ≤ k) :
    (pickEvery k 0 ((List.range (N * k + 1)).map f)).length = N + 1 ∧
    ∀ j (hj : j < (pickEvery k 0 ((List.range (N * k + 1)).map f)).length),
      (pickEvery k 0 ((List.range (N * k + 1)).map f))[j] = f (j * k) := by
  have hlen : (pickEvery k 0 ((List.range (N * k + 1)).map f)).length = N + 1 := by
    rw [pickEvery_length k hk _ 0 (by omega)]
    simp only [List.length_map, List.length_range]
    rw [show N * k + 1 + k - 1 - 0 = (N + 1) * k by rw [Nat.succ_mul]; omega, Nat.mul_div_cancel _ (by omega)]
  refine ⟨hlen, fun j hj => ?_⟩
  obtain ⟨h, he⟩ := getElem_pickEvery k hk _ 0 j (by omega) hj
  simp [he]

/-- **String の Range の整数の幅 `k` の `step` を `break` で抜ける形（値の関数で）**: 最初の状態 `w` の先頭の `N * k + 1` 個が
`f 0, f 1, ...` なら（上限はそれより大きい）、ブロックが `i < N` 回目は成功して `I` を保ち、`N` 回目までのどこかで `break v` で
抜ければ、呼び出しは `v` を返して `Q v` で終わる。`i` 回目にブロックに渡すのは `f (i * k)`。 -/
theorem str_step_breaks {blk : List Value → St → Outcome Value} {bound : Nat} {recv : Value} {b : String} {e : Option String}
    {x : Bool} {k : Nat} {st : St} {w : StrWalk} (f : Nat → String) (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat)
    (hk : 1 ≤ k) (hfix : fixnumOk k = true) (hw : strWalkInit b e x = .ok w)
    (hp : w.pre (N * k + 1) = some ((List.range (N * k + 1)).map f)) (hn : N * k + 1 < bound)
    (hstep : ∀ i s, i ≤ N → I i s →
      (i < N ∧ ∃ v s', blk [.str (f (i * k))] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ v s', blk [.str (f (i * k))] s = (.error (.brk v), s') ∧ Q v s'))
    (h0 : I 0 st) : ∃ v s', strStepO blk bound recv b e x k st = (.ok v, s') ∧ Q v s' := by
  obtain ⟨hlen, hget⟩ := pickEvery_range f k N hk
  refine strStepO_breaks (ss := (List.range (N * k + 1)).map f) I Q hk hfix hw (by simpa using hp) (by simpa using hn)
    (by omega) (fun j hj s hI => ?_) h0
  rw [hget j hj]
  rcases hstep j s (by omega) hI with ⟨hlt, h⟩ | h
  · exact .inl ⟨by omega, h⟩
  · exact .inr h

/-! ## 終わりのない Range の並び -/

/-- **数字だけの始まりの終わりのない Range の並び**: `b` から1ずつ進めて `w` 桁に 0 で埋めた文字列。 -/
theorem num_pre (w : Nat) (x : Bool) : ∀ (m : Nat) (b : Int),
    (StrWalk.num b none w x).pre m = some ((List.range m).map fun i : Nat => padNum w (b + (i : Int)))
  | 0, _ => rfl
  | m + 1, b => by
    simp only [StrWalk.pre, StrWalk.step, num_pre w x m (b + 1), Option.map_some]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 2
    · simp
    · apply List.map_congr_left
      intro i _
      simp only [Function.comp]
      congr 1
      omega

/-- **ほかの始まりの終わりのない Range の並び**: `f 0` から始め、`i < m` 回目まで `f i` の `succ` が空でない `f (i + 1)` なら、
先頭の `m` 個は `f 0, ..., f (m - 1)`。 -/
theorem succ_pre (f : Nat → String) (x : Bool) : ∀ (m o : Nat),
    (∀ i < m, strSucc (f (o + i)) = some (f (o + i + 1)) ∧ (f (o + i + 1)).isEmpty = false) →
    (StrWalk.succ (f o) none x).pre m = some ((List.range m).map fun i => f (o + i))
  | 0, _, _ => rfl
  | m + 1, o, h => by
    obtain ⟨hs, hne⟩ := h 0 (by omega)
    have ih := succ_pre f x m (o + 1) (fun i hi => by
      have := h (i + 1) (by omega)
      rw [show o + (i + 1) = o + 1 + i by omega] at this
      exact this)
    simp only [Nat.add_zero] at hs hne
    simp only [StrWalk.pre, StrWalk.step, hs, hne, Bool.false_eq_true, ↓reduceIte, ih, Option.map_some]
    rw [List.range_succ_eq_map, List.map_cons, List.map_map]
    congr 2
    simp only [List.map_inj_left, List.mem_range, Function.comp]
    intro a _
    congr 1
    omega

/-- `rb_str_upto_endless_each` の場合分け: 始まりが数字だけなら、数で進める（始まりの桁数に 0 で埋める）。 -/
theorem strWalkInit_num_endless (b : String) (x : Bool) (h : allDigits b.toList = true) :
    strWalkInit b none x = .ok (.num (digitsVal b.toList) none b.length x) := by
  simp [strWalkInit, h]

/-- `rb_str_upto_endless_each` の場合分け: 始まりが数字だけでなければ、`succ` で進める。 -/
theorem strWalkInit_succ_endless (b : String) (x : Bool) (h : allDigits b.toList = false) :
    strWalkInit b none x = .ok (.succ b none x) := by
  simp [strWalkInit, h]

/-! ## 呼び出しの形 -/

/-- 終わりのない String の Range の整数の幅の `step` は `strStepO` で回す。 -/
theorem blockSendO_srange_step_inf (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (a : String)
    (x : Bool) (k : Int) (st : St) : blockSendO mode blk bound (.frange (.str a) .nil x) "step" [.int k] st =
      strStepO blk bound (.frange (.str a) .nil x) a none x k st := rfl

/-- 終わりのない String の Range の整数の幅の `step { ... }` の呼び出しは `strStepO`。 -/
theorem sendBlock_srange_step_inf (call : Callee) (a : String) (x : Bool) (k : Int) (blk : Block) :
    sendBlock call (.frange (.str a) .nil x) "step" [.int k] blk c st =
      strStepO (fun ws s => blk.run ws c s) c.fuel (.frange (.str a) .nil x) a none x k st := by
  rw [sendBlock_frange (hb := frangeBlockFallback_str_step a _), blockSendO_srange_step_inf]

/-- **数字だけの始まりの終わりのない `(b..).step(k) { ... }`（`break` で止める）**: `i` 回目にブロックに渡すのは、`b` の数に
`i * k` を足して `b` の桁数に 0 で埋めた文字列。ブロックが `i < N` 回目は成功して `I` を保ち、`N` 回目までのどこかで `break v` で
抜ければ、呼び出しは `v` を返す（上限は `N * k + 1` より大きいこと）。 -/
theorem num_step_inf_breaks {blk : List Value → St → Outcome Value} {bound : Nat} {b : String} {x : Bool} {k : Nat} {st : St}
    (hd : allDigits b.toList = true) (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat) (hk : 1 ≤ k)
    (hfix : fixnumOk k = true) (hn : N * k + 1 < bound)
    (hstep : ∀ i s, i ≤ N → I i s →
      (i < N ∧ ∃ v s', blk [.str (padNum b.length (digitsVal b.toList + ((i * k : Nat) : Int)))] s = (.ok v, s') ∧
        I (i + 1) s') ∨
      (∃ v s', blk [.str (padNum b.length (digitsVal b.toList + ((i * k : Nat) : Int)))] s = (.error (.brk v), s') ∧ Q v s'))
    (h0 : I 0 st) :
    ∃ v s', blockSendO mode blk bound (.frange (.str b) .nil x) "step" [.int k] st = (.ok v, s') ∧ Q v s' := by
  rw [blockSendO_srange_step_inf]
  exact str_step_breaks (fun i : Nat => padNum b.length (digitsVal b.toList + (i : Int))) I Q N hk hfix
    (strWalkInit_num_endless b x hd) (num_pre _ _ _ _) hn hstep h0

/-- **ほかの始まりの終わりのない `(b..).step(k) { ... }`（`break` で止める）**: `f 0 = b` から `succ` を重ねた値を `f` とする
（`N * k` 回目まで `succ` が空でない値を返すこと）。`i` 回目にブロックに渡すのは `f (i * k)`。 -/
theorem succ_step_inf_breaks {blk : List Value → St → Outcome Value} {bound : Nat} {b : String} {x : Bool} {k : Nat} {st : St}
    (hd : allDigits b.toList = false) (f : Nat → String) (hf0 : f 0 = b) (N : Nat)
    (hsucc : ∀ i < N * k + 1, strSucc (f i) = some (f (i + 1)) ∧ (f (i + 1)).isEmpty = false)
    (I : Nat → St → Prop) (Q : Value → St → Prop) (hk : 1 ≤ k) (hfix : fixnumOk k = true) (hn : N * k + 1 < bound)
    (hstep : ∀ i s, i ≤ N → I i s →
      (i < N ∧ ∃ v s', blk [.str (f (i * k))] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ v s', blk [.str (f (i * k))] s = (.error (.brk v), s') ∧ Q v s'))
    (h0 : I 0 st) :
    ∃ v s', blockSendO mode blk bound (.frange (.str b) .nil x) "step" [.int k] st = (.ok v, s') ∧ Q v s' := by
  rw [blockSendO_srange_step_inf]
  have hp := succ_pre f x (N * k + 1) 0 (by simpa using hsucc)
  rw [hf0] at hp
  exact str_step_breaks f I Q N hk hfix (strWalkInit_succ_endless b x hd) (by simpa using hp) hn hstep h0

end SpinelSem
