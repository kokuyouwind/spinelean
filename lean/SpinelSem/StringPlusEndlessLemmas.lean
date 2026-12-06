import SpinelSem.StringPlusStepLemmas
import SpinelSem.EndlessStepLemmas

/-!
# 段階121: 終わりのない String の Range の String の幅の `step`（`break` で抜ける形）

docs/decisions/2026-12-07-string-plus-endless.md。段階119 で意味論に入れた `(b..).step(t) { ... }`（`t` は String。CRuby 4.0.4 の
`range_step` の `+` で進む枝で、終わりがないので止まらない）の一般の仕様。終わりのある形（段階120、`str_plus_step_inv`）と違って
繰り返しは自分では終わらないので、ブロックが `break` で抜けるところまでを言う。

- `strPlusNext_endless`: 終わりがなければ `i` 番目の値は必ず `plusStr b t i`（幅が空でも同じ値を渡し続ける）
- `str_plus_step_inf_breaks`: ブロックが `N` 回目より前は成功して不変条件を進め、`N` 回目までのどこかで `break v` で抜ければ、
  呼び出しは `v` を返す（上限は `N` より大きいこと）。終わりのない `a.step(nil, s)` の `inf_step_breaks` と同じ形
-/

namespace SpinelSem

/-- 終わりのない String の Range の String の幅の `step` は、`i` 番目に `plusStr b t i` を渡す。 -/
theorem strPlusNext_endless (b t : String) (x : Bool) (i : Nat) (s : St) :
    strPlusNext b t none x i s = some (.str (plusStr b t i)) := rfl

/-- 終わりのない String の Range の String の幅の `step { ... }` は `strPlusNext` を `blockLoop` で回す。 -/
theorem blockSendO_srange_plus_inf (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (a t : String)
    (x : Bool) (st : St) : blockSendO mode blk bound (.frange (.str a) .nil x) "step" [.str t] st =
      catchBrkO (blockLoop blk (strPlusNext a t none x) 0 bound st)
        (fun _ st' => (.ok (.frange (.str a) .nil x), st')) := rfl

/-- 終わりのない String の Range の String の幅の `step { ... }` の呼び出しは `blockSendO_srange_plus_inf` の形。 -/
theorem sendBlock_srange_plus_inf (call : Callee) (a t : String) (x : Bool) (blk : Block) :
    sendBlock call (.frange (.str a) .nil x) "step" [.str t] blk c st =
      catchBrkO (blockLoop (fun ws s => blk.run ws c s) (strPlusNext a t none x) 0 c.fuel st)
        (fun _ st' => (.ok (.frange (.str a) .nil x), st')) := by
  rw [sendBlock_frange (hb := frangeBlockFallback_str_step a _), blockSendO_srange_plus_inf]

/-- **ブロックつきの終わりのない `(b..).step(t) { ... }`（`break` で止める）**: ブロックが `i < N` 回目は成功して `I` を保ち、
`N` 回目までのどこかで `break v` で抜ければ、呼び出しは `v` を返して `Q v` で終わる（上限は `N` より大きいこと）。
`i` 回目にブロックに渡す値は `plusStr b t i`。 -/
theorem str_plus_step_inf_breaks {mode : IntMode} {blk : List Value → St → Outcome Value} {b t : String} {x : Bool}
    {bound : Nat} {st : St} (I : Nat → St → Prop) (Q : Value → St → Prop) (N : Nat)
    (hstep : ∀ i s, i ≤ N → I i s →
      (i < N ∧ ∃ v s', blk [.str (plusStr b t i)] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ v s', blk [.str (plusStr b t i)] s = (.error (.brk v), s') ∧ Q v s'))
    (hbound : N < bound) (h0 : I 0 st) :
    ∃ v s', blockSendO mode blk bound (.frange (.str b) .nil x) "step" [.str t] st = (.ok v, s') ∧ Q v s' := by
  let Q' : Error → St → Prop := fun e s' => ∃ v, e = .brk v ∧ Q v s'
  have hstep' : ∀ i s, i ≤ N → I i s →
      (i < N ∧ ∃ v s', blk [.str (plusStr b t i)] s = (.ok v, s') ∧ I (i + 1) s') ∨
      (∃ e s', blk [.str (plusStr b t i)] s = (.error e, s') ∧ Q' e s') := by
    intro i s hi hI
    rcases hstep i s hi hI with h | ⟨v, s', h1, hQ⟩
    · exact .inl h
    · exact .inr ⟨_, s', h1, v, rfl, hQ⟩
  obtain ⟨e, s', hl, v, rfl, hQ⟩ := blockLoop_endless_stops (f := fun i : Nat => .str (plusStr b t i))
    (strPlusNext_endless b t x) I Q' N hstep' bound 0 st (by omega) (by omega) h0
  exact ⟨v, s', by rw [blockSendO_srange_plus_inf, hl]; rfl, hQ⟩

end SpinelSem
