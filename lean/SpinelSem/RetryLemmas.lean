import SpinelSem.ExcLemmas

/-!
# rescue の else と retry を使う仕様の証明の補題

docs/decisions/2026-12-02-struct-retry.md。`begin body rescue ... else els end` と、節の本体に `retry` を書いた
`begin ... rescue ... end` は、読める Lean のコードでは `rescueExM`（中身は繰り返し `rescueLoop`）になる。
繰り返しの上限は while と同じく文脈の fuel（`c.fuel`）で、本体からやり直すたびに1つ減る。

- `rescueLoop_ok`: 本体が正常に終われば、`else` の節（なければ本体の値）
- `rescueLoop_caught`: 本体が例外で止まり、変数を受けない節が捕まえて、節の本体が `retry` でなく終われば、その結果
- `rescueLoop_retry`: 同じく、節の本体が `retry` で終われば、上限を1つ減らして本体からやり直す
- `rescueLoop_uncaught`: どの節も捕まえなければ、その例外
-/

namespace SpinelSem

variable {c : Ctx} {st : St}

theorem rescueExM_run (body : RubyM Value) (arms : List RescueArm) (hs : List (RubyM Value)) (els : RubyM Value) (he : Bool) :
    rescueExM body arms hs els he c st = rescueLoop body arms hs els he c c.fuel st := rfl

theorem retryM_run : (retryM : RubyM Value) c st = (.error .retry, st) := rfl

@[simp] theorem retryO_retry (k : St → Outcome Value) (s : St) : retryO (.error .retry, s) k = k s := rfl
@[simp] theorem retryO_ok (v : Value) (k : St → Outcome Value) (s : St) : retryO (.ok v, s) k = (.ok v, s) := rfl
@[simp] theorem retryO_exc (cls msg : String) (rv : Value) (k : St → Outcome Value) (s : St) :
    retryO (.error (.exc cls msg rv), s) k = (.error (.exc cls msg rv), s) := rfl

theorem rescueLoop_succ (body : RubyM Value) (arms : List RescueArm) (hs : List (RubyM Value)) (els : RubyM Value)
    (he : Bool) (i : Nat) :
    rescueLoop body arms hs els he c (i + 1) st =
      rescueExO c.mode arms (body c st) (fun j s => pickM hs j c s) (fun v s => if he then els c s else (.ok v, s))
        (fun s => rescueLoop body arms hs els he c i s) := rfl

/-- 本体が正常に終われば、`else` の節（`he = false` なら本体の値）。 -/
theorem rescueLoop_ok {body : RubyM Value} {arms : List RescueArm} {hs : List (RubyM Value)} {els : RubyM Value}
    {he : Bool} {i : Nat} {v : Value} {s : St} (h : body c st = (.ok v, s)) :
    rescueLoop body arms hs els he c (i + 1) st = if he then els c s else (.ok v, s) := by
  simp only [rescueLoop_succ, h, rescueExO]

/-- 本体が例外で止まり、変数を受けない `i` 番目の節が捕まえて、節の本体の結果が `retry` でなければ、その結果。 -/
theorem rescueLoop_caught {body : RubyM Value} {arms : List RescueArm} {hs : List (RubyM Value)} {els : RubyM Value}
    {he : Bool} {n j : Nat} {cls msg : String} {rv : Value} {s : St} {r : Outcome Value}
    (h : body c st = (.error (.exc cls msg rv), s)) (hsel : rescueSelect s.heap cls arms = some (j, none))
    (hov : (c.mode = .spinel ∧ cls = "RangeError" ∧ msg.startsWith "integer overflow" = true) = False)
    (hh : pickM hs j c s = r) (hr : r.1 ≠ .error .retry) :
    rescueLoop body arms hs els he c (n + 1) st = r := by
  have hov := overflow_perm_eq hov
  simp only [rescueLoop_succ, h, rescueExO, rescueO, hsel, hov, ite_false, hh]
  rcases r with ⟨e | v, s'⟩
  · cases e <;> first | rfl | exact absurd rfl hr
  · rfl

/-- 本体が例外で止まり、変数を受けない `i` 番目の節が捕まえて、節の本体が `retry` で終われば、上限を1つ減らしてやり直す。 -/
theorem rescueLoop_retry {body : RubyM Value} {arms : List RescueArm} {hs : List (RubyM Value)} {els : RubyM Value}
    {he : Bool} {n j : Nat} {cls msg : String} {rv : Value} {s s' : St}
    (h : body c st = (.error (.exc cls msg rv), s)) (hsel : rescueSelect s.heap cls arms = some (j, none))
    (hov : (c.mode = .spinel ∧ cls = "RangeError" ∧ msg.startsWith "integer overflow" = true) = False)
    (hh : pickM hs j c s = (.error .retry, s')) :
    rescueLoop body arms hs els he c (n + 1) st = rescueLoop body arms hs els he c n s' := by
  have hov := overflow_perm_eq hov
  simp only [rescueLoop_succ, h, rescueExO, rescueO, hsel, hov, ite_false, hh, retryO_retry]

/-- どの節も捕まえなければ、その例外。 -/
theorem rescueLoop_uncaught {body : RubyM Value} {arms : List RescueArm} {hs : List (RubyM Value)} {els : RubyM Value}
    {he : Bool} {n : Nat} {cls msg : String} {rv : Value} {s : St}
    (h : body c st = (.error (.exc cls msg rv), s)) (hsel : rescueSelect s.heap cls arms = none) :
    rescueLoop body arms hs els he c (n + 1) st = (.error (.exc cls msg rv), s) := by
  simp only [rescueLoop_succ, h, rescueExO, rescueO, hsel]

end SpinelSem
