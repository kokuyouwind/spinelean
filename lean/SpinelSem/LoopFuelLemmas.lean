import SpinelSem.EnumNextLemmas

/-!
# loop を break で抜けることと、抜けなければ終わらないこと

docs/decisions/2026-12-11-loop-fuel.md。`loop do ... end` は、意味論では `while true; yield; end` を StopIteration の
`rescue` で包んだ内部のメソッド（`loopM`。値を使わない位置は `%loop`、値を使う位置は `%loop_v`）。StopIteration で止まる形の
一般の仕様（`loop_stops`・`loop_value`）は `EnumNextLemmas` にある。ここでは、ブロックの `break v` で抜ける形と、抜けない形を示す。

- `loop_while_brk`・`loop_while_outOfFuel`: `loop` の本体の `while` の繰り返し（`loop_while` と同じ形）
- `loop_breaks`・`loop_value_breaks`: 本体が `N` 回目までは成功して不変条件を進め、どこかで `break v` で抜ければ、`loop` は `v` を返す
  （値を使わない位置でも、`loop` の値は `v`）
- `loop_outOfFuel`・`loop_value_outOfFuel`: 本体が上限より前のどの回でも成功すれば、`loop` は上限で尽きる（`.outOfFuel`）。
  上限によらずこうなるので、意味論でも終わらない
- `*_next`: 上の6つの一般の形。本体の1回が `next v` で抜けても（`while` と同じく）次の回へ進む。docs/decisions/2026-12-11-loop-next.md。
  `*_next` のない6つは、本体が `next` を使わない場合の系
-/

namespace SpinelSem

/-- `loop` の本体の繰り返しを `break` で抜ける: 本体が回るたびに `I n` を `I (n + 1)` に進めて成功するか、`break v` で抜けて
`Q v` を満たすなら、`while` は `break` を外へ（`brkOut`）伝え、そのときの状態は `Q v`。 -/
theorem loop_while_brk_next {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {F : List Env} {LE : Env}
    (I : Nat → St → Prop) (Q : Value → St → Prop) (hmk : List.lookup blockMarker LE = some (.bool true))
    (hbound : ∀ n s, I n s → n < c.fuel)
    (hstep : ∀ n s, I n s → s.frames = F →
      (∃ v s', (body c s = (.ok v, s') ∨ body c s = (.error (.next v), s')) ∧ s'.frames = F ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) ∨
      (∃ v s', body c s = (.error (.brk v), s') ∧ s'.frames = F ∧
        Q v { s' with env := restoreVars s.env ls s'.env, frames := F })) :
    ∀ m n (S : St), n + m = c.fuel → S.env = LE → ∀ E, S.frames = E :: F → I n { S with env := E, frames := F } →
      ∃ v S', whileLoop (denote (table ms k) (.bool true)) (denote (table ms k) (.yield []))
          { c with blk := some (yieldBlkO [] ls (body c)) } m S = (.error (.brkOut F.length v), S') ∧
        ∃ E', S'.frames = E' :: F ∧ Q v { S' with env := E', frames := F } := by
  intro m
  induction m with
  | zero => intro n S hn _ E _ hI; have := hbound n _ hI; omega
  | succ m ih =>
    intro n S hn hS E hF hI
    have hmk' : List.lookup blockMarker S.env = some (.bool true) := by rw [hS]; exact hmk
    rcases hstep n _ hI rfl with ⟨v, s', h1, hf1, hI1⟩ | ⟨v, s', h1, hf1, hQ⟩
    · obtain ⟨v', S', h2, E', hF', hQ'⟩ := ih (n + 1) { s' with env := S.env, frames := restoreVars E ls s'.env :: s'.frames }
        (by omega) hS (restoreVars E ls s'.env) (by rw [hf1]) (by simpa [hf1] using hI1)
      refine ⟨v', S', ?_, E', hF', hQ'⟩
      simp only [whileLoop]
      rcases h1 with h1 | h1 <;>
      · simp [denote, rubym, denoteArgs_nil, yieldM, yieldO, hmk', yieldBlkO_cons hF, bindParams, h1]
        exact h2
    · have hrun : body c { S with env := bindParams E [] (yieldArgs [] [] S.heap), frames := F } = (.error (.brk v), s') := by
        simpa [bindParams] using h1
      refine ⟨v, { s' with env := S.env, frames := restoreVars E ls s'.env :: F }, ?_, _, rfl, by simpa using hQ⟩
      simp only [whileLoop]
      simp [denote, rubym, denoteArgs_nil, yieldM, yieldO, hmk', yieldBlkO_cons hF, hrun, hf1]

/-- `loop` の本体の繰り返しが尽きる: 上限より前のどの回 `n` でも、本体が `I n` を `I (n + 1)` に進めて成功するなら、`while` は
上限で尽きる（`.outOfFuel`）。 -/
theorem loop_while_outOfFuel_next {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {F : List Env}
    {LE : Env} (I : Nat → St → Prop) (hmk : List.lookup blockMarker LE = some (.bool true))
    (hstep : ∀ n s, n < c.fuel → I n s → s.frames = F →
      ∃ v s', (body c s = (.ok v, s') ∨ body c s = (.error (.next v), s')) ∧ s'.frames = F ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) :
    ∀ m n (S : St), n + m = c.fuel → S.env = LE → ∀ E, S.frames = E :: F → I n { S with env := E, frames := F } →
      ∃ S', whileLoop (denote (table ms k) (.bool true)) (denote (table ms k) (.yield []))
          { c with blk := some (yieldBlkO [] ls (body c)) } m S = (.error .outOfFuel, S') := by
  intro m
  induction m with
  | zero => intro n S _ _ E _ _; exact ⟨S, rfl⟩
  | succ m ih =>
    intro n S hn hS E hF hI
    have hmk' : List.lookup blockMarker S.env = some (.bool true) := by rw [hS]; exact hmk
    obtain ⟨v, s', h1, hf1, hI1⟩ := hstep n _ (by omega) hI rfl
    obtain ⟨S', h2⟩ := ih (n + 1) { s' with env := S.env, frames := restoreVars E ls s'.env :: s'.frames }
      (by omega) hS (restoreVars E ls s'.env) (by rw [hf1]) (by simpa [hf1] using hI1)
    refine ⟨S', ?_⟩
    simp only [whileLoop]
    rcases h1 with h1 | h1 <;>
    · simp [denote, rubym, denoteArgs_nil, yieldM, yieldO, hmk', yieldBlkO_cons hF, bindParams, h1]
      exact h2

/-- **`loop` を `break` で抜ける**（値を使わない位置の `loop do ... end`）: ブロックの本体が、回るたびに不変条件 `I n` を `I (n + 1)` に
進めて成功するか、`break v` で抜けて `Q v` を満たすなら、`loop` は `v` を返し、抜けたときの状態（ブロックの中だけの変数を戻したもの）は
`Q v`。回る回数は文脈の上限 `c.fuel` より少ない（`hbound`）。 -/
theorem loop_breaks_next {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop&" = none ∧ blockTarget? ms "%loop&" = none ∧ procArgTarget? ms "%loop&" = none)
    (I : Nat → St → Prop) (Q : Value → St → Prop) (hbound : ∀ n s, I n s → n < c.fuel) (h0 : I 0 st)
    (hstep : ∀ n s, I n s → s.frames = st.frames →
      (∃ v s', (body c s = (.ok v, s') ∨ body c s = (.error (.next v), s')) ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) ∨
      (∃ v s', body c s = (.error (.brk v), s') ∧ s'.frames = st.frames ∧
        Q v { s' with env := restoreVars s.env ls s'.env, frames := st.frames })) :
    ∃ v s', callBlockM (table ms (k + 1)) "%loop" [] (blockM [] ls body) c st = (.ok v, s') ∧ Q v s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  simp only [Methods.find?] at h1
  simp only [callBlockM, blockName, callBlockO]
  simp [table_succ, invokeO, h1, h2, h3, procCallName, builtinEnumTarget_loop, invokeBuiltinO, invokeBlockO, loopM,
    Methods.find?]
  have hpr : (((Expr.bool true).whileLoop (Expr.yield [])).rescue [{ classes := ["StopIteration"], var := none }]
      [Expr.nil]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  obtain ⟨v, S', hw, E', hF', hQ⟩ := loop_while_brk_next (ms := ms) (k := k) (ls := ls) (body := body) (c := c) (F := st.frames)
    (LE := [(blockMarker, .bool true)]) I Q (by simp [List.lookup]) hbound
    (fun n s hI hs => by simpa using hstep n s hI hs) c.fuel 0
    { env := [(blockMarker, .bool true)], out := st.out, heap := st.heap, frames := st.env :: st.frames } (by omega) rfl
    st.env rfl (by simpa using h0)
  simp only [denote] at hw
  refine ⟨v, _, ?_, hQ⟩
  simp [denote, rubym, rescueM, whileM, blockM, hw, rescueO, Error.procJump, popFrameO, hF']

/-- **値を使う位置の `loop` を `break` で抜ける**（`x = loop do ... end`）: `loop_breaks` と同じ前提で、`loop` は `v` を返す。 -/
theorem loop_value_breaks_next {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop_v&" = none ∧ blockTarget? ms "%loop_v&" = none ∧ procArgTarget? ms "%loop_v&" = none)
    (I : Nat → St → Prop) (Q : Value → St → Prop) (hbound : ∀ n s, I n s → n < c.fuel) (h0 : I 0 st)
    (hstep : ∀ n s, I n s → s.frames = st.frames →
      (∃ v s', (body c s = (.ok v, s') ∨ body c s = (.error (.next v), s')) ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) ∨
      (∃ v s', body c s = (.error (.brk v), s') ∧ s'.frames = st.frames ∧
        Q v { s' with env := restoreVars s.env ls s'.env, frames := st.frames })) :
    ∃ v s', callBlockM (table ms (k + 1)) "%loop_v" [] (blockM [] ls body) c st = (.ok v, s') ∧ Q v s' := by
  obtain ⟨h1, h2, h3⟩ := hms
  simp only [Methods.find?] at h1
  simp only [callBlockM, blockName, callBlockO]
  simp [table_succ, invokeO, h1, h2, h3, procCallName, builtinEnumTarget_loopV, invokeBuiltinO, invokeBlockO, loopM,
    Methods.find?]
  have hpr : (((Expr.bool true).whileLoop (Expr.yield [])).rescue
      [{ classes := ["StopIteration"], var := some (.var loopStopVar) }]
      [(Expr.var loopStopVar).send "%result" []]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  obtain ⟨v, S', hw, E', hF', hQ⟩ := loop_while_brk_next (ms := ms) (k := k) (ls := ls) (body := body) (c := c) (F := st.frames)
    (LE := [(blockMarker, .bool true)]) I Q (by simp [List.lookup]) hbound
    (fun n s hI hs => by simpa using hstep n s hI hs) c.fuel 0
    { env := [(blockMarker, .bool true)], out := st.out, heap := st.heap, frames := st.env :: st.frames } (by omega) rfl
    st.env rfl (by simpa using h0)
  simp only [denote] at hw
  refine ⟨v, _, ?_, hQ⟩
  simp [denote, rubym, rescueM, whileM, blockM, hw, rescueO, Error.procJump, popFrameO, hF']

/-- **抜けない `loop` は終わらない**（値を使わない位置）: 上限 `c.fuel` より前のどの回 `n` でも、ブロックの本体が不変条件 `I n` を
`I (n + 1)` に進めて成功するなら、`loop` は上限で尽きる（`.outOfFuel`）。 -/
theorem loop_outOfFuel_next {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop&" = none ∧ blockTarget? ms "%loop&" = none ∧ procArgTarget? ms "%loop&" = none)
    (I : Nat → St → Prop) (h0 : I 0 st)
    (hstep : ∀ n s, n < c.fuel → I n s → s.frames = st.frames →
      ∃ v s', (body c s = (.ok v, s') ∨ body c s = (.error (.next v), s')) ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) :
    ∃ s', callBlockM (table ms (k + 1)) "%loop" [] (blockM [] ls body) c st = (.error .outOfFuel, s') := by
  obtain ⟨h1, h2, h3⟩ := hms
  simp only [Methods.find?] at h1
  simp only [callBlockM, blockName, callBlockO]
  simp [table_succ, invokeO, h1, h2, h3, procCallName, builtinEnumTarget_loop, invokeBuiltinO, invokeBlockO, loopM,
    Methods.find?]
  have hpr : (((Expr.bool true).whileLoop (Expr.yield [])).rescue [{ classes := ["StopIteration"], var := none }]
      [Expr.nil]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  obtain ⟨S', hw⟩ := loop_while_outOfFuel_next (ms := ms) (k := k) (ls := ls) (body := body) (c := c) (F := st.frames)
    (LE := [(blockMarker, .bool true)]) I (by simp [List.lookup])
    (fun n s hn hI hs => by simpa using hstep n s hn hI hs) c.fuel 0
    { env := [(blockMarker, .bool true)], out := st.out, heap := st.heap, frames := st.env :: st.frames } (by omega) rfl
    st.env rfl (by simpa using h0)
  simp only [denote] at hw
  simp [denote, rubym, rescueM, whileM, blockM, hw, rescueO, Error.procJump]

/-- **抜けない値を使う位置の `loop` は終わらない**: `loop_outOfFuel` と同じ前提で、`%loop_v` も上限で尽きる。 -/
theorem loop_value_outOfFuel_next {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop_v&" = none ∧ blockTarget? ms "%loop_v&" = none ∧ procArgTarget? ms "%loop_v&" = none)
    (I : Nat → St → Prop) (h0 : I 0 st)
    (hstep : ∀ n s, n < c.fuel → I n s → s.frames = st.frames →
      ∃ v s', (body c s = (.ok v, s') ∨ body c s = (.error (.next v), s')) ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) :
    ∃ s', callBlockM (table ms (k + 1)) "%loop_v" [] (blockM [] ls body) c st = (.error .outOfFuel, s') := by
  obtain ⟨h1, h2, h3⟩ := hms
  simp only [Methods.find?] at h1
  simp only [callBlockM, blockName, callBlockO]
  simp [table_succ, invokeO, h1, h2, h3, procCallName, builtinEnumTarget_loopV, invokeBuiltinO, invokeBlockO, loopM,
    Methods.find?]
  have hpr : (((Expr.bool true).whileLoop (Expr.yield [])).rescue
      [{ classes := ["StopIteration"], var := some (.var loopStopVar) }]
      [(Expr.var loopStopVar).send "%result" []]).hasProcRet = false := by decide
  simp only [hpr, withHomeO_false]
  obtain ⟨S', hw⟩ := loop_while_outOfFuel_next (ms := ms) (k := k) (ls := ls) (body := body) (c := c) (F := st.frames)
    (LE := [(blockMarker, .bool true)]) I (by simp [List.lookup])
    (fun n s hn hI hs => by simpa using hstep n s hn hI hs) c.fuel 0
    { env := [(blockMarker, .bool true)], out := st.out, heap := st.heap, frames := st.env :: st.frames } (by omega) rfl
    st.env rfl (by simpa using h0)
  simp only [denote] at hw
  simp [denote, rubym, rescueM, whileM, blockM, hw, rescueO, Error.procJump]


/-! ## `next` を使わない本体（`*_next` の系） -/

/-- `loop` の本体の繰り返しを `break` で抜ける: 本体が回るたびに `I n` を `I (n + 1)` に進めて成功するか、`break v` で抜けて
`Q v` を満たすなら、`while` は `break` を外へ（`brkOut`）伝え、そのときの状態は `Q v`。 -/
theorem loop_while_brk {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {F : List Env} {LE : Env}
    (I : Nat → St → Prop) (Q : Value → St → Prop) (hmk : List.lookup blockMarker LE = some (.bool true))
    (hbound : ∀ n s, I n s → n < c.fuel)
    (hstep : ∀ n s, I n s → s.frames = F →
      (∃ v s', body c s = (.ok v, s') ∧ s'.frames = F ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) ∨
      (∃ v s', body c s = (.error (.brk v), s') ∧ s'.frames = F ∧
        Q v { s' with env := restoreVars s.env ls s'.env, frames := F })) :
    ∀ m n (S : St), n + m = c.fuel → S.env = LE → ∀ E, S.frames = E :: F → I n { S with env := E, frames := F } →
      ∃ v S', whileLoop (denote (table ms k) (.bool true)) (denote (table ms k) (.yield []))
          { c with blk := some (yieldBlkO [] ls (body c)) } m S = (.error (.brkOut F.length v), S') ∧
        ∃ E', S'.frames = E' :: F ∧ Q v { S' with env := E', frames := F } := by
  intro m n S hn hS E hF hI
  exact loop_while_brk_next I Q hmk hbound
    (fun n s hI hs => (hstep n s hI hs).imp (fun ⟨v, s', h, hf, hI'⟩ => ⟨v, s', .inl h, hf, hI'⟩) id) m n S hn hS E hF hI

/-- `loop` の本体の繰り返しが尽きる: 上限より前のどの回 `n` でも、本体が `I n` を `I (n + 1)` に進めて成功するなら、`while` は
上限で尽きる（`.outOfFuel`）。 -/
theorem loop_while_outOfFuel {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {F : List Env}
    {LE : Env} (I : Nat → St → Prop) (hmk : List.lookup blockMarker LE = some (.bool true))
    (hstep : ∀ n s, n < c.fuel → I n s → s.frames = F →
      ∃ v s', body c s = (.ok v, s') ∧ s'.frames = F ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) :
    ∀ m n (S : St), n + m = c.fuel → S.env = LE → ∀ E, S.frames = E :: F → I n { S with env := E, frames := F } →
      ∃ S', whileLoop (denote (table ms k) (.bool true)) (denote (table ms k) (.yield []))
          { c with blk := some (yieldBlkO [] ls (body c)) } m S = (.error .outOfFuel, S') := by
  intro m n S hn hS E hF hI
  exact loop_while_outOfFuel_next I hmk
    (fun n s hn hI hs => let ⟨v, s', h, hf, hI'⟩ := hstep n s hn hI hs; ⟨v, s', .inl h, hf, hI'⟩) m n S hn hS E hF hI

/-- **`loop` を `break` で抜ける**（値を使わない位置の `loop do ... end`）: ブロックの本体が、回るたびに不変条件 `I n` を `I (n + 1)` に
進めて成功するか、`break v` で抜けて `Q v` を満たすなら、`loop` は `v` を返し、抜けたときの状態（ブロックの中だけの変数を戻したもの）は
`Q v`。回る回数は文脈の上限 `c.fuel` より少ない（`hbound`）。 -/
theorem loop_breaks {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop&" = none ∧ blockTarget? ms "%loop&" = none ∧ procArgTarget? ms "%loop&" = none)
    (I : Nat → St → Prop) (Q : Value → St → Prop) (hbound : ∀ n s, I n s → n < c.fuel) (h0 : I 0 st)
    (hstep : ∀ n s, I n s → s.frames = st.frames →
      (∃ v s', body c s = (.ok v, s') ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) ∨
      (∃ v s', body c s = (.error (.brk v), s') ∧ s'.frames = st.frames ∧
        Q v { s' with env := restoreVars s.env ls s'.env, frames := st.frames })) :
    ∃ v s', callBlockM (table ms (k + 1)) "%loop" [] (blockM [] ls body) c st = (.ok v, s') ∧ Q v s' :=
  loop_breaks_next hms I Q hbound h0
    (fun n s hI hs => (hstep n s hI hs).imp (fun ⟨v, s', h, hf, hI'⟩ => ⟨v, s', .inl h, hf, hI'⟩) id)

/-- **値を使う位置の `loop` を `break` で抜ける**（`x = loop do ... end`）: `loop_breaks` と同じ前提で、`loop` は `v` を返す。 -/
theorem loop_value_breaks {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop_v&" = none ∧ blockTarget? ms "%loop_v&" = none ∧ procArgTarget? ms "%loop_v&" = none)
    (I : Nat → St → Prop) (Q : Value → St → Prop) (hbound : ∀ n s, I n s → n < c.fuel) (h0 : I 0 st)
    (hstep : ∀ n s, I n s → s.frames = st.frames →
      (∃ v s', body c s = (.ok v, s') ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) ∨
      (∃ v s', body c s = (.error (.brk v), s') ∧ s'.frames = st.frames ∧
        Q v { s' with env := restoreVars s.env ls s'.env, frames := st.frames })) :
    ∃ v s', callBlockM (table ms (k + 1)) "%loop_v" [] (blockM [] ls body) c st = (.ok v, s') ∧ Q v s' :=
  loop_value_breaks_next hms I Q hbound h0
    (fun n s hI hs => (hstep n s hI hs).imp (fun ⟨v, s', h, hf, hI'⟩ => ⟨v, s', .inl h, hf, hI'⟩) id)

/-- **抜けない `loop` は終わらない**（値を使わない位置）: 上限 `c.fuel` より前のどの回 `n` でも、ブロックの本体が不変条件 `I n` を
`I (n + 1)` に進めて成功するなら、`loop` は上限で尽きる（`.outOfFuel`）。 -/
theorem loop_outOfFuel {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop&" = none ∧ blockTarget? ms "%loop&" = none ∧ procArgTarget? ms "%loop&" = none)
    (I : Nat → St → Prop) (h0 : I 0 st)
    (hstep : ∀ n s, n < c.fuel → I n s → s.frames = st.frames →
      ∃ v s', body c s = (.ok v, s') ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) :
    ∃ s', callBlockM (table ms (k + 1)) "%loop" [] (blockM [] ls body) c st = (.error .outOfFuel, s') :=
  loop_outOfFuel_next hms I h0
    (fun n s hn hI hs => let ⟨v, s', h, hf, hI'⟩ := hstep n s hn hI hs; ⟨v, s', .inl h, hf, hI'⟩)

/-- **抜けない値を使う位置の `loop` は終わらない**: `loop_outOfFuel` と同じ前提で、`%loop_v` も上限で尽きる。 -/
theorem loop_value_outOfFuel {ms : Methods} {k : Nat} {ls : List String} {body : RubyM Value} {c : Ctx} {st : St}
    (hms : ms.find? "%loop_v&" = none ∧ blockTarget? ms "%loop_v&" = none ∧ procArgTarget? ms "%loop_v&" = none)
    (I : Nat → St → Prop) (h0 : I 0 st)
    (hstep : ∀ n s, n < c.fuel → I n s → s.frames = st.frames →
      ∃ v s', body c s = (.ok v, s') ∧ s'.frames = st.frames ∧ I (n + 1) { s' with env := restoreVars s.env ls s'.env }) :
    ∃ s', callBlockM (table ms (k + 1)) "%loop_v" [] (blockM [] ls body) c st = (.error .outOfFuel, s') :=
  loop_value_outOfFuel_next hms I h0
    (fun n s hn hI hs => let ⟨v, s', h, hf, hI'⟩ := hstep n s hn hI hs; ⟨v, s', .inl h, hf, hI'⟩)

end SpinelSem
