-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: tests/programs/sealed_slots.rb（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.SealedSlots

open SpinelSem

/-- `def place(slots, i, name)` -/
def «place» : MethodDef where
  name := "place"
  params := ["slots", "i", "name"]
  body := (.send (.var "slots") "[]=" [(.var "i"), (.var "name")])

/-- `def seat(slots, i, name)` -/
def «seat» : MethodDef where
  name := "seat"
  params := ["slots", "i", "name"]
  body := (.rescue (.seq (.call "place" [(.var "slots"), (.var "i"), (.var "name")]) (.str "ok")) [{ classes := [], var := some (.var "e") }] [(.interp [(.send .nil "%conv" [(.str "%class"), (.var "e")]), (.str ": "), (.send (.var "e") "message" [])])])

/-- `def span(slots, i, n)` -/
def «span» : MethodDef where
  name := "span"
  params := ["slots", "i", "n"]
  body := (.rescue (.seq (.send (.var "slots") "[]=" [(.var "i"), (.var "n"), (.arr [(.str "eve")])]) (.str "ok")) [{ classes := [], var := some (.var "e") }] [(.interp [(.send .nil "%conv" [(.str "%class"), (.var "e")]), (.str ": "), (.send (.var "e") "message" [])])])

/-- `tests/programs/sealed_slots.rb` のプログラム全体。 -/
def program : Program := [
  .defn «place»,
  .defn «seat»,
  .expr (.assign "slots" (.send .nil "%conv" [(.str "%freeze"), (.arr [(.str "ann"), (.str "bob"), (.str "cid")])])),
  .expr (.sendBlock (.arr [(.int (-9)), (.int (-4)), (.int (-3)), (.int 0), (.int 2), (.int 3)]) "each" [] ["i"] ["i"] (.puts [(.call "seat" [(.var "slots"), (.var "i"), (.str "dan")])])),
  .defn «span»,
  .expr (.puts [(.call "span" [(.var "slots"), (.int (-9)), (.int 1)])]),
  .expr (.puts [(.call "span" [(.var "slots"), (.int 0), (.int (-1))])]),
  .expr (.puts [(.call "seat" [(.arr [(.str "ann")]), (.int (-2)), (.str "dan")])]),
  .expr (.puts [(.call "seat" [(.arr [(.str "ann")]), (.int (-1)), (.str "dan")])]),
  .expr (.pOut [(.var "slots")])]

end SpinelSem.FromRuby.SealedSlots

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.SealedSlots.Code

open SpinelSem

/-- `def place(slots, i, name)` を翻訳した Lean のコード（引数はローカル変数 `slots`, `i`, `name`）。 -/
def «place» (call : Callee) : RubyM Value := do
  dispatch call (← var "slots") "[]=" [← var "i", ← var "name"]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «place_eq» (call : Callee) : denote call SealedSlots.«place».body = «place» call := by
  simp only [SealedSlots.«place», «place», denote_unfold] <;> rfl

/-- `def seat(slots, i, name)` を翻訳した Lean のコード（引数はローカル変数 `slots`, `i`, `name`）。 -/
def «seat» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← call "place" [← var "slots", ← var "i", ← var "name"]
    strLit "ok"
  ) [{ classes := [], var := some (.var "e") }] [
    (do
      interp [← dispatch call .nil "%conv" [← strLit "%class", ← var "e"], ← strLit ": ", ← dispatch call (← var "e") "message" []]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «seat_eq» (call : Callee) : denote call SealedSlots.«seat».body = «seat» call := by
  simp only [SealedSlots.«seat», «seat», denote_unfold] <;> rfl

/-- `def span(slots, i, n)` を翻訳した Lean のコード（引数はローカル変数 `slots`, `i`, `n`）。 -/
def «span» (call : Callee) : RubyM Value := do
  rescueM (do
    let _ ← dispatch call (← var "slots") "[]=" [← var "i", ← var "n", ← arrLit [← strLit "eve"]]
    strLit "ok"
  ) [{ classes := [], var := some (.var "e") }] [
    (do
      interp [← dispatch call .nil "%conv" [← strLit "%class", ← var "e"], ← strLit ": ", ← dispatch call (← var "e") "message" []]
    )]

/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «span_eq» (call : Callee) : denote call SealedSlots.«span».body = «span» call := by
  simp only [SealedSlots.«span», «span», denote_unfold] <;> rfl

end SpinelSem.FromRuby.SealedSlots.Code
