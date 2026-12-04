import Lean
open Lean

/-!
# 定理の主張と定義の書き出し（scripts/statement-diff.sh から呼ぶ）

    cd lean && lake env lean --run ../scripts/StatementDump.lean <モジュール名> ... > out.tsv

引数のモジュール（`lean/SpinelSem/` の全ファイル）に属する定数ごとに、種類・名前・型のハッシュ・（定義なら）値のハッシュ・
モジュールを1行ずつ出す。2つのコミットで出したものを `scripts/statement_diff.rb` で比べると、証明の書き直しやファイルの
移動の前後で、定理の主張と定義が変わっていないかがわかる（docs/decisions/2026-12-04-yield-protocol.md）。

比べるのは Lean が持っている式（型と値）で、ソースの文字列ではない。同じ文字列でも `open` や前にある定義で意味が変われば
違いとして出る。逆に、式の意味に関わらないのに置き場所や並びで変わる次の 3 つは、ならしてからハッシュをとる。

1. **束縛変数の名前の印**: `(· + 1)` や `fun _ => ...`、パターンマッチの定義では、束縛変数の名前に、置いてあるモジュールの
   名前の入った印（`x✝` の `._@.モジュール名._hyg.番号`）がつく
2. **式の中の証明の項**: `xs[i]'(by omega)` のように主張の中に証明が入っていると、Lean はそれを補助の定理（`_proof_1` など）に
   切り出し、同じ命題の証明がすでにあれば使い回す。どれが使い回されるかは定理の並びで変わる。命題の証明はどれも等しい
   （proof irrelevance）ので、証明の項はすべて同じ印に置き換える
3. **補助の定数の名前**: パターンマッチの `match_1`、整礎再帰の `_unary`、`deriving` が作る関数、`private` の定義。名前は定義の
   順番や置いてあるファイルで変わるので、名前の代わりに、その定数の中身（型と値を同じやり方でならしたもの）のハッシュを入れる。
   補助の定数の中身が変われば、それを使う定数のハッシュも変わる

定理の値（証明）は比べない。`opaque` の値（`partial def` の実装）も、証明から見えないので比べない。
-/

def kindOf : ConstantInfo → String
  | .axiomInfo _ => "axiom"
  | .defnInfo _ => "def"
  | .thmInfo _ => "theorem"
  | .opaqueInfo _ => "opaque"
  | .quotInfo _ => "quot"
  | .inductInfo _ => "inductive"
  | .ctorInfo _ => "ctor"
  | .recInfo _ => "rec"

/-- 束縛変数の名前から、マクロの衛生のための印を落とす（束縛変数の名前は式の意味に関わらない）。 -/
partial def eraseScopes (e : Expr) : Expr :=
  e.replace fun
    | .lam n t b bi => if n.hasMacroScopes then some (.lam n.eraseMacroScopes (eraseScopes t) (eraseScopes b) bi) else none
    | .forallE n t b bi => if n.hasMacroScopes then some (.forallE n.eraseMacroScopes (eraseScopes t) (eraseScopes b) bi) else none
    | .letE n t v b nd =>
      if n.hasMacroScopes then some (.letE n.eraseMacroScopes (eraseScopes t) (eraseScopes v) (eraseScopes b) nd) else none
    | _ => none

/-- 式の中の証明の項（型が命題のもの）を、決まった印に置き換える。 -/
def eraseProofs (e : Expr) : MetaM Expr :=
  Meta.transform e (pre := fun e => do
    if (← Meta.isProof e) then return .done (mkConst `PROOF) else return .continue)

structure DumpCtx where
  env : Environment
  /-- 引数のモジュールの番号。 -/
  ours : Std.HashSet Nat

structure DumpState where
  /-- 補助の定数の中身のハッシュ（計算したもの）。 -/
  aux : Std.HashMap Name UInt64 := {}
  /-- 型の推論にかけられず、証明の項を置き換えずに比べた式の数。 -/
  fallback : Nat := 0

abbrev DumpM := StateT DumpState IO

/-- 名前ではなく中身で比べる定数か（内部の名前か `private` の名前）。 -/
def auxName (n : Name) : Bool := n.isInternalDetail || isPrivateName n

def isOurs (ctx : DumpCtx) (n : Name) : Bool :=
  match ctx.env.getModuleIdxFor? n with
  | some i => ctx.ours.contains i.toNat
  | none => false

mutual

/-- 式をならしてハッシュをとる。 -/
partial def exprKey (ctx : DumpCtx) (e : Expr) : DumpM UInt64 := do
  let cctx : Core.Context := { fileName := "<statement-dump>", fileMap := default, maxHeartbeats := 0 }
  -- 型の推論に失敗する式（自動でできる `noConfusion` の型など）は、証明の項を置き換えずにそのまま比べる（比べ方はきびしくなる）
  let e ← try
      let (e', _) ← ((eraseProofs e).run').toIO cctx { env := ctx.env }
      pure e'
    catch _ => do
      modify fun s => { s with fallback := s.fallback + 1 }
      pure e
  let e := eraseScopes e
  let mut m : Std.HashMap Name UInt64 := {}
  for c in e.getUsedConstants do
    if auxName c && isOurs ctx c then m := m.insert c (← auxKey ctx c)
  let e := if m.isEmpty then e else e.replace fun
    | .const c ls => (m.get? c).map fun h => .const (.mkSimple s!"aux#{h}") ls
    | _ => none
  return hash (toString e)

/-- 補助の定数の中身（種類・宇宙の変数・型・値）のハッシュ。 -/
partial def auxKey (ctx : DumpCtx) (c : Name) : DumpM UInt64 := do
  if let some h := (← get).aux.get? c then return h
  -- 先に仮の値を入れておく（帰納型とその構成子のように、互いを参照する定数で止まらなくならないように）
  modify fun s => { s with aux := s.aux.insert c 0 }
  let some ci := ctx.env.find? c | return 0
  let t ← exprKey ctx ci.type
  let v ← match ci with
    | .defnInfo v => exprKey ctx v.value
    | .inductInfo v =>
      v.ctors.foldlM (init := 7) fun acc k => do
        let some ki := ctx.env.find? k | pure acc
        return mixHash acc (← exprKey ctx ki.type)
    | _ => pure 0
  let h := mixHash (hash (kindOf ci)) (mixHash (hash ci.levelParams) (mixHash t v))
  modify fun s => { s with aux := s.aux.insert c h }
  return h

end

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map fun m => { module := m }) {} (trustLevel := 0)
  let mut ours : Std.HashSet Nat := {}
  for m in mods do
    match env.getModuleIdx? m with
    | some i => ours := ours.insert i.toNat
    | none => IO.eprintln s!"statement-dump: モジュール {m} が読み込まれていません"; return 1
  let ctx : DumpCtx := { env, ours }
  let mut st : DumpState := {}
  let mut lines : Array String := #[]
  for (n, ci) in env.constants.map₁.toList do
    unless isOurs ctx n do continue
    if auxName n then continue
    let some i := env.getModuleIdxFor? n | continue
    let (t, st1) ← (exprKey ctx ci.type).run st
    let (v, st2) ← (match ci with
      | .defnInfo d => do return toString (← exprKey ctx d.value)
      | _ => pure "-" : DumpM String).run st1
    st := st2
    let tk := mixHash (hash ci.levelParams) t
    lines := lines.push s!"{kindOf ci}\t{n}\t{tk}\t{v}\t{env.header.moduleNames[i.toNat]!}"
  for l in lines.qsort (· < ·) do IO.println l
  IO.eprintln s!"statement-dump: 定数 {lines.size} 個（中身で比べた補助の定数 {st.aux.size} 個、証明の項を置き換えずに比べた式 {st.fallback} 個）"
  return 0
