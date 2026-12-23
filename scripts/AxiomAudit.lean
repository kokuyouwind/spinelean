import Lean
open Lean

/-!
# 証明のルールの全数検査（scripts/check-proofs.sh から呼ぶ）

    cd lean && lake env lean --run ../scripts/AxiomAudit.lean <モジュール名> ...

引数のモジュール（`lean/SpinelSem/` の全ファイル）に属するすべての定数について、次を確かめる。
以前は手で並べた定理の一覧（`lean/Checks.lean` の `#print axioms`）も見ていたが、並べ忘れを拾えないので、この全数検査だけにした
（docs/decisions/2026-12-04-remove-checks-lean.md）。

1. 依存する公理が `propext`・`Classical.choice`・`Quot.sound` だけ（`sorry` は `sorryAx`、`native_decide` は
   `Lean.ofReduceBool`・`Lean.trustCompiler` として現れる）。.olean に入っている計算済みの一覧は使わず、定数の型と値をたどり直す
2. `axiom` の宣言がない
3. `@[implemented_by]`・`@[extern]`・`unsafe` の定数がない（コンパイラが帰納型ごとに作る `ctorIdx` の実装 `ctorIdx._impl` を除く）
4. `opaque` の定数（`partial def` を含む）が、証明の外の表示用のもの（`SpinelSem.Print`、`deriving Repr` のインスタンス、
   simp の集合の宣言 `SpinelSem.SimpAttr`、match の等式の記録 `SpinelSem.MatchEqns`）だけ。評価器に `partial` が混ざると、証明が見ている定義と動かしている定義がずれる
5. 凍結した主張（`SpinelSem.Correct` にある、引数のない `Prop` の定義。`CodegenCorrect`・`DenoteCorrect` など）のそれぞれに、
   その主張をちょうど型に持つ定理がある。主要定理を消したり、主張を別のものにすり替えたりすると、ここで見つかる
   （手で並べた一覧が、名前がなくなるとコンパイルできないことで受け持っていた役目）

引数のモジュールの .olean がなければ読み込みに失敗するので、ビルドの対象から外れたファイルもここで見つかる。
-/

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `opaque` を置いてよいモジュール。 -/
def opaqueModules : List Name := [`SpinelSem.Print, `SpinelSem.SimpAttr, `SpinelSem.MatchEqns]

/-- 凍結した主張を置いているモジュール。 -/
def claimsModule : Name := `SpinelSem.Correct

structure AuditState where
  visited : NameSet := {}
  axioms : NameSet := {}

/-- 定数 `c` から、型と値に現れる定数をたどって公理を集める（`visited` を全体で共有する）。 -/
partial def visit (env : Environment) (c : Name) : StateM AuditState Unit := do
  if (← get).visited.contains c then return
  modify fun s => { s with visited := s.visited.insert c }
  let go (e : Expr) : StateM AuditState Unit := e.getUsedConstants.forM (visit env)
  match env.checked.get.find? c with
  | some (.axiomInfo v) => modify (fun s => { s with axioms := s.axioms.insert c }); go v.type
  | some (.defnInfo v) => go v.type; go v.value
  | some (.thmInfo v) => go v.type; go v.value
  | some (.opaqueInfo v) => go v.type; go v.value
  | some (.quotInfo _) => pure ()
  | some (.ctorInfo v) => go v.type
  | some (.recInfo v) => go v.type
  | some (.inductInfo v) => go v.type; v.ctors.forM (visit env)
  | none => pure ()

/-- 名前のどこかの部分が `pre` で始まるか。 -/
def hasComponentPrefix (pre : String) : Name → Bool
  | .str p s => s.startsWith pre || hasComponentPrefix pre p
  | .num p _ => hasComponentPrefix pre p
  | .anonymous => false

def endsWithCtorIdxImpl : Name → Bool
  | .str (.str _ "ctorIdx") "_impl" => true
  | _ => false

def main (args : List String) : IO UInt32 := do
  initSearchPath (← findSysroot)
  let mods := args.toArray.map String.toName
  let env ← importModules (mods.map fun m => { module := m }) {} (trustLevel := 0)
  let mut modIdx : Std.HashSet Nat := {}
  for m in mods do
    match env.getModuleIdx? m with
    | some i => modIdx := modIdx.insert i.toNat
    | none => IO.eprintln s!"axiom-audit: module {m} is not loaded"; return 1
  let mut ours : Array Name := #[]
  let mut problems : Array String := #[]
  -- 凍結した主張（引数のない Prop の定義）と、定理が型に持っている定数
  let mut claims : Array Name := #[]
  let mut proved : NameSet := {}
  for (n, ci) in env.constants.map₁.toList do
    let some i := env.getModuleIdxFor? n | continue
    unless modIdx.contains i.toNat do continue
    ours := ours.push n
    let modName := env.header.moduleNames[i.toNat]!
    if modName == claimsModule && ci.type.isProp && ci matches .defnInfo _ then claims := claims.push n
    if let .thmInfo v := ci then
      if let .const c _ := v.type then proved := proved.insert c
    if ci matches .axiomInfo _ then problems := problems.push s!"axiom declaration: {n} ({modName})"
    if ci.isUnsafe && !endsWithCtorIdxImpl n then problems := problems.push s!"unsafe: {n} ({modName})"
    if let some impl := Compiler.getImplementedBy? env n then
      unless endsWithCtorIdxImpl impl do problems := problems.push s!"implemented_by: {n} ({modName})"
    if isExtern env n then problems := problems.push s!"extern: {n} ({modName})"
    if ci matches .opaqueInfo _ then
      unless opaqueModules.contains modName || hasComponentPrefix "instRepr" n do
        problems := problems.push s!"opaque (or partial): {n} ({modName})"
  let ((), st) := (ours.forM (visit env)).run {}
  let axs := st.axioms.toArray.qsort Name.lt
  for a in axs do
    unless allowedAxioms.contains a do problems := problems.push s!"axiom not allowed: {a}"
  if claims.isEmpty then problems := problems.push s!"no frozen claims found in {claimsModule}"
  for c in claims do
    unless proved.contains c do problems := problems.push s!"frozen claim without a theorem: {c}"
  if problems.isEmpty then
    IO.println s!"axiom-audit: ok ({mods.size} modules, {ours.size} constants, {claims.size} frozen claims proved, axioms: {", ".intercalate (axs.toList.map toString)})"
    return 0
  else
    for p in problems.qsort (· < ·) do IO.eprintln s!"axiom-audit: {p}"
    return 1
