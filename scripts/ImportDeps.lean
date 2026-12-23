import Lean
open Lean

/-!
# モジュールごとに、使っている定数の置き場所を書き出す（scripts/min_imports.rb から呼ぶ）

    cd lean && lake env lean --run ../scripts/ImportDeps.lean <モジュール名> ... > out.tsv

`lean/SpinelSem/` のモジュールの組（使う側、使われる側）ごとに、使う側の定数の型と値（証明を含む）に出てくる、使われる側の定数の名前を
1行に並べる。Lean が使うときに作る補助の定数（`f.eq_1`・`f._sparseCasesOn_1` など）は、たまたま先に作ったモジュールに入るので、
元の `f` を使ったことにする。

`rfl` で示した等式は、`simp` が使っても証明の式に残らない。1列目を `rfl` にして、そのような定理の名前（2列目）と、左辺に出てくる
`lean/SpinelSem/` の定数（3列目）も書き出す。

構文・マクロ・simproc のように、できあがった式に残らないものは出ない（`min_imports.rb` がソースの文字列で補う）。
-/

/-- 使うときに作られる補助の定数の、名前の最後の部分。 -/
def isRealizedSuffix : Name → Bool
  | .str _ s => s.startsWith "_" || s == "eq_def" || s == "else_eq" || s == "splitter" || s == "congr_simp" ||
    ["eq_", "match_", "congr_eq_", "hcongr_"].any fun p => s.startsWith p && (s.drop p.length).all Char.isDigit
  | _ => false

/-- 補助の定数なら、元の定数。 -/
partial def source (env : Environment) (u : Name) : Name :=
  if isRealizedSuffix u then
    let p := source env u.getPrefix
    if env.contains p then p else u
  else u

/-- 証明が `rfl` そのものの等式なら、その左辺。 -/
def rflLhs? (c : ConstantInfo) : Option Expr :=
  match c with
  | .thmInfo v =>
    let body := v.value.getLambdaBody
    if body.isAppOf ``rfl || body.isAppOf ``Eq.refl then
      match v.type.getForallBody.getAppFnArgs with
      | (``Eq, #[_, l, _]) => some l
      | _ => none
    else none
  | _ => none

unsafe def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let env ← importModules (args.toArray.map ({ module := ·.toName })) {} (trustLevel := 1024)
  let names := env.header.moduleNames
  let mut lines : Array String := #[]
  for i in [0:names.size] do
    unless names[i]!.getRoot == `SpinelSem do continue
    let mut used : Std.HashMap Nat NameSet := {}
    for c in env.header.moduleData[i]!.constants do
      if let some l := rflLhs? c then
        let us := l.getUsedConstants.filter fun u => (env.getModuleIdxFor? u).any (names[·.toNat]!.getRoot == `SpinelSem)
        lines := lines.push s!"rfl\t{c.name}\t{" ".intercalate ((us.map (source env)).toList.map toString)}"
      for u in c.getUsedConstantsAsSet do
        let u := source env u
        if let some j := env.getModuleIdxFor? u then
          let j := j.toNat
          if j != i && names[j]!.getRoot == `SpinelSem then
            used := used.alter j fun s => some ((s.getD {}).insert u)
    for (j, us) in used.toList do
      lines := lines.push s!"{names[i]!}\t{names[j]!}\t{" ".intercalate (us.toList.map toString)}"
  (← IO.getStdout).putStr ("\n".intercalate lines.toList ++ "\n")
