import Lean.Elab.BuiltinCommand
import Lean.Elab.Tactic.Basic
import Lean.Meta.Match.MatchEqsExt

/-!
# match の等式と分解の補題の使い回し

`simp`・`split` は、`match` を開くときに、枝ごとの等式と場合分けの補題（splitter）を使う。Lean はこれを使うファイルごとに作り直し、
作ったものはほかのファイルから使えない（名前がファイルごとの private になる）。枝の多い `match` では1回に 10 秒ほどかかり、
それを 100 本ほどのファイルが繰り返していた（docs/decisions/2026-12-24-shared-match-eqns.md）。

- `share_match_eqns f g ...`: 関数 `f`・`g` の中の `match` の等式を作り、ほかのファイルから使えるように記録する（`EvalEqns.lean` で使う）
- `namespace` コマンド: 記録された等式を、いまのファイルで作ったものとして登録してから、元の `namespace` を実行する。どのファイルも
  `namespace SpinelSem...` で始まるので、ファイルごとに書き足すものはない

登録するのは、`EvalEqns.lean` でカーネルの検査を通った定理への参照だけで、使う証明はこれまでどおりカーネルが確かめる。Lean の内部の形に
依存しているので、版を上げて動かなくなったら、このファイルと `EvalEqns.lean` を消せばよい（遅くなるだけで、証明は変わらない）。
-/

open Lean Meta Elab Command

namespace SpinelSem.MatchEqns

/-- ほかのファイルで使い回す `match` の名前と、その等式。 -/
initialize sharedExt : SimplePersistentEnvExtension (Name × Match.MatchEqns) (Array (Name × Match.MatchEqns)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := Array.push
    addImportedFn := fun es => es.foldl (· ++ ·) #[]
  }

/-- 関数 `f` の中の `match` の名前（`f.match_1`、`f.match_2`、…）。ほかの関数と共有していて番号が飛ぶことがある。 -/
def matchersOf (env : Environment) (f : Name) : List Name :=
  (List.range 40).filterMap fun i =>
    let n := f.str s!"match_{i + 1}"
    if (Match.Extension.getMatcherInfo? env n).isSome then some n else none

/-- 関数 `f` の中の `match` の等式を作る。 -/
elab "make_match_eqns " f:ident : tactic => do
  for n in matchersOf (← getEnv) (← realizeGlobalConstNoOverload f) do
    discard <| Match.getEquationsFor n

/-- 関数の中の `match` の等式を、ほかのファイルから使えるように記録する。 -/
elab "share_match_eqns " fs:ident* : command => liftTermElabM do
  for f in fs do
    for n in matchersOf (← getEnv) (← realizeGlobalConstNoOverload f) do
      let e ← Match.getEquationsFor n
      modifyEnv (sharedExt.addEntry · (n, e))

/-- 記録された等式を、いまのファイルで作ったものとして登録する。`Match.getEquationsFor` は、いまのファイルの private な名前の splitter が
あれば作り直さないので、記録された splitter を指す別名をその名前で置く。 -/
def reuse : MetaM Unit := do
  for (n, e) in sharedExt.getState (← getEnv) do
    let s := mkPrivateName (← getEnv) n ++ `splitter
    unless (← getEnv).contains s do
      let c ← getConstInfo e.splitterName
      addDecl <| .defnDecl {
        name := s, levelParams := c.levelParams, type := c.type
        value := mkConst e.splitterName (c.levelParams.map mkLevelParam), hints := .abbrev, safety := .safe }
      Match.registerMatchEqns n e

@[command_elab Lean.Parser.Command.namespace]
def elabNamespaceReusing : CommandElab := fun stx => do
  liftTermElabM reuse
  elabNamespace stx

end SpinelSem.MatchEqns
