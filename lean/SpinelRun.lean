import Lean.Data.Json
import SpinelSem
import SpinelSem.Print
import SpinelSem.RubyM

/-!
# spinel-sem: 意味論の評価器を CLI として動かす

`harness/` から呼ぶ。stdin に `harness/ast.rb` が出力した JSON の AST を受け取り、
評価器 `SpinelSem.runProgram` で実行する。

    spinel-sem <cruby|spinel> [fuel] < program.json
    spinel-sem gen     # DSL の例から生成したプログラムを JSON で出す
    spinel-sem lean-src <Module> <path> < program.json   # AST を Lean のソースにする
    spinel-sem lean-result <cruby|spinel> [fuel] < program.json   # 結果を Lean の `RunResult` の項で出す
    spinel-sem lean-calls <cruby|spinel> <fuel> < program.json   # トップレベルの呼び出しの引数と値を Lean の項で出す
    spinel-sem lean-steps <cruby|spinel> <fuel> < program.json   # トップレベルの文ごとの状態と結果を Lean の項で出す
    spinel-sem tables < names.json   # harness/ast.rb が写している表を出す（harness/tables_check.rb が照合する）

出力の約束（CRuby の振る舞いに合わせ、ハーネスが同じ方法で比較できるようにする）:
- プログラムの stdout をそのまま stdout に出す
- Ruby の例外で止まったら stderr に `spinel-sem: <メッセージ> (<例外クラス>)` を出し、終了ステータス 1
- fuel 切れは `(LeanOutOfFuel)`、意味論の対象外は `(LeanOutOfModel)` を出し、終了ステータス 3
- JSON が読めないときは終了ステータス 4

この CLI（JSON の読み込みと、コンパイルされた評価器の実行）は証明の外で、テストのための道具。
-/

open Lean (Json)
open SpinelSem

namespace SpinelRun

def field (j : Json) (k : String) : Except String Json := j.getObjVal? k

def str (j : Json) (k : String) : Except String String := do (← field j k).getStr?

def arr (j : Json) (k : String) : Except String (Array Json) := do (← field j k).getArr?

/-- `when` のパターン。 -/
def decodePat (j : Json) : Except String CasePat := do
  match ← str j "t" with
  | "int" =>
    let s ← str j "v"
    match s.toInt? with
    | some n => pure (.int n)
    | none => throw s!"bad integer pattern: {s}"
  | "str" => pure (.str (← str j "v"))
  | "range" =>
    let lo ← str j "lo"
    let hi ← str j "hi"
    match lo.toInt?, hi.toInt? with
    | some a, some b => pure (.range a b (← (← field j "excl").getBool?))
    | _, _ => throw s!"bad range pattern: {lo}..{hi}"
  | "sym" => pure (.sym (← str j "v"))
  | "frange" => pure (.frange (← decodeLit (← field j "lo")) (← decodeLit (← field j "hi")) (← (← field j "excl").getBool?))
  | t => throw s!"unknown case pattern tag: {t}"
where
  /-- Float の範囲の端（`{t: "int"}`・`{t: "float"}`・`{t: "neg", arg: {t: "float"}}`） -/
  decodeLit (j : Json) : Except String RangeLit := do
    match ← str j "t" with
    | "int" =>
      match (← str j "v").toInt? with
      | some n => pure (.int n)
      | none => throw "bad integer in a range pattern"
    | "float" =>
      match (← str j "m").toNat?, (← str j "e").toInt? with
      | some m, some e => pure (.float false m e)
      | _, _ => throw "bad float in a range pattern"
    | "neg" =>
      let a ← field j "arg"
      match (← str a "m").toNat?, (← str a "e").toInt? with
      | some m, some e => pure (.float true m e)
      | _, _ => throw "bad negative literal in a range pattern"
    -- String のリテラル（`when "a".."m"`）
    | "str" => pure (.str (← str j "v"))
    -- 書かれていない端（`when 80..`）
    | "nil" => pure .nil
    | t => throw s!"unknown range pattern end: {t}"

/-- 多重代入の左辺。 -/
def decodeTarget (j : Json) : Except String MTarget := do
  match ← str j "t" with
  | "var" => pure (.var (← str j "name"))
  | "cvar" => pure (.cvar (← str j "name"))
  | "ivar" => pure (.ivar (← str j "name"))
  | t => throw s!"unknown assignment target tag: {t}"

/-- `rescue` の節の並び（else と retry の形と共有するために分けた）。 -/
def decodeArms (j : Json) : Except String (List RescueArm) :=
  do (← arr j "arms").toList.mapM fun a => do
    let classes ← (← arr a "classes").toList.mapM (·.getStr?)
    let var ← match a.getObjVal? "var" with
      | .ok .null => pure none
      | .ok t => pure (some (← decodeTarget t))
      | .error _ => pure none
    pure ({ classes, var } : RescueArm)

def encodeTarget : MTarget → Json
  | .var x => Json.mkObj [("t", "var"), ("name", x)]
  | .cvar x => Json.mkObj [("t", "cvar"), ("name", x)]
  | .ivar x => Json.mkObj [("t", "ivar"), ("name", x)]

def encodePat : CasePat → Json
  | .int n => Json.mkObj [("t", "int"), ("v", toString n)]
  | .str s => Json.mkObj [("t", "str"), ("v", s)]
  | .range a b x => Json.mkObj [("t", "range"), ("lo", toString a), ("hi", toString b), ("excl", Json.bool x)]
  | .sym s => Json.mkObj [("t", "sym"), ("v", s)]
  | .frange lo hi x => Json.mkObj [("t", "frange"), ("lo", litJ lo), ("hi", litJ hi), ("excl", Json.bool x)]
where
  litJ : RangeLit → Json
    | .int n => Json.mkObj [("t", "int"), ("v", toString n)]
    | .float neg m e =>
      let f := Json.mkObj [("t", "float"), ("m", toString m), ("e", toString e)]
      if neg then Json.mkObj [("t", "neg"), ("arg", f)] else f
    | .nil => Json.mkObj [("t", "nil")]
    | .str s => Json.mkObj [("t", "str"), ("v", s)]

partial def decodeExpr (j : Json) : Except String Expr := do
  match ← str j "t" with
  | "int" =>
    let s ← str j "v"
    match s.toInt? with
    | some n => pure (.int n)
    | none => throw s!"bad integer literal: {s}"
  | "true" => pure (.bool true)
  | "false" => pure (.bool false)
  | "nil" => pure .nil
  | "var" => pure (.var (← str j "name"))
  | "assign" => pure (.assign (← str j "name") (← decodeExpr (← field j "value")))
  | "neg" => pure (.neg (← decodeExpr (← field j "arg")))
  | "binop" =>
    let op ← str j "op"
    match BinOp.ofName? op with
    | some o => pure (.binop o (← decodeExpr (← field j "lhs")) (← decodeExpr (← field j "rhs")))
    | none => throw s!"unknown operator: {op}"
  -- 比較の演算子を左辺のメソッドとして呼ぶ形
  | "op_call" =>
    let op ← str j "op"
    match BinOp.ofName? op with
    | some o => pure (.opCall o (← decodeExpr (← field j "lhs")) (← decodeExpr (← field j "rhs")))
    | none => throw s!"unknown operator: {op}"
  | "if" =>
    pure (.ite (← decodeExpr (← field j "cond")) (← decodeExpr (← field j "then"))
      (← decodeExpr (← field j "else")))
  | "seq" => pure (.seq (← decodeExpr (← field j "first")) (← decodeExpr (← field j "second")))
  | "call" => pure (.call (← str j "name") (← (← arr j "args").toList.mapM decodeExpr))
  | "puts" => pure (.puts (← (← arr j "args").toList.mapM decodeExpr))
  | "p" => pure (.pOut (← (← arr j "args").toList.mapM decodeExpr))
  | "print" => pure (.printOut (← (← arr j "args").toList.mapM decodeExpr))
  | "while" => pure (.whileLoop (← decodeExpr (← field j "cond")) (← decodeExpr (← field j "body")))
  | "do_while" => pure (.doWhile (← decodeExpr (← field j "body")) (← decodeExpr (← field j "cond")))
  | "str" => pure (.str (← str j "v"))
  | "interp" => pure (.interp (← (← arr j "parts").toList.mapM decodeExpr))
  | "send" =>
    pure (.send (← decodeExpr (← field j "recv")) (← str j "name") (← (← arr j "args").toList.mapM decodeExpr))
  | "self" => pure .self
  | "ivar" => pure (.ivar (← str j "name"))
  | "ivar_set" => pure (.ivarSet (← str j "name") (← decodeExpr (← field j "value")))
  | "new" => pure (.new (← str j "class") (← (← arr j "args").toList.mapM decodeExpr))
  | "array" => pure (.arr (← (← arr j "elems").toList.mapM decodeExpr))
  | "hash" => pure (.hash (← (← arr j "elems").toList.mapM decodeExpr))
  | "send_block" =>
    pure (.sendBlock (← decodeExpr (← field j "recv")) (← str j "name") (← (← arr j "args").toList.mapM decodeExpr)
      (← (← arr j "params").toList.mapM (·.getStr?)) (← (← arr j "locals").toList.mapM (·.getStr?))
      (← decodeExpr (← field j "body")))
  | "yield" => pure (.yield (← (← arr j "args").toList.mapM decodeExpr))
  | "block_given" => pure .blockGiven
  | "next" => pure (.next (← decodeExpr (← field j "value")))
  | "break" => pure (.brk (← decodeExpr (← field j "value")))
  | "return" => pure (.ret (← decodeExpr (← field j "value")))
  | "call_block" =>
    pure (.callBlock (← str j "name") (← (← arr j "args").toList.mapM decodeExpr)
      (← (← arr j "params").toList.mapM (·.getStr?)) (← (← arr j "locals").toList.mapM (·.getStr?))
      (← decodeExpr (← field j "body")))
  | "cvar" => pure (.cvar (← str j "name"))
  | "cassign" => pure (.cassign (← str j "name") (← decodeExpr (← field j "value")))
  | "proc" =>
    let lam ← match ← field j "lambda" with
      | .bool b => pure b
      | _ => throw "proc: lambda must be a boolean"
    pure (.procLit lam (← (← arr j "params").toList.mapM (·.getStr?)) (← (← arr j "captures").toList.mapM (·.getStr?))
      (← decodeExpr (← field j "body")))
  | "call_proc" =>
    pure (.callProc (← str j "name") (← (← arr j "args").toList.mapM decodeExpr) (← decodeExpr (← field j "block")))
  | "send_proc" =>
    pure (.sendProc (← decodeExpr (← field j "recv")) (← str j "name") (← (← arr j "args").toList.mapM decodeExpr)
      (← decodeExpr (← field j "block")))
  | "float" =>
    let ms ← str j "m"
    let es ← str j "e"
    match ms.toNat?, es.toInt? with
    | some m, some e => pure (.float m e)
    | _, _ => throw s!"bad float literal: {ms}e{es}"
  | "and" => pure (.andOp (← decodeExpr (← field j "lhs")) (← decodeExpr (← field j "rhs")))
  | "or" => pure (.orOp (← decodeExpr (← field j "lhs")) (← decodeExpr (← field j "rhs")))
  | "not" => pure (.notOp (← decodeExpr (← field j "arg")))
  | "range" =>
    pure (.range (← decodeExpr (← field j "lo")) (← decodeExpr (← field j "hi")) (← (← field j "excl").getBool?))
  | "case" =>
    let arms ← (← arr j "arms").toList.mapM fun a => do (← a.getArr?).toList.mapM decodePat
    pure (.caseWhen (← decodeExpr (← field j "subject")) arms (← (← arr j "bodies").toList.mapM decodeExpr))
  | "sym" => pure (.sym (← str j "v"))
  | "const" => pure (.const (← str j "name"))
  | "const_set" => pure (.constSet (← str j "name") (← decodeExpr (← field j "value")))
  | "masgn" =>
    pure (.masgn (← (← arr j "targets").toList.mapM decodeTarget) (← (← arr j "values").toList.mapM decodeExpr))
  | "is_a" => pure (.isA (← decodeExpr (← field j "recv")) (← str j "class"))
  | "raise_c" => pure (.raiseC (← str j "class") (← decodeExpr (← field j "msg")))
  | "raise_v" => pure (.raiseV (← decodeExpr (← field j "value")))
  | "rescue" =>
    pure (.rescue (← decodeExpr (← field j "body")) (← decodeArms j) (← (← arr j "handlers").toList.mapM decodeExpr))
  -- else と retry のある rescue
  | "rescue_ex" =>
    let he ← match j.getObjVal? "else" with
      | .ok .null => pure false
      | .ok _ => pure true
      | .error _ => pure false
    let els ← if he then decodeExpr (← field j "else") else pure .nil
    pure (.rescueEx (← decodeExpr (← field j "body")) (← decodeArms j) (← (← arr j "handlers").toList.mapM decodeExpr) els he)
  | "retry" => pure .retry
  | "ensure" => pure (.ensure (← decodeExpr (← field j "body")) (← decodeExpr (← field j "ensure")))
  | t => throw s!"unknown expression tag: {t}"

def decodeDef (j : Json) : Except String MethodDef := do
  let params ← (← arr j "params").toList.mapM (·.getStr?)
  let blockParam ← match j.getObjVal? "block" with
    | .ok (.str b) => pure (some b)
    | _ => pure none
  let defaults ← match j.getObjVal? "defaults" with
    | .ok (.arr ds) => ds.toList.mapM decodeExpr
    | _ => pure []
  let rest ← match j.getObjVal? "rest" with
    | .ok (.str r) => pure (some r)
    | _ => pure none
  pure { name := ← str j "name", params, body := ← decodeExpr (← field j "body"), blockParam, defaults, rest }

def decodeMember (j : Json) : Except String ClassMember := do
  match ← str j "t" with
  | "reader" => pure (.reader (← str j "name"))
  | "writer" => pure (.writer (← str j "name"))
  | "def" => pure (.defn (← decodeDef j))
  | t => throw s!"unknown class member tag: {t}"

def decodeTop (j : Json) : Except String TopStmt := do
  match ← str j "t" with
  | "def" => pure (.defn (← decodeDef j))
  | "expr" => pure (.expr (← decodeExpr (← field j "e")))
  | "class" =>
    let parent : Option String := match j.getObjValAs? String "parent" with
      | .ok p => some p
      | .error _ => none
    -- Struct のクラスはメンバーの名前の並び `struct`
    let struct ← match j.getObjVal? "struct" with
      | .ok .null => pure none
      | .ok a => pure (some (← (← a.getArr?).toList.mapM (·.getStr?)))
      | .error _ => pure none
    -- Data のクラス・モジュール・include
    let data := match j.getObjValAs? Bool "data" with | .ok b => b | .error _ => false
    let isModule := match j.getObjValAs? Bool "module" with | .ok b => b | .error _ => false
    let includes ← match j.getObjVal? "includes" with
      | .ok .null => pure []
      | .ok a => (← a.getArr?).toList.mapM (·.getStr?)
      | .error _ => pure []
    -- モジュールの関数 `def self.f`
    let smethods ← match j.getObjVal? "smethods" with
      | .ok .null => pure []
      | .ok a => (← a.getArr?).toList.mapM decodeDef
      | .error _ => pure []
    let name ← str j "name"
    let members ← (← arr j "members").toList.mapM decodeMember
    let cd : ClassDef := { name, members, parent, struct }
    pure (.classDef { cd with data, isModule, includes, smethods })
  | t => throw s!"unknown top-level tag: {t}"

def decodeProgram (j : Json) : Except String Program := do
  (← j.getArr?).toList.mapM decodeTop

/-! ## AST → JSON（`harness/ast.rb` と同じ形。Prism での再パース結果と突き合わせる） -/

partial def encodeExpr : Expr → Json
  | .int n => Json.mkObj [("t", "int"), ("v", toString n)]
  | .bool true => Json.mkObj [("t", "true")]
  | .bool false => Json.mkObj [("t", "false")]
  | .nil => Json.mkObj [("t", "nil")]
  | .var x => Json.mkObj [("t", "var"), ("name", x)]
  | .assign x e => Json.mkObj [("t", "assign"), ("name", x), ("value", encodeExpr e)]
  | .neg e => Json.mkObj [("t", "neg"), ("arg", encodeExpr e)]
  | .binop op a b => Json.mkObj [("t", "binop"), ("op", op.name), ("lhs", encodeExpr a), ("rhs", encodeExpr b)]
  | .opCall op a b => Json.mkObj [("t", "op_call"), ("op", op.name), ("lhs", encodeExpr a), ("rhs", encodeExpr b)]
  | .ite c t e => Json.mkObj [("t", "if"), ("cond", encodeExpr c), ("then", encodeExpr t), ("else", encodeExpr e)]
  | .seq a b => Json.mkObj [("t", "seq"), ("first", encodeExpr a), ("second", encodeExpr b)]
  | .call f args => Json.mkObj [("t", "call"), ("name", f), ("args", Json.arr (args.map encodeExpr).toArray)]
  | .puts args => Json.mkObj [("t", "puts"), ("args", Json.arr (args.map encodeExpr).toArray)]
  | .pOut args => Json.mkObj [("t", "p"), ("args", Json.arr (args.map encodeExpr).toArray)]
  | .printOut args => Json.mkObj [("t", "print"), ("args", Json.arr (args.map encodeExpr).toArray)]
  | .whileLoop c b => Json.mkObj [("t", "while"), ("cond", encodeExpr c), ("body", encodeExpr b)]
  | .doWhile b c => Json.mkObj [("t", "do_while"), ("body", encodeExpr b), ("cond", encodeExpr c)]
  | .str s => Json.mkObj [("t", "str"), ("v", s)]
  | .interp parts => Json.mkObj [("t", "interp"), ("parts", Json.arr (parts.map encodeExpr).toArray)]
  | .send r f args => Json.mkObj [("t", "send"), ("recv", encodeExpr r), ("name", f),
      ("args", Json.arr (args.map encodeExpr).toArray)]
  | .self => Json.mkObj [("t", "self")]
  | .ivar x => Json.mkObj [("t", "ivar"), ("name", x)]
  | .ivarSet x e => Json.mkObj [("t", "ivar_set"), ("name", x), ("value", encodeExpr e)]
  | .new c args => Json.mkObj [("t", "new"), ("class", c), ("args", Json.arr (args.map encodeExpr).toArray)]
  | .arr es => Json.mkObj [("t", "array"), ("elems", Json.arr (es.map encodeExpr).toArray)]
  | .hash es => Json.mkObj [("t", "hash"), ("elems", Json.arr (es.map encodeExpr).toArray)]
  | .sendBlock r f args ps ls body => Json.mkObj [("t", "send_block"), ("recv", encodeExpr r), ("name", f),
      ("args", Json.arr (args.map encodeExpr).toArray), ("params", Json.arr (ps.map Json.str).toArray),
      ("locals", Json.arr (ls.map Json.str).toArray), ("body", encodeExpr body)]
  | .yield args => Json.mkObj [("t", "yield"), ("args", Json.arr (args.map encodeExpr).toArray)]
  | .float m e => Json.mkObj [("t", "float"), ("m", toString m), ("e", toString e)]
  | .blockGiven => Json.mkObj [("t", "block_given")]
  | .next e => Json.mkObj [("t", "next"), ("value", encodeExpr e)]
  | .brk e => Json.mkObj [("t", "break"), ("value", encodeExpr e)]
  | .ret e => Json.mkObj [("t", "return"), ("value", encodeExpr e)]
  | .callBlock f args ps ls body => Json.mkObj [("t", "call_block"), ("name", f),
      ("args", Json.arr (args.map encodeExpr).toArray), ("params", Json.arr (ps.map Json.str).toArray),
      ("locals", Json.arr (ls.map Json.str).toArray), ("body", encodeExpr body)]
  | .cvar x => Json.mkObj [("t", "cvar"), ("name", x)]
  | .cassign x e => Json.mkObj [("t", "cassign"), ("name", x), ("value", encodeExpr e)]
  | .procLit lam ps cs body => Json.mkObj [("t", "proc"), ("lambda", Json.bool lam),
      ("params", Json.arr (ps.map Json.str).toArray), ("captures", Json.arr (cs.map Json.str).toArray),
      ("body", encodeExpr body)]
  | .callProc f args pe => Json.mkObj [("t", "call_proc"), ("name", f),
      ("args", Json.arr (args.map encodeExpr).toArray), ("block", encodeExpr pe)]
  | .sendProc r f args pe => Json.mkObj [("t", "send_proc"), ("recv", encodeExpr r), ("name", f),
      ("args", Json.arr (args.map encodeExpr).toArray), ("block", encodeExpr pe)]
  | .andOp a b => Json.mkObj [("t", "and"), ("lhs", encodeExpr a), ("rhs", encodeExpr b)]
  | .orOp a b => Json.mkObj [("t", "or"), ("lhs", encodeExpr a), ("rhs", encodeExpr b)]
  | .notOp e => Json.mkObj [("t", "not"), ("arg", encodeExpr e)]
  | .range a b x => Json.mkObj [("t", "range"), ("lo", encodeExpr a), ("hi", encodeExpr b), ("excl", Json.bool x)]
  | .sym s => Json.mkObj [("t", "sym"), ("v", s)]
  | .const x => Json.mkObj [("t", "const"), ("name", x)]
  | .constSet x e => Json.mkObj [("t", "const_set"), ("name", x), ("value", encodeExpr e)]
  | .masgn ts es =>
    Json.mkObj [("t", "masgn"), ("targets", Json.arr (ts.map encodeTarget).toArray), ("values", Json.arr (es.map encodeExpr).toArray)]
  | .caseWhen sub arms bodies => Json.mkObj [("t", "case"), ("subject", encodeExpr sub),
      ("arms", Json.arr (arms.map fun ps => Json.arr (ps.map encodePat).toArray).toArray),
      ("bodies", Json.arr (bodies.map encodeExpr).toArray)]
  | .isA e c => Json.mkObj [("t", "is_a"), ("recv", encodeExpr e), ("class", c)]
  | .raiseC c e => Json.mkObj [("t", "raise_c"), ("class", c), ("msg", encodeExpr e)]
  | .raiseV e => Json.mkObj [("t", "raise_v"), ("value", encodeExpr e)]
  | .rescue b arms hs => Json.mkObj [("t", "rescue"), ("body", encodeExpr b),
      ("arms", Json.arr (arms.map fun a => Json.mkObj [("classes", Json.arr (a.classes.map Json.str).toArray),
        ("var", match a.var with | some t => encodeTarget t | none => Json.null)]).toArray),
      ("handlers", Json.arr (hs.map encodeExpr).toArray)]
  | .ensure b e => Json.mkObj [("t", "ensure"), ("body", encodeExpr b), ("ensure", encodeExpr e)]
  | .rescueEx b arms hs e he => Json.mkObj [("t", "rescue_ex"), ("body", encodeExpr b),
      ("arms", Json.arr (arms.map fun a => Json.mkObj [("classes", Json.arr (a.classes.map Json.str).toArray),
        ("var", match a.var with | some t => encodeTarget t | none => Json.null)]).toArray),
      ("handlers", Json.arr (hs.map encodeExpr).toArray), ("else", if he then encodeExpr e else Json.null)]
  | .retry => Json.mkObj [("t", "retry")]

def encodeDef (m : MethodDef) : Json :=
  Json.mkObj ([("t", Json.str "def"), ("name", Json.str m.name), ("params", Json.arr (m.params.map Json.str).toArray),
    ("body", encodeExpr m.body)] ++ (match m.blockParam with | some b => [("block", Json.str b)] | none => [])
    ++ (if m.defaults.isEmpty then [] else [("defaults", Json.arr (m.defaults.map encodeExpr).toArray)])
    ++ (match m.rest with | some r => [("rest", Json.str r)] | none => []))

def encodeTop : TopStmt → Json
  | .defn m => encodeDef m
  | .expr e => Json.mkObj [("t", "expr"), ("e", encodeExpr e)]
  | .classDef cd => Json.mkObj ([("t", Json.str "class"), ("name", Json.str cd.name), ("members", Json.arr (cd.members.map fun
      | .reader x => Json.mkObj [("t", "reader"), ("name", x)]
      | .writer x => Json.mkObj [("t", "writer"), ("name", x)]
      | .defn m => encodeDef m).toArray)] ++ (match cd.parent with | some p => [("parent", Json.str p)] | none => []) ++
      (match cd.struct with | some xs => [("struct", Json.arr (xs.map Json.str).toArray)] | none => []) ++
      (if cd.data then [("data", Json.bool true)] else []) ++ (if cd.isModule then [("module", Json.bool true)] else []) ++
      (if cd.includes.isEmpty then [] else [("includes", Json.arr (cd.includes.map Json.str).toArray)]) ++
      (if cd.smethods.isEmpty then [] else [("smethods", Json.arr (cd.smethods.map encodeDef).toArray)]))

def encodeProgram (p : Program) : Json := Json.arr (p.map encodeTop).toArray

/-! ## AST → Lean のソース（`spinel-sem lean-src`）

Ruby のファイルを `lean/SpinelSem/FromRuby/*.lean` の定義にする（`harness/ruby_to_lean.rb` から呼ぶ）。
差分テストと同じ JSON の読み込み（`decodeProgram`）を通すので、証明の対象の AST と差分テストで動かす AST は同じもの。 -/

def leanStr (s : String) : String := s.quote

def leanInt (n : Int) : String := if n < 0 then s!"({n})" else toString n

def binOpLeanName : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .mod => "mod"
  | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge" | .eq => "eq" | .ne => "ne"

def patToLean : CasePat → String
  | .int n => s!"(.int {leanInt n})"
  | .str s => s!"(.str {leanStr s})"
  | .range a b x => s!"(.range {leanInt a} {leanInt b} {x})"
  | .sym s => s!"(.sym {leanStr s})"
  | .frange lo hi x => s!"(.frange {litL lo} {litL hi} {x})"
where
  litL : RangeLit → String
    | .int n => s!"(.int {leanInt n})"
    | .float neg m e => s!"(.float {neg} {m} {leanInt e})"
    | .nil => ".nil"
    | .str s => s!"(.str {leanStr s})"

/-- 多重代入の左辺。 -/
def targetToLean : MTarget → String
  | .var x => s!"(.var {leanStr x})"
  | .cvar x => s!"(.cvar {leanStr x})"
  | .ivar x => s!"(.ivar {leanStr x})"

def targetsToLean (ts : List MTarget) : String := s!"[{", ".intercalate (ts.map targetToLean)}]"

/-- `when` のパターンの並び。 -/
def armsToLean (arms : List (List CasePat)) : String :=
  s!"[{", ".intercalate (arms.map fun ps => s!"[{", ".intercalate (ps.map patToLean)}]")}]"

/-- `rescue` の節の並び。 -/
def rescueArmsToLean (arms : List RescueArm) : String :=
  let one (a : RescueArm) : String :=
    let v := match a.var with | some t => s!"some {targetToLean t}" | none => "none"
    s!"\{ classes := [{", ".intercalate (a.classes.map leanStr)}], var := {v} }"
  s!"[{", ".intercalate (arms.map one)}]"

partial def exprToLean : Expr → String
  | .int n => s!"(.int {leanInt n})"
  | .bool b => s!"(.bool {b})"
  | .nil => ".nil"
  | .var x => s!"(.var {leanStr x})"
  | .assign x e => s!"(.assign {leanStr x} {exprToLean e})"
  | .neg e => s!"(.neg {exprToLean e})"
  | .binop op a b => s!"(.binop .{binOpLeanName op} {exprToLean a} {exprToLean b})"
  | .opCall op a b => s!"(.opCall .{binOpLeanName op} {exprToLean a} {exprToLean b})"
  | .ite c t e => s!"(.ite {exprToLean c} {exprToLean t} {exprToLean e})"
  | .seq a b => s!"(.seq {exprToLean a} {exprToLean b})"
  | .call f args => s!"(.call {leanStr f} [{", ".intercalate (args.map exprToLean)}])"
  | .puts args => s!"(.puts [{", ".intercalate (args.map exprToLean)}])"
  | .pOut args => s!"(.pOut [{", ".intercalate (args.map exprToLean)}])"
  | .printOut args => s!"(.printOut [{", ".intercalate (args.map exprToLean)}])"
  | .whileLoop c b => s!"(.whileLoop {exprToLean c} {exprToLean b})"
  | .doWhile b c => s!"(.doWhile {exprToLean b} {exprToLean c})"
  | .str s => s!"(.str {leanStr s})"
  | .interp parts => s!"(.interp [{", ".intercalate (parts.map exprToLean)}])"
  | .send r f args => s!"(.send {exprToLean r} {leanStr f} [{", ".intercalate (args.map exprToLean)}])"
  | .self => ".self"
  | .ivar x => s!"(.ivar {leanStr x})"
  | .ivarSet x e => s!"(.ivarSet {leanStr x} {exprToLean e})"
  | .new c args => s!"(.new {leanStr c} [{", ".intercalate (args.map exprToLean)}])"
  | .arr es => s!"(.arr [{", ".intercalate (es.map exprToLean)}])"
  | .hash es => s!"(.hash [{", ".intercalate (es.map exprToLean)}])"
  | .sendBlock r f args ps ls body =>
    s!"(.sendBlock {exprToLean r} {leanStr f} [{", ".intercalate (args.map exprToLean)}] [{", ".intercalate (ps.map leanStr)}] [{", ".intercalate (ls.map leanStr)}] {exprToLean body})"
  | .yield args => s!"(.yield [{", ".intercalate (args.map exprToLean)}])"
  | .float m e => s!"(.float {m} {leanInt e})"
  | .blockGiven => ".blockGiven"
  | .next e => s!"(.next {exprToLean e})"
  | .brk e => s!"(.brk {exprToLean e})"
  | .ret e => s!"(.ret {exprToLean e})"
  | .callBlock f args ps ls body =>
    s!"(.callBlock {leanStr f} [{", ".intercalate (args.map exprToLean)}] [{", ".intercalate (ps.map leanStr)}] [{", ".intercalate (ls.map leanStr)}] {exprToLean body})"
  | .cvar x => s!"(.cvar {leanStr x})"
  | .cassign x e => s!"(.cassign {leanStr x} {exprToLean e})"
  | .procLit lam ps cs body =>
    s!"(.procLit {lam} [{", ".intercalate (ps.map leanStr)}] [{", ".intercalate (cs.map leanStr)}] {exprToLean body})"
  | .callProc f args pe => s!"(.callProc {leanStr f} [{", ".intercalate (args.map exprToLean)}] {exprToLean pe})"
  | .sendProc r f args pe =>
    s!"(.sendProc {exprToLean r} {leanStr f} [{", ".intercalate (args.map exprToLean)}] {exprToLean pe})"
  | .andOp a b => s!"(.andOp {exprToLean a} {exprToLean b})"
  | .orOp a b => s!"(.orOp {exprToLean a} {exprToLean b})"
  | .notOp e => s!"(.notOp {exprToLean e})"
  | .range a b x => s!"(.range {exprToLean a} {exprToLean b} {x})"
  | .sym s => s!"(.sym {leanStr s})"
  | .const x => s!"(.const {leanStr x})"
  | .constSet x e => s!"(.constSet {leanStr x} {exprToLean e})"
  | .masgn ts es => s!"(.masgn {targetsToLean ts} [{", ".intercalate (es.map exprToLean)}])"
  | .caseWhen sub arms bodies =>
    s!"(.caseWhen {exprToLean sub} {armsToLean arms} [{", ".intercalate (bodies.map exprToLean)}])"
  | .isA e c => s!"(.isA {exprToLean e} {leanStr c})"
  | .raiseC c e => s!"(.raiseC {leanStr c} {exprToLean e})"
  | .raiseV e => s!"(.raiseV {exprToLean e})"
  | .rescue b arms hs => s!"(.rescue {exprToLean b} {rescueArmsToLean arms} [{", ".intercalate (hs.map exprToLean)}])"
  | .ensure b e => s!"(.ensure {exprToLean b} {exprToLean e})"
  | .rescueEx b arms hs e he =>
    s!"(.rescueEx {exprToLean b} {rescueArmsToLean arms} [{", ".intercalate (hs.map exprToLean)}] {exprToLean e} {he})"
  | .retry => ".retry"

/-! ## AST → 読める Lean のコード（`RubyM` の do 記法）

翻訳 `denote` を展開した形を、人が読める Lean のソースとして出す。出力は証明の外だが、
生成物の中で `denote call «m».body = Code.«m» call` を証明する（simp の集合 `denote_unfold`: `denote` の展開とモナドの法則）ので、
この出力が翻訳と違えばビルドが失敗する。

`(← e)` は Lean が囲む do の要素の直前に持ち上げるので、条件や while の本体・if の枝は `do` で囲み、
持ち上げが外に出ないようにする。 -/

/-- 生成したコード `code` が呼び出し先 `call` を使っていないときに、定義の前につける行。どのメソッドのコードも同じ形
`(call : Callee) : RubyM Value` にそろえるので（一致の定理 `«m_eq»` と仕様の証明がそう扱う）、呼び出しのないメソッドでは `call` を
使わない。その定義だけ「使っていない変数」の警告を切る。文字列リテラルの中と、`.call` のように前に `.` がつく名前は数えない。 -/
def unusedCallNote (code : String) : String :=
  let isId (ch : Char) : Bool := ch.isAlphanum || ch == '_' || ch == '.' || ch == '\''
  let step (acc : Bool × Bool × Bool × String) (ch : Char) : Bool × Bool × Bool × String :=
    let (found, inStr, esc, tok) := acc
    if inStr then
      if esc then (found, true, false, "")
      else if ch == '\\' then (found, true, true, "")
      else if ch == '"' then (found, false, false, "")
      else (found, true, false, "")
    else if ch == '"' then (found || tok == "call", true, false, "")
    else if isId ch then (found, false, false, tok.push ch)
    else (found || tok == "call", false, false, "")
  let (found, _, _, tok) := code.foldl step (false, false, false, "")
  if found || tok == "call" then "" else "set_option linter.unusedVariables false in\n"

def binOpCodeName : BinOp → String := binOpLeanName

/-- 計算しなくてよい値（`pure v` の `v`）。`(← pure v)` の代わりに `v` と書く（`pure_bind` で同じ）。 -/
def pureVal? : Expr → Option String
  | .bool b => some s!"(.bool {b})"
  | .nil => some ".nil"
  | _ => none

/-- 右に入れ子にした文の並び `.seq a (.seq b c)` を `[a, b, c]` に。 -/
def seqParts : Expr → List Expr
  | .seq a b => a :: seqParts b
  | e => [e]

/-- `blockCode`・`stmtCode` がいつも複数行で書く形。 -/
def isLoopStmt : Expr → Bool
  | .whileLoop .. | .doWhile .. => true
  | _ => false

mutual
/-- `(← e)` の位置。 -/
partial def liftCode (lv : Nat) (e : Expr) : Except String String :=
  match pureVal? e with
  | some v => pure v
  | none => do pure s!"(← {← exprCode lv e})"

/-- 式の位置（1行）。持ち上げ `(← ...)` を含んでよい。 -/
partial def exprCode (lv : Nat) : Expr → Except String String
  | .int n => pure s!"lit {leanInt n}"
  | .bool b => pure s!"pure (.bool {b})"
  | .nil => pure "pure .nil"
  | .var x => pure s!"var {leanStr x}"
  | .assign x e => do pure s!"assign {leanStr x} {← liftCode lv e}"
  | .neg e => do pure s!"neg {← liftCode lv e}"
  | .binop op a b => do pure s!"binop .{binOpCodeName op} {← liftCode lv a} {← liftCode lv b}"
  | .opCall op a b => do pure s!"binopM call .{binOpCodeName op} {← liftCode lv a} {← liftCode lv b}"
  | .call f args => do pure s!"call {leanStr f} {← argsCode lv args}"
  | .puts args => do pure s!"puts {← argsCode lv args}"
  | .pOut args => do pure s!"pM call {← argsCode lv args}"
  | .printOut args => do pure s!"printM {← argsCode lv args}"
  | .str s => pure s!"strLit {leanStr s}"
  | .interp parts => do pure s!"interp {← argsCode lv parts}"
  | .send r f args => do pure s!"dispatch call {← liftCode lv r} {leanStr f} {← argsCode lv args}"
  | .self => pure "selfVal"
  | .ivar x => pure s!"ivar {leanStr x}"
  | .ivarSet x e => do pure s!"ivarSet {leanStr x} {← liftCode lv e}"
  | .new c args => do pure s!"newObj call {leanStr c} {← argsCode lv args}"
  | .arr es => do pure s!"arrLit {← argsCode lv es}"
  | .hash es => do pure s!"hashLit {← argsCode lv es}"
  | .sendBlock r f args ps ls body => do
    pure s!"sendBlock call {← liftCode lv r} {leanStr f} {← argsCode lv args} (blockM [{", ".intercalate (ps.map leanStr)}] [{", ".intercalate (ls.map leanStr)}] (do\n{← blockCode (lv + 1) body}{indent lv}))"
  | .yield args => do pure s!"yieldM {← argsCode lv args}"
  | .float m e => pure s!"floatLitM {m} {leanInt e}"
  | .blockGiven => pure "blockGivenM"
  | .next e => do pure s!"nextM {← liftCode lv e}"
  | .brk e => do pure s!"breakM {← liftCode lv e}"
  | .ret e => do pure s!"returnM {← liftCode lv e}"
  | .callBlock f args ps ls body => do
    pure s!"callBlockM call {leanStr f} {← argsCode lv args} (blockM [{", ".intercalate (ps.map leanStr)}] [{", ".intercalate (ls.map leanStr)}] (do\n{← blockCode (lv + 1) body}{indent lv}))"
  | .cvar x => pure s!"cvar {leanStr x}"
  | .cassign x e => do pure s!"cassign {leanStr x} {← liftCode lv e}"
  -- Proc の本体は意味論の AST のまま（呼ぶときに翻訳する）
  | .procLit lam ps cs body =>
    pure s!"procM {lam} [{", ".intercalate (ps.map leanStr)}] [{", ".intercalate (cs.map leanStr)}] {exprToLean body}"
  -- `&blk` を受け取るメソッドに書いたブロックなら、最後に `true`（`homeO` がその break / return を受け止める）
  | .callProc f args pe => do
    pure s!"callProcM call {leanStr f} {← argsCode lv args} {← liftCode lv pe}{if pe.isBlockLit then " true" else ""}"
  | .sendProc r f args pe => do
    pure s!"sendProcM call {← liftCode lv r} {leanStr f} {← argsCode lv args} {← liftCode lv pe}{if pe.isBlockLit then " true" else ""}"
  | .ite c t e => do
    pure s!"(if (← {← exprCode lv c}).truthy then (do {← exprCode lv t}) else (do {← exprCode lv e}))"
  | .andOp a b => do pure s!"andM (do {← exprCode lv a}) (do {← exprCode lv b})"
  | .orOp a b => do pure s!"orM (do {← exprCode lv a}) (do {← exprCode lv b})"
  | .notOp e => do pure s!"notM {← liftCode lv e}"
  | .range a b x => do pure s!"rangeM {x} {← liftCode lv a} {← liftCode lv b}"
  | .sym s => pure s!"symLit {leanStr s}"
  | .const x => pure s!"constM {leanStr x}"
  | .constSet x e => do pure s!"constSetM {leanStr x} {← liftCode lv e}"
  | .masgn ts es => do pure s!"masgnM {targetsToLean ts} {← argsCode lv es}"
  | .caseWhen sub arms bodies => do
    let bs ← bodies.mapM fun b => do pure s!"(do\n{← blockCode (lv + 2) b}{indent (lv + 1)})"
    pure s!"caseM {← liftCode lv sub} {armsToLean arms} [\n{indent (lv + 1)}{(",\n" ++ indent (lv + 1)).intercalate bs}]"
  | .isA e c => do pure s!"isAM {leanStr c} {← liftCode lv e}"
  | .raiseC c e => do pure s!"raiseCM {leanStr c} {← liftCode lv e}"
  | .raiseV e => do pure s!"raiseVM {← liftCode lv e}"
  | .rescue b arms hs => do
    let bs ← hs.mapM fun h => do pure s!"(do\n{← blockCode (lv + 2) h}{indent (lv + 1)})"
    pure s!"rescueM (do\n{← blockCode (lv + 1) b}{indent lv}) {rescueArmsToLean arms} [\n{indent (lv + 1)}{(",\n" ++ indent (lv + 1)).intercalate bs}]"
  | .ensure b e => do
    pure s!"ensureM (do\n{← blockCode (lv + 1) b}{indent lv}) (do\n{← blockCode (lv + 1) e}{indent lv})"
  | .rescueEx b arms hs e he => do
    let bs ← hs.mapM fun h => do pure s!"(do\n{← blockCode (lv + 2) h}{indent (lv + 1)})"
    let es ← if he then pure s!"(do\n{← blockCode (lv + 1) e}{indent lv})" else pure "(pure .nil)"
    pure s!"rescueExM (do\n{← blockCode (lv + 1) b}{indent lv}) {rescueArmsToLean arms} [\n{indent (lv + 1)}{(",\n" ++ indent (lv + 1)).intercalate bs}] {es} {he}"
  | .retry => pure "retryM"
  -- `x = begin a; b end` など: 文を順に実行して最後の値を使う。どの文も1行に書けるなら `(do let _ ← a; b)` と1行にする
  -- （後ろに引数が続く位置 `andM (do ...) (do ...)` で複数行の do を書くと、次の引数が字下げの規則で読めない。
  -- パターンマッチの読み替えが作る形。docs/decisions/2026-12-18-pattern-matching.md）
  -- 文はどれも一度だけ書き出す（1行に収まらなかったときに書き出し直すと、入れ子の深さに対して指数的になる）
  | .seq a b => do
    let parts := seqParts (.seq a b)
    let n := parts.length
    -- (1行に書けるか, 1行の形, 複数行の do の1行)
    let ss ← (parts.zipIdx).mapM fun (e, i) => do
      let last := i + 1 == n
      if isLoopStmt e then
        let s ← if last then blockCode (lv + 1) e else stmtCode (lv + 1) e
        pure (false, "", s)
      else
        let s ← exprCode (lv + 1) e
        pure (!s.contains '\n', s, if last then s!"{indent (lv + 1)}{s}\n" else s!"{indent (lv + 1)}let _ ← {s}\n")
    if ss.all (·.1) then
      let xs := ss.map (·.2.1)
      pure s!"(do {"; ".intercalate ((xs.dropLast.map (s!"let _ ← " ++ ·)) ++ xs.getLast?.toList)})"
    else
      pure s!"(do\n{String.join (ss.map (·.2.2))}{indent lv})"
  -- `x = while ... end` など: while の値（`break` の値か nil）を使う
  | .whileLoop c b => whileCode lv c b
  | .doWhile b c => doWhileCode lv b c

partial def argsCode (lv : Nat) (args : List Expr) : Except String String := do
  let xs ← args.mapM fun a => do
    match pureVal? a with
    | some v => pure v
    | none => pure s!"← {← exprCode lv a}"
  pure s!"[{", ".intercalate xs}]"

/-- 文の並び（do の中身）。`lv` は字下げの深さ。 -/
partial def blockCode (lv : Nat) : Expr → Except String String
  | .seq a b => do pure ((← stmtCode lv a) ++ (← blockCode lv b))
  | .ite c t e => do
    pure s!"{indent lv}if (← {← exprCode lv c}).truthy then\n{← blockCode (lv + 1) t}{indent lv}else\n{← blockCode (lv + 1) e}"
  | .whileLoop c b => do pure s!"{indent lv}{← whileCode lv c b}\n"
  | .doWhile b c => do pure s!"{indent lv}{← doWhileCode lv b c}\n"
  | e => do pure s!"{indent lv}{← exprCode lv e}\n"

/-- 値を捨てる文。 -/
partial def stmtCode (lv : Nat) : Expr → Except String String
  | .ite c t e => do
    pure s!"{indent lv}let _ ← if (← {← exprCode lv c}).truthy then (do\n{← blockCode (lv + 2) t}{indent (lv + 1)}) else (do\n{← blockCode (lv + 2) e}{indent (lv + 1)})\n"
  | .whileLoop c b => do pure s!"{indent lv}let _ ← {← whileCode lv c b}\n"
  | .doWhile b c => do pure s!"{indent lv}let _ ← {← doWhileCode lv b c}\n"
  | .seq _ _ => throw "lean-code: nested sequence"
  | e => do pure s!"{indent lv}let _ ← {← exprCode lv e}\n"

partial def whileCode (lv : Nat) (c b : Expr) : Except String String := do
  pure s!"whileM (do {← exprCode lv c}) (do\n{← blockCode (lv + 1) b}{indent lv})"

/-- `begin ... end while c`: 本体が先。 -/
partial def doWhileCode (lv : Nat) (b c : Expr) : Except String String := do
  pure s!"doWhileM (do\n{← blockCode (lv + 1) b}{indent lv}) (do {← exprCode lv c})"
end

/-- Lean の識別子として `«name»` で書けるメソッド名か（Ruby の識別子の形だけ許す。末尾の `?` / `!` / `=` は可）。 -/
def leanSafeName (s : String) : Bool :=
  let core := if s.endsWith "?" || s.endsWith "!" || s.endsWith "=" then String.ofList s.toList.dropLast else s
  -- `<=>`（Lean の名前は `«<=>»`）
  s == "<=>" || (!core.isEmpty && core.all (fun c => c.isAlphanum || c == '_') && s != "program")

/-- コメントに書く引数の並び（`&blk` を含む）。 -/
def rubyParams (m : MethodDef) : String :=
  ", ".intercalate ((if m.params.isEmpty then [] else [m.paramsRuby]) ++ (match m.rest with | some r => ["*" ++ r] | none => []) ++
    (match m.blockParam with | some b => ["&" ++ b] | none => []))

/-- `&blk` の引数。なければ何も書かない。 -/
def blockParamLean (m : MethodDef) : String :=
  match m.blockParam with
  | some b => s!"\n  blockParam := some {leanStr b}"
  | none => ""

/-- 可変長引数の名前。なければ何も書かない。 -/
def restLean (m : MethodDef) : String :=
  match m.rest with
  | some r => s!"\n  rest := some {leanStr r}"
  | none => ""

/-- 既定引数の式。なければ何も書かない。 -/
def defaultsLean (m : MethodDef) : String :=
  if m.defaults.isEmpty then "" else s!"\n  defaults := [{", ".intercalate (m.defaults.map exprToLean)}]"

def programToLean (modName srcPath : String) (p : Program) : Except String String := do
  let mut defs : Array String := #[]
  let mut codes : Array String := #[]
  let mut stmts : Array String := #[]
  let mut seen : List String := []
  for t in p do
    match t with
    | .classDef cd =>
      unless leanSafeName cd.name do throw s!"class name not supported by lean-src: {cd.name}"
      if seen.contains cd.name then throw s!"defined twice: {cd.name}"
      seen := cd.name :: seen
      let mut mems : Array String := #[]
      let mut mseen : List String := []
      for mem in cd.members do
        match mem with
        | .reader x =>
          mems := mems.push s!".reader {leanStr x}"
        | .writer x =>
          mems := mems.push s!".writer {leanStr x}"
        | .defn m =>
          unless leanSafeName m.name do throw s!"method name not supported by lean-src: {cd.name}#{m.name}"
          if mseen.contains m.name then throw s!"method defined twice: {cd.name}#{m.name}"
          mseen := m.name :: mseen
          let q := s!"{cd.name}.«{m.name}»"
          defs := defs.push s!"/-- `{if cd.isModule then "module" else "class"} {cd.name}` の `def {m.name}({rubyParams m})` -/
def {q} : MethodDef where
  name := {leanStr m.name}
  params := [{", ".intercalate (m.params.map leanStr)}]
  body := {exprToLean m.body}{blockParamLean m}{defaultsLean m}{restLean m}
"
          let code ← blockCode 1 m.body
          codes := codes.push s!"{unusedCallNote code}/-- `{if cd.isModule then "module" else "class"} {cd.name}` の `def {m.name}({rubyParams m})` を翻訳した Lean のコード。 -/
def {q} (call : Callee) : RubyM Value := do
{code}
/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem {cd.name}.«{m.name}_eq» (call : Callee) : denote call {modName}.{q}.body = {q} call := by
  simp only [{modName}.{q}, {q}, denote_unfold] <;> rfl
"
          mems := mems.push s!".defn {q}"
      -- モジュール・クラスの関数 `def self.f`
      let mut sms : Array String := #[]
      for m in cd.smethods do
        unless leanSafeName m.name do throw s!"method name not supported by lean-src: {cd.name}.{m.name}"
        if mseen.contains ("self." ++ m.name) then throw s!"method defined twice: {cd.name}.{m.name}"
        mseen := ("self." ++ m.name) :: mseen
        let q := s!"{cd.name}.«self.{m.name}»"
        defs := defs.push s!"/-- `{if cd.isModule then "module" else "class"} {cd.name}` の `def self.{m.name}({rubyParams m})` -/
def {q} : MethodDef where
  name := {leanStr m.name}
  params := [{", ".intercalate (m.params.map leanStr)}]
  body := {exprToLean m.body}{blockParamLean m}{defaultsLean m}{restLean m}
"
        let code ← blockCode 1 m.body
        codes := codes.push s!"{unusedCallNote code}/-- `{if cd.isModule then "module" else "class"} {cd.name}` の `def self.{m.name}({rubyParams m})` を翻訳した Lean のコード。 -/
def {q} (call : Callee) : RubyM Value := do
{code}
/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem {cd.name}.«self.{m.name}_eq» (call : Callee) : denote call {modName}.{q}.body = {q} call := by
  simp only [{modName}.{q}, {q}, denote_unfold] <;> rfl
"
        sms := sms.push q
      let parentLine := match cd.parent with
        | some p => s!"\n  parent := some {leanStr p}"
        | none => ""
      let header := match cd.parent, cd.struct with
        | _, some xs => s!"{cd.name} = {if cd.data then "Data.define" else "Struct.new"}({", ".intercalate (xs.map (":" ++ ·))})"
        | some p, none => s!"class {cd.name} < {p}"
        | none, none => s!"{if cd.isModule then "module" else "class"} {cd.name}"
      let structLine := match cd.struct with
        | some xs => s!"\n  struct := some [{", ".intercalate (xs.map leanStr)}]"
        | none => ""
      let structLine := structLine ++ (if cd.data then "\n  data := true" else "") ++
        (if cd.isModule then "\n  isModule := true" else "") ++
        (if cd.includes.isEmpty then "" else s!"\n  includes := [{", ".intercalate (cd.includes.map leanStr)}]") ++
        (if sms.isEmpty then "" else s!"\n  smethods := [{", ".intercalate sms.toList}]")
      defs := defs.push s!"/-- `{header}` -/
def «{cd.name}» : ClassDef where
  name := {leanStr cd.name}
  members := [{", ".intercalate mems.toList}]{parentLine}{structLine}
"
      stmts := stmts.push s!".classDef «{cd.name}»"
    | .defn m =>
      unless leanSafeName m.name do throw s!"method name not supported by lean-src: {m.name}"
      if seen.contains m.name then throw s!"method defined twice: {m.name}"
      seen := m.name :: seen
      defs := defs.push s!"/-- `def {m.name}({rubyParams m})` -/
def «{m.name}» : MethodDef where
  name := {leanStr m.name}
  params := [{", ".intercalate (m.params.map leanStr)}]
  body := {exprToLean m.body}{blockParamLean m}{defaultsLean m}{restLean m}
"
      let code ← blockCode 1 m.body
      codes := codes.push s!"{unusedCallNote code}/-- `def {m.name}({rubyParams m})` を翻訳した Lean のコード（引数はローカル変数 {", ".intercalate ((m.params ++ m.blockParam.toList).map fun x => s!"`{x}`")}）。 -/
def «{m.name}» (call : Callee) : RubyM Value := do
{code}
/-- 翻訳（`denote`）を展開すると、上の Lean のコードになる。 -/
theorem «{m.name}_eq» (call : Callee) : denote call {modName}.«{m.name}».body = «{m.name}» call := by
  simp only [{modName}.«{m.name}», «{m.name}», denote_unfold] <;> rfl
"
      stmts := stmts.push s!".defn «{m.name}»"
    | .expr e => stmts := stmts.push s!".expr {exprToLean e}"
  let body := ",\n  ".intercalate stmts.toList
  pure s!"-- このファイルは生成物。手で編集しない（再生成: make ruby-lean-update）。
-- 生成元: {srcPath}（Prism → harness/ast.rb → spinel-sem lean-src）
import SpinelSem.RubyM

namespace SpinelSem.FromRuby.{modName}

open SpinelSem

{"\n".intercalate defs.toList}
/-- `{srcPath}` のプログラム全体。 -/
def program : Program := [
  {body}]

end SpinelSem.FromRuby.{modName}

/-! ## 読める Lean のコード（翻訳 `denote` の結果） -/

namespace SpinelSem.FromRuby.{modName}.Code

open SpinelSem

{"\n".intercalate codes.toList}
end SpinelSem.FromRuby.{modName}.Code
"

/-! ## DSL の例から生成したプログラム（`spinel-sem gen`） -/

/-- 生成コードの差分テストに使う例（RecFn と GenFn の両方）。 -/
structure GenCase where
  file : String
  wf : Bool
  program : Program
  /-- モデルの値（GenFn は部分関数なので、深さの上限内に値がなければ none） -/
  model : Option Int
  inRange : Bool
  /-- 境界の定理（`CodegenExact` / `GenCodegenExact`）の前提を満たし、範囲外なので Spinel で RangeError になるはずの例 -/
  rangeError : Bool := false

open SpinelSem.DSL in
def recCase (file : String) (f : RecFn) (n : Nat) (xs : List Int) : GenCase :=
  let inRange := inInt64 n && xs.all inInt64 && (f.denoteL .spinel n xs).isSome
  -- モデルの値は遅延版で計算する（`RecFn.denoteL_cruby` で `denote` と同じ。正格版は使われない再帰の引数まで計算する）
  { file, wf := decide f.WF, program := f.program n xs, model := f.denoteL .cruby n xs, inRange,
    rangeError := decide f.LitsInRange && inInt64 n && xs.all inInt64 && !inRange }

/-- GenFn のモデルを評価するときの深さの上限。 -/
def genDepth : Nat := 10000

open SpinelSem.DSL in
def genFnCase (file : String) (f : GenFn) (xs : List Int) : GenCase :=
  let inRange := xs.all inInt64 && (f.denoteChecked genDepth xs).isSome
  { file, wf := decide f.WF, program := f.program xs, model := f.denote genDepth xs, inRange,
    rangeError := decide f.LitsInRange && xs.all inInt64 && (f.denote genDepth xs).isSome && !inRange }

-- 引数のない定義にすると（閉じた項を括り出させても）、実行ファイルが起動するたびに全部の例を計算してしまい、`gen` 以外の使い方も
-- 1秒以上遅くなる。使うときだけ計算する（docs/decisions/2026-12-23-cli-startup.md）
open SpinelSem.DSL SpinelSem.DSL.Examples in
set_option compiler.extract_closed false in
def genCases (_ : Unit) : List GenCase :=
  [ recCase "fact_10" fact 10 [], recCase "fact_20" fact 20 [], recCase "fact_25" fact 25 [],
    recCase "fib_acc_50" fibAcc 50 [0, 1], recCase "fib_acc_92" fibAcc 92 [0, 1],
    recCase "fib_acc_neg" fibAcc 30 [-3, 7],
    recCase "alt_squares_10" altSquares 10 [1], recCase "alt_squares_200" altSquares 200 [-1],
    recCase "lazy_rec_1" lazyRec 1 [1099511627776], recCase "lazy_rec_101" lazyRec 101 [1099511627776],
    genFnCase "fib_0" fib [0], genFnCase "fib_1" fib [1], genFnCase "fib_10" fib [10],
    genFnCase "fib_25" fib [25], genFnCase "fib_neg" fib [-5],
    genFnCase "ack_2_3" ack [2, 3], genFnCase "ack_3_3" ack [3, 3],
    genFnCase "pow2_62" pow2 [62], genFnCase "pow2_63" pow2 [63], genFnCase "pow2_100" pow2 [100],
    genFnCase "gcd_48_18" gcd [48, 18], genFnCase "gcd_1071_462" gcd [1071, 462],
    genFnCase "gcd_0_5" gcd [0, 5], genFnCase "gcd_5_0" gcd [5, 0],
    genFnCase "gcd_fib_92_91" gcd [7540113804746346429, 4660046610375530309],
    genFnCase "gcd_int64max" gcd [9223372036854775807, 9223372036854775806],
    genFnCase "gcd_neg" gcd [-48, 18], genFnCase "gcd_neg2" gcd [48, -18],
    genFnCase "digits_0" digits [0], genFnCase "digits_12345" digits [12345],
    genFnCase "digits_int64max" digits [9223372036854775807], genFnCase "digits_neg" digits [-7] ]

/-- 各例について、生成した AST・Ruby ソース・モデルの値・int64 の範囲に収まるかを JSON で出す。 -/
def genJson (_ : Unit) : Json :=
  Json.arr <| (genCases ()).toArray.map fun c =>
    Json.mkObj [
      ("file", c.file),
      ("wf", Json.bool c.wf),
      ("source", Program.toRuby c.program),
      ("ast", encodeProgram c.program),
      ("model_stdout", match c.model with | some v => toString v ++ "\n" | none => Json.null),
      ("in_range", Json.bool c.inRange),
      ("range_error", Json.bool c.rangeError)]

/-! ## `bin/spinelean spec --by-spec` 用: トップレベルの呼び出しが返す値

`def` を並べた後に `puts f(リテラル, ...)` を並べたプログラム（`callsProgramE` の形）について、
それぞれの呼び出しを評価器（`table`）で実行し、引数と返した値を Lean の項で出す。
`bin/spinelean` はこれから「呼び出しの仕様」（`CallSpecs`）と、それから全体の出力を示す定理を作る。
ここで出す値は証明の外の道具の計算で、作った定理は Lean が確かめる（値が違えば証明が通らない）。 -/

/-- 呼び出しの引数に書けるリテラル（状態を変えず、どの呼び出し先でも同じ値になる式）。 -/
def litArg : Expr → Bool
  | .int _ | .bool _ | .nil | .str _ => true
  | _ => false

/-- 値を Lean の項にする（呼び出しの仕様に書ける、オブジェクトでない値だけ）。 -/
def valueTerm : Value → Option String
  | .int n => some (if n < 0 then s!".int ({n})" else s!".int {n}")
  | .bool b => some s!".bool {b}"
  | .nil => some ".nil"
  | .str s => some s!".str {repr s}"
  | _ => none

/-- プログラムを「メソッド定義の列」と「puts f(リテラル, ...) の列」に分ける。形が違えば理由を返す。 -/
def splitCalls (p : Program) : Except String (List MethodDef × List (String × List Expr)) := do
  let ds := p.takeWhile fun | .defn _ => true | _ => false
  let rest := p.drop ds.length
  let ds := ds.filterMap fun | .defn m => some m | _ => none
  if ds.isEmpty then throw "メソッドの定義がありません"
  let calls ← rest.mapM fun
    | .expr (.puts [.call f args]) =>
      if args.all litArg then pure (f, args) else throw s!"{f} の引数がリテラルでない"
    | _ => throw "トップレベルに def と puts f(...) 以外の文がある"
  if calls.isEmpty then throw "トップレベルの呼び出しがありません"
  pure (ds, calls)

/-- それぞれの呼び出しを実行して、引数と返した値の項を JSON で出す。状態を変えた（出力した・オブジェクトを作った）ら理由を返す。 -/
def callsJson (mode : IntMode) (fuel : Nat) (p : Program) : Except String Json := do
  let (ds, calls) ← splitCalls p
  let ms := ds.reverse
  let c : Ctx := { mode := mode, fuel := fuel }
  let st0 : St := { env := [], out := [] }
  let items ← calls.mapM fun (f, args) => do
    let avs ← match denoteArgs (table ms fuel) args c st0 with
      | (.ok avs, _) => pure avs
      | _ => throw s!"{f} の引数を評価できない"
    let avTerms ← match avs.mapM valueTerm with
      | some ts => pure ts
      | none => throw s!"{f} の引数を項にできない"
    match table ms fuel f avs c st0 with
    | (.ok v, st) =>
      if !(st.out.isEmpty && st.heap.isEmpty && st.env.isEmpty && st.frames.isEmpty) then
        throw s!"{f} が状態を変える（出力するかオブジェクトを作る）"
      match valueTerm v with
      | some t => pure (Json.mkObj [("method", Json.str f), ("args", Json.arr (avTerms.toArray.map Json.str)), ("value", Json.str t)])
      | none => throw s!"{f} の返す値がオブジェクトか Float"
    | (.error .outOfFuel, _) => throw "fuel"
    | _ => throw s!"{f} が値を返さない"
  pure (Json.mkObj [("methods", Json.arr (ms.toArray.map fun m => Json.str m.name)), ("calls", Json.arr items.toArray)])

/-! ## `bin/spinelean spec --by-spec` 用: トップレベルの文ごとの状態と結果

定義（`def`・`class`）を並べた後にトップレベルの式の文が続くプログラムについて、文を1つずつ意味論（`denote`）で実行し、
それぞれの文の前後の状態・結果を Lean の項で出す。`bin/spinelean` はこれから文ごとの仕様（`TopStep`）を作る。
ここで出す項は証明の外の道具の計算で、作った定理は Lean が確かめる（項が違えば証明が通らない）。 -/

def leanList (xs : List String) : String := "[" ++ ", ".intercalate xs ++ "]"

def floatTerm (f : Float.Model) : String := s!"(Float.Model.ofBits {f.toBits.toNat})"

partial def valueTermFull : Value → String
  | .int n => if n < 0 then s!"(.int ({n}))" else s!"(.int {n})"
  | .bool b => s!"(.bool {b})"
  | .nil => ".nil"
  | .str s => s!"(.str {s.quote})"
  | .obj c fs => s!"(.obj {c.quote} {leanList (fs.map fun (x, v) => s!"({x.quote}, {valueTermFull v})")})"
  | .ref c a => s!"(.ref {c.quote} {a})"
  | .float f => s!"(.float {floatTerm f})"
  | .range lo hi x => s!"(.range {leanInt lo} {leanInt hi} {x})"
  | .frange lo hi x => s!"(.frange {endTerm lo} {endTerm hi} {x})"
  | .sym s => s!"(.sym {s.quote})"
  | .exc c m r => s!"(.exc {c.quote} {m.quote} {valueTermFull r})"
where
  endTerm : RangeEnd → String
    | .int n => s!"(.int {leanInt n})"
    | .float f => s!"(.float {floatTerm f})"
    | .nil => ".nil"
    | .str s => s!"(.str {s.quote})"

/-- 例外の3つ目（StopIteration の `result`）の項。nil なら書かない（既定値）。 -/
def excResultTerm : Value → String
  | .nil => ""
  | r => " " ++ valueTermFull r

def envTerm (env : Env) : String := leanList (env.map fun (x, v) => s!"({x.quote}, {valueTermFull v})")

def heapObjTerm : HeapObj → String
  | .fields fs => s!"(.fields {envTerm fs})"
  | .arr vs => s!"(.arr {leanList (vs.map valueTermFull)})"
  | .cell v => s!"(.cell {valueTermFull v})"
  | .proc lam ps body env => s!"(.proc {lam} {leanList (ps.map String.quote)} ({exprToLean body}) {envTerm env})"
  | .home => ".home"
  | .hash kvs d n => s!"(.hash {leanList (kvs.map fun (k, v) => s!"({valueTermFull k}, {valueTermFull v})")} {valueTermFull d} {n})"
  | .const x v => s!"(.const {x.quote} {valueTermFull v})"
  | .cls c p => s!"(.cls {c.quote} {p.quote})"
  | .strct c xs => s!"(.strct {c.quote} {leanList (xs.map String.quote)})"
  | .dataC c xs => s!"(.dataC {c.quote} {leanList (xs.map String.quote)})"
  | .incl c ms => s!"(.incl {c.quote} {leanList (ms.map String.quote)})"
  | .strBuf s => s!"(.strBuf {s.quote})"
  | .strLock s => s!"(.strLock {s.quote})"
  | .frozen o b => s!"(.frozen {heapObjTerm o} {b})"
  | .procComp lam p q => s!"(.procComp {lam} {valueTermFull p} {valueTermFull q})"
  | .procCurry lam n p got => s!"(.procCurry {lam} ({n}) {valueTermFull p} {leanList (got.map valueTermFull)})"
  | .byteStr e bs => s!"(.byteStr {match e with | .utf8 => ".utf8" | .binary => ".binary"} {leanList (bs.map toString)})"
  | .bin bs => s!"(.bin {leanList (bs.map toString)})"

def stTerm (st : St) : String :=
  s!"\{ env := {envTerm st.env}, out := {leanList (st.out.map String.quote)}, heap := {leanList (st.heap.map heapObjTerm)}, frames := {leanList (st.frames.map envTerm)} }"

def hasProc (st : St) : Bool := st.heap.any fun | .proc .. => true | _ => false

/-- 結果の項（値か例外の項と、後の状態の項）。例外は `exc` だけ（ほかの止まり方は項にしない）。 -/
def outcomeTerm : Outcome Value → Except String (String × String)
  | (.ok v, st) => pure (s!".ok {valueTermFull v}", stTerm st)
  | (.error (.exc c m r), st) => pure (s!".error (.exc {c.quote} {m.quote}{excResultTerm r})", stTerm st)
  | (.error .outOfFuel, _) => throw "fuel"
  | _ => throw "トップレベルの文が意味論の対象外か、例外以外で止まる"

/-- 呼び出しの引数に書ける、状態を読むだけで fuel にもメソッド表にもよらない式。 -/
partial def simpleArg : Expr → Bool
  | .int _ | .bool _ | .nil | .str _ | .float _ _ | .var _ | .sym _ => true
  | .neg (.int _) | .neg (.float _ _) => true
  | .arr es => es.all simpleArg
  | .hash es => es.all simpleArg
  | _ => false

/-- 呼び出しそのものの結果の項。ブロックつきの呼び出しは、ブロックの `break`・`return` が呼び出しの外へ出る途中の形
（`brkOut`・`retOut`）で返ることがあるので、それも項にする（`callBlockO` が受け止める）。 -/
def rawOutcomeTerm : Outcome Value → Except String (String × String)
  | (.error (.brkOut d v), st) => pure (s!".error (.brkOut {d} {valueTermFull v})", stTerm st)
  | (.error (.retOut d v), st) => pure (s!".error (.retOut {d} {valueTermFull v})", stTerm st)
  -- `&` で渡した Proc の `break`・`return`（`homeO` が受け止める）
  | (.error (.brkProc a v), st) => pure (s!".error (.brkProc {a} {valueTermFull v})", stTerm st)
  | (.error (.retProc a v), st) => pure (s!".error (.retProc {a} {valueTermFull v})", stTerm st)
  | r => outcomeTerm r

/-- 呼び出しの形の文: (包み方, 中の式)。包み方は "call"（式の文そのもの）・"assign"・"puts"。
中の式は `f(args)`・`obj.f(args)`（レシーバも状態を読むだけの式）・`C.new(args)`・
ブロックつきの `f(args) { ... }`・`obj.f(args) { ... }`。 -/
def callForm (e : Expr) : Option (String × Expr) :=
  let inner : Expr → Bool
    | .call _ args | .new _ args | .callBlock _ args _ _ _ => args.all simpleArg
    | .send r _ args | .sendBlock r _ args _ _ _ => simpleArg r && args.all simpleArg
    | _ => false
  match e with
  | .assign _ i => if inner i then some ("assign", i) else none
  | .puts [i] => if inner i then some ("puts", i) else none
  | i => if inner i then some ("call", i) else none

/-- 呼び出しの形の中の式を、呼ぶメソッドの名前と引数の値にする（引数を評価した後の状態と、ブロックつきならブロックとともに）。
`obj.f(...)` はレシーバがユーザー定義のクラスのオブジェクトのときだけ（組み込みのメソッドはメソッド表にない）。 -/
def callTarget (call : Callee) (c : Ctx) (st : St) :
    Expr → Option (String × String × List Value × St × Option (List String × List String × Expr))
  | .call f args =>
    match denoteArgs call args c st with
    | (.ok vs, st1) => some ("call", f, vs, st1, none)
    | _ => none
  | .new cls args =>
    match denoteArgs call args c st with
    | (.ok vs, st1) => some ("new", ctorName cls, .obj cls [] :: vs, st1, none)
    | _ => none
  | .send r f args =>
    match denoteArgs call (r :: args) c st with
    | (.ok (v :: vs), st1) =>
      match userTarget v f with
      | some g => some ("send", g, v :: vs, st1, none)
      | none => none
    | _ => none
  | .callBlock f args ps ls body =>
    match denoteArgs call args c st with
    | (.ok vs, st1) => some ("callBlock", blockName f, vs, st1, some (ps, ls, body))
    | _ => none
  | .sendBlock r f args ps ls body =>
    match denoteArgs call (r :: args) c st with
    | (.ok (v :: vs), st1) =>
      match userBlockTarget v f with
      | some g => some ("sendBlock", g, v :: vs, st1, some (ps, ls, body))
      | none => none
    | _ => none
  | _ => none

/-! ### 入れ子の呼び出しの文（docs/decisions/2026-12-01-balas-nested-calls.md）

呼び出しの形（`callForm`）でない文でも、式の木を評価の順にたどり、メソッドの呼び出しごとの結果と、
呼び出しの仕様から文の仕様を示す証明の項（`SpecSupport.lean` の `topStep_of_*`）を作る。証明の項の中の `(h<j> _)` は
j 番目の呼び出しの仕様（`bin/spinelean` が `Call<i>_<j>` にする）。項にできない形なら理由を返し、その文は手で書く文にする。 -/

/-- 結果の比較（項の文字列で比べる）。 -/
def sameOutcome (a b : Outcome Value) : Bool :=
  match outcomeTerm a, outcomeTerm b with
  | .ok x, .ok y => x == y
  | _, _ => false

/-- メソッドも繰り返しの上限も使わない式なら、その結果（深さ 0・上限 0 でも同じ結果になるか比べる）。 -/
def pureOutcome (ms : Methods) (c : Ctx) (st : St) (e : Expr) : Option (Outcome Value) :=
  let r := denote (table ms c.fuel) e c st
  let r0 := denote (table ms 0) e { c with fuel := 0 } st
  if sameOutcome r r0 then some r else none

def pureArgsOutcome (ms : Methods) (c : Ctx) (st : St) (args : List Expr) : Option (Outcome (List Value)) :=
  let r := denoteArgs (table ms c.fuel) args c st
  let r0 := denoteArgs (table ms 0) args { c with fuel := 0 } st
  match r, r0 with
  | (.ok vs, s), (.ok vs', s') =>
    if leanList (vs.map valueTermFull) == leanList (vs'.map valueTermFull) && stTerm s == stTerm s' then some r else none
  | _, _ => none

/-- 組み込みのメソッドだけを持つレシーバ（メソッド表を使わない）。 -/
def builtinRecv : Value → Bool
  | .obj .. => false
  | .ref c _ => c == "Array" || c == "Hash"
  | _ => true

/-- 呼び出しを1つ記録する（j 番目。1 から）。 -/
def recordCall (inner f : String) (avs : List Value) (st1 : St) (r : Outcome Value)
    (blk : Option (List String × List String × Expr)) : StateT (Array Json) (Except String) Nat := do
  let (cv, cafter) ← match rawOutcomeTerm r with
    | .ok t => pure t
    | .error "fuel" => throw "fuel"
    | .error _ => throw s!"{f} の結果を項にできない"
  let blkJson := match blk with
    | none => []
    | some (ps, ls, body) => [("block", Json.mkObj [("ps", Json.str (leanList (ps.map String.quote))),
        ("ls", Json.str (leanList (ls.map String.quote))), ("body", Json.str (exprToLean body))])]
  modify fun a => a.push (Json.mkObj ([("inner", Json.str inner), ("method", Json.str f),
    ("args", Json.arr (avs.toArray.map fun v => Json.str (valueTermFull v))), ("mid", Json.str (stTerm st1)),
    ("call_value", Json.str cv), ("call_after", Json.str cafter)] ++ blkJson))
  return (← get).size

/-- 部分式の結果が値でなければ、ここでは扱わない。 -/
def okOf (r : Outcome Value) : StateT (Array Json) (Except String) (Value × St) :=
  match r with
  | (.ok v, s) => pure (v, s)
  | (.error .outOfFuel, _) => throw "fuel"
  | _ => throw "途中の部分式が値を返さない"

mutual
/-- 式 `e` を状態 `st` で実行した結果と、その `TopStep` の証明の項。呼び出しは状態に記録する。 -/
partial def nestStep (ms : Methods) (c : Ctx) (st : St) (e : Expr) :
    StateT (Array Json) (Except String) (String × Outcome Value) := do
  if let some r := pureOutcome ms c st e then
    if (match r.1 with | .error .outOfFuel => false | _ => true) then
      return ("(topStep_pure (fun _ => rfl))", r)
  let call := table ms c.fuel
  match e with
  | .call f args =>
    let (pa, (vs, st1)) ← nestArgs ms c st args
    let r := call f vs c st1
    let j ← recordCall "call" f vs st1 r none
    return (s!"(topStep_of_call {pa} (h{j} _))", r)
  | .new cls args =>
    let (pa, (vs, st1)) ← nestArgs ms c st args
    let r := call (ctorName cls) (.obj cls [] :: vs) c st1
    let j ← recordCall "new" (ctorName cls) (.obj cls [] :: vs) st1 r none
    return (s!"(topStep_of_new {pa} (h{j} _))", r)
  | .send recv f args =>
    let (pr, rr) ← nestStep ms c st recv
    let (v, st1) ← okOf rr
    let (pa, (vs, st2)) ← nestArgs ms c st1 args
    match userTarget v f with
    | some g =>
      let r := call g (v :: vs) c st2
      let j ← recordCall "send" g (v :: vs) st2 r none
      return (s!"(topStep_of_send {pr} {pa} (by decide) (h{j} _))", r)
    | none =>
      if let .ref "Proc" _ := v then
        if f == "call" then
          let r := call procCallName (v :: vs) c st2
          let j ← recordCall "proc" procCallName (v :: vs) st2 r none
          return (s!"(topStep_of_procCall {pr} {pa} (h{j} _))", r)
      unless builtinRecv v do throw s!"{f} のレシーバを扱えない"
      let r := dispatchO c.mode (fun _ _ s => (.error .outOfFuel, s)) v f vs st2
      if (match r.1 with | .error .outOfFuel => true | _ => false) then throw "組み込みのメソッドが止まらない"
      return (s!"(topStep_of_builtin {pr} {pa} (fun _ => rfl))", r)
  | .callBlock f args ps ls body =>
    let (pa, (vs, st1)) ← nestArgs ms c st args
    let r0 := call (blockName f) vs { c with blk := some (yieldBlkO ps ls (fun s => denote call body c s)) }
      { st1 with frames := st1.env :: st1.frames }
    let j ← recordCall "callBlock" (blockName f) vs st1 r0 (some (ps, ls, body))
    return (s!"(topStep_of_callBlock {pa} (h{j} _) rfl)", callBlockO (fun _ => r0) st1)
  | .sendBlock recv f args ps ls body =>
    let (pr, rr) ← nestStep ms c st recv
    let (v, st1) ← okOf rr
    let (pa, (vs, st2)) ← nestArgs ms c st1 args
    match userBlockTarget v f with
    | some g =>
      let r0 := call g (v :: vs) { c with blk := some (yieldBlkO ps ls (fun s => denote call body c s)) }
        { st2 with frames := st2.env :: st2.frames }
      let j ← recordCall "sendBlock" g (v :: vs) st2 r0 (some (ps, ls, body))
      return (s!"(topStep_of_sendBlock {pr} {pa} (by decide) (h{j} _) rfl)", callBlockO (fun _ => r0) st2)
    | none =>
      -- 組み込みのメソッドへのブロックつきの呼び出し。値が決まった後の計算を、評価器で同じ結果になる fuel `F` で
      -- 計算して示す（`topStep_of_blockSend`。呼び出し先は使わない形にする）。Proc を含む状態は評価器の結果と比べられないので扱わない
      unless builtinRecv v do throw s!"{f} のレシーバを扱えない"
      let noInv : String → List Value → St → Outcome Value := fun _ _ s => (.error .outOfFuel, s)
      let r := blockDispatchO c.mode noInv (blockO ps ls (fun s => denote call body c s)) c.fuel v f vs st2
      if (match r.1 with | .error .outOfFuel => true | _ => false) then throw "fuel"
      if hasProc st2 || hasProc r.2 then throw "Proc を含む状態での組み込みのメソッドへのブロックつきの呼び出し"
      let some F := [c.fuel, 2 * c.fuel, 4 * c.fuel, 8 * c.fuel].find? fun F =>
          sameOutcome r (blockDispatchO c.mode noInv (blockO ps ls (fun s => eval c.mode ms F body s)) F v f vs st2)
        | throw "評価器で同じ結果にならない"
      let (rv, rs) ← match outcomeTerm r with
        | .ok t => pure t
        | .error e => throw e
      return (s!"(topStep_of_blockSend (res := ({rv}, {rs})) {F} {pr} {pa} (eq_of_outcomeBeqNP (by decide +kernel)) (by simp [Conv]))", r)
  | .callProc f args pe =>
    -- `f(args, &pe)`（`&blk` を受け取るメソッドへのブロックも、ブロックの Proc を渡すこの形）
    let (pa, (vs, st1)) ← nestArgs ms c st args
    let (pp, rp) ← nestStep ms c st1 pe
    let (pv, st2) ← okOf rp
    let r0 := call (procArgName f) (pv :: vs) c st2
    let j ← recordCall "callProc" (procArgName f) (pv :: vs) st2 r0 none
    return (s!"(topStep_of_callProc {pa} {pp} (h{j} _) rfl)", homeO pe.isBlockLit pv st2 r0)
  | .sendProc recv f args pe =>
    -- `obj.f(args, &pe)`（`obj` はユーザー定義のクラスのオブジェクト）
    let (pr, rr) ← nestStep ms c st recv
    let (v, st1) ← okOf rr
    let (pa, (vs, st2)) ← nestArgs ms c st1 args
    let (pp, rp) ← nestStep ms c st2 pe
    let (pv, st3) ← okOf rp
    let some key := userTarget v f | throw s!"{f} のレシーバを扱えない"
    let g := procArgName key
    let r0 := call g (pv :: v :: vs) c st3
    let j ← recordCall "sendProc" g (pv :: v :: vs) st3 r0 none
    return (s!"(topStep_of_sendProc {pr} {pa} {pp} (fun _ => rfl) (h{j} _) rfl)", homeO pe.isBlockLit pv st3 r0)
  | .binop op a b =>
    let (pa, ra) ← nestStep ms c st a
    let (va, st1) ← okOf ra
    let (pb, rb) ← nestStep ms c st1 b
    let (vb, st2) ← okOf rb
    return (s!"(topStep_of_binop {pa} {pb} rfl)", liftE st2 (evalBinOp c.mode op va vb))
  | .opCall .. => throw "Comparable を include したプログラムの比較は、文ごとの仕様（--by-spec）でまだ扱わない"
  | .neg a =>
    let (pa, ra) ← nestStep ms c st a
    let (v, st1) ← okOf ra
    return (s!"(topStep_of_neg {pa} rfl)", negO c.mode v st1)
  | .notOp a =>
    let (pa, ra) ← nestStep ms c st a
    let (v, st1) ← okOf ra
    return (s!"(topStep_of_not {pa})", (.ok (.bool !v.truthy), st1))
  | .puts args =>
    let (pa, (vs, st1)) ← nestArgs ms c st args
    return (s!"(topStep_of_puts {pa} rfl)", putsO vs st1)
  | .pOut args =>
    let (pa, (vs, st1)) ← nestArgs ms c st args
    -- ユーザーのクラスのオブジェクトの `p` は、その `inspect` を呼ぶので `topStep_of_pD` で手で書く
    if (vs.mapM (inspectTop? st1.heap)).isNone then
      throw "ユーザーのクラスのオブジェクトの p は、文ごとの仕様（--by-spec）でまだ扱わない"
    return (s!"(topStep_of_p {pa} rfl rfl)", pO vs st1)
  | .printOut args =>
    let (pa, (vs, st1)) ← nestArgs ms c st args
    return (s!"(topStep_of_print {pa} rfl)", printO vs st1)
  | .interp parts =>
    let (pa, (vs, st1)) ← nestArgs ms c st parts
    return (s!"(topStep_of_interp {pa} rfl)", interpO vs st1)
  | .arr es =>
    let (pa, (vs, st1)) ← nestArgs ms c st es
    return (s!"(topStep_of_arr {pa} rfl)", allocO "Array" (.arr vs) st1)
  | .assign x a =>
    let (pa, ra) ← nestStep ms c st a
    return (s!"(topStep_assign {pa} rfl)", bindO ra (fun v st' => (.ok v, { st' with env := st'.env.set x v })))
  | _ => throw "入れ子の呼び出しとして扱えない形"

/-- 引数の並びの `TopArgs` の証明の項と、値の並びと後の状態。 -/
partial def nestArgs (ms : Methods) (c : Ctx) (st : St) (args : List Expr) :
    StateT (Array Json) (Except String) (String × (List Value × St)) := do
  if let some (.ok vs, s) := pureArgsOutcome ms c st args then
    return (if args.isEmpty then "topArgs_nil" else "(topArgs_pure (fun _ => rfl))", (vs, s))
  match args with
  | [] => return ("topArgs_nil", ([], st))
  | a :: as =>
    let (pa, ra) ← nestStep ms c st a
    let (v, st1) ← okOf ra
    let (ps, (vs, st2)) ← nestArgs ms c st1 as
    return (s!"(topArgs_cons {pa} {ps})", (v :: vs, st2))
end

def stepsJson (mode : IntMode) (fuel : Nat) (p : Program) : Except String Json := do
  let defsN := (p.takeWhile fun | .expr _ => false | _ => true).length
  let rest := p.drop defsN
  let es ← rest.mapM fun | .expr e => pure e | _ => throw "定義（def・class）がトップレベルの文の間にある"
  if es.isEmpty then throw "トップレベルの文がありません"
  -- 定義の後のメソッド表と、その作り方（defn:名前・class:名前。プログラムの順）
  let mut ms : Methods := []
  let mut how : Array Json := #[]
  for t in p.take defsN do
    match t with
    | .defn m => ms := m :: ms; how := how.push (Json.str s!"defn:{m.name}")
    | .classDef cd =>
      unless cd.ok ms do throw s!"class {cd.name} の定義が意味論で通らない"
      if cd.parent.isSome then throw s!"継承したクラス {cd.name} は、文ごとの仕様（--by-spec）でまだ扱わない"
      if cd.struct.isSome then throw s!"Struct のクラス {cd.name} は、文ごとの仕様（--by-spec）でまだ扱わない"
      if cd.isModule || !cd.includes.isEmpty then throw s!"モジュール {cd.name}・include は、文ごとの仕様（--by-spec）でまだ扱わない"
      ms := cd.toMethods ++ ms; how := how.push (Json.str s!"class:{cd.name}")
    | .expr _ => pure ()
  let c : Ctx := { mode := mode, fuel := fuel }
  let mut st : St := { env := [], out := [] }
  let mut steps : Array Json := #[]
  let mut ended := false
  for e in es do
    if ended then break
    let r := denote (table ms fuel) e c st
    let (rv, after) ← outcomeTerm r
    -- 評価器で同じ結果になる fuel（Proc を含む状態は比べられないので探さない）
    let evalF := if hasProc st || hasProc r.2 then none else
      [fuel, 2 * fuel, 4 * fuel, 8 * fuel, 16 * fuel].find? fun f =>
        match outcomeTerm (eval mode ms f e st) with
        | .ok (rv', after') => rv' == rv && after' == after
        | .error _ => false
    let base := [("expr", Json.str (exprToLean e)), ("before", Json.str (stTerm st)), ("value", Json.str rv),
      ("after", Json.str after)] ++ (match evalF with | some f => [("fuel", Json.num f)] | none => [])
    -- メソッドを呼ばない文（深さ 0 の呼び出し先でも同じ結果）は、評価器の計算で示す
    let r0 := denote (table ms 0) e c st
    let noCall := match r0.1 with | .error .outOfFuel => false | _ => true
    -- 入れ子の呼び出し: 呼び出しごとの仕様から示す証明の項を作る。作れなければ手で書く文
    let nested : Json := match (nestStep ms c st e).run #[] with
      | .ok ((proof, r'), calls) =>
        if !sameOutcome r r' then Json.mkObj (base ++ [("kind", Json.str "hand")])
        -- メソッドを呼ばないが評価器で示せない文（Proc を含む状態など）は、深さによらない計算として `rfl` で示す
        else if calls.isEmpty then Json.mkObj (base ++ [("kind", Json.str "pure"), ("proof", Json.str proof)])
        else Json.mkObj (base ++ [("kind", Json.str "nested"), ("proof", Json.str proof), ("calls", Json.arr calls)])
      | .error _ => Json.mkObj (base ++ [("kind", Json.str "hand")])
    let item ←
      if noCall && evalF.isSome then pure (Json.mkObj (base ++ [("kind", Json.str "eval")]))
      else match callForm e with
        | some (wrap, i) =>
          match callTarget (table ms fuel) c st i with
          | some (inner, f, avs, st1, blk) =>
            -- ブロックつきなら、呼び出した側のローカル変数を frames に積んで、ブロックを文脈に入れて呼ぶ（callBlockO と同じ）
            let r0 := match blk with
              | none => table ms fuel f avs c st1
              | some (ps, ls, body) =>
                table ms fuel f avs { c with blk := some (yieldBlkO ps ls (fun s => denote (table ms fuel) body c s)) }
                  { st1 with frames := st1.env :: st1.frames }
            match rawOutcomeTerm r0 with
            | .error _ => pure nested
            | .ok (cv, cafter) =>
            let wrap := match e with | .assign x _ => s!"assign:{x}" | _ => wrap
            let blkJson := match blk with
              | none => []
              | some (ps, ls, body) => [("block", Json.mkObj [("ps", Json.str (leanList (ps.map String.quote))),
                  ("ls", Json.str (leanList (ls.map String.quote))), ("body", Json.str (exprToLean body))])]
            pure (Json.mkObj (base ++ [("kind", Json.str "call"), ("wrap", Json.str wrap), ("inner", Json.str inner),
              ("method", Json.str f),
              ("args", Json.arr (avs.toArray.map fun v => Json.str (valueTermFull v))), ("mid", Json.str (stTerm st1)),
              ("call_value", Json.str cv), ("call_after", Json.str cafter)] ++ blkJson))
          | none => pure nested
        | none => pure nested
    steps := steps.push item
    match r with
    | (.ok _, st') => st := st'
    | _ => ended := true
  pure (Json.mkObj [("defs", Json.num defsN), ("methods", Json.arr how), ("steps", Json.arr steps)])

end SpinelRun

/-- `harness/tables_check.rb` 用: `harness/ast.rb` が「意味論と同じ並び」として写している表。例外クラスは関数（`excParent`）で
決まるので、名前の候補 `cands` のうち例外クラスであるものを返す。 -/
def SpinelRun.tablesJson (cands : List String) : Json :=
  let strs (xs : List String) : Json := Json.arr (xs.map Json.str).toArray
  Json.mkObj [
    ("excClasses", strs (cands.filter isExcClass)),
    ("builtinClassNames", strs builtinClassNames),
    ("structGenNames", strs structGenNames),
    ("reservedMethodNames", strs reservedMethodNames),
    ("topReservedNames", strs topReservedNames),
    ("openClasses", Json.mkObj (openableClasses.map fun c => (c, strs (builtinMethodNames c ++ primEnumrNames c))))]

def main (args : List String) : IO UInt32 := do
  if args == ["gen"] then
    IO.println (SpinelRun.genJson ()).compress
    return 0
  if args == ["tables"] then
    let input ← (← IO.getStdin).readToEnd
    match Json.parse input >>= fun j => j.getArr? >>= fun xs => xs.toList.mapM (·.getStr?) with
    | .ok cands => IO.println (SpinelRun.tablesJson cands).compress; return 0
    | .error e => IO.eprintln s!"spinel-sem: cannot read the names: {e}"; return 4
  if let ["lean-src", modName, srcPath] := args then
    let input ← (← IO.getStdin).readToEnd
    match Json.parse input >>= SpinelRun.decodeProgram >>= SpinelRun.programToLean modName srcPath with
    | .ok src => IO.print src; return 0
    | .error e => IO.eprintln s!"spinel-sem: cannot convert program: {e}"; return 4
  -- `bin/spinelean spec` 用: 実行した結果を Lean の項（`RunResult`）として出す。証明のひな形の右辺にそのまま使う
  if let "lean-result" :: rest := args then
    let (mode, fuel) ← match rest with
      | [m] => pure (m, 1000000)
      | [m, f] => pure (m, f.toNat!)
      | _ => IO.eprintln "usage: spinel-sem lean-result <cruby|spinel> [fuel] < program.json"; return 4
    let mode ← match mode with
      | "cruby" => pure IntMode.cruby
      | "spinel" => pure IntMode.spinel
      | m => IO.eprintln s!"unknown mode: {m}"; return 4
    let input ← (← IO.getStdin).readToEnd
    let prog ← match Json.parse input >>= SpinelRun.decodeProgram with
      | .ok p => pure p
      | .error e => IO.eprintln s!"spinel-sem: cannot read program: {e}"; return 4
    let r := runProgram mode fuel prog
    match r.error with
    | none => IO.println s!"\{ stdout := {repr r.stdout}, error := none }"; return 0
    | some (.exc cls msg res) =>
      IO.println s!"\{ stdout := {repr r.stdout}, error := some (.exc {repr cls} {repr msg}{SpinelRun.excResultTerm res}) }"; return 0
    | some .outOfFuel => IO.eprintln "spinel-sem: out of fuel (LeanOutOfFuel)"; return 3
    | some (.outOfModel why) => IO.eprintln s!"spinel-sem: {why} (LeanOutOfModel)"; return 3
    | some _ => IO.eprintln "spinel-sem: control flow escaped (LeanOutOfModel)"; return 3
  -- `bin/spinelean spec --by-spec` 用: トップレベルの呼び出しが返す値を Lean の項で出す
  if let ["lean-calls", m, f] := args then
    let mode ← match m with
      | "cruby" => pure IntMode.cruby
      | "spinel" => pure IntMode.spinel
      | m => IO.eprintln s!"unknown mode: {m}"; return 4
    let input ← (← IO.getStdin).readToEnd
    let prog ← match Json.parse input >>= SpinelRun.decodeProgram with
      | .ok p => pure p
      | .error e => IO.eprintln s!"spinel-sem: cannot read program: {e}"; return 4
    match SpinelRun.callsJson mode f.toNat! prog with
    | .ok j => IO.println j.compress; return 0
    | .error "fuel" => IO.eprintln "spinel-sem: out of fuel (LeanOutOfFuel)"; return 3
    | .error why => IO.eprintln s!"spinel-sem: {why}"; return 5
  -- `bin/spinelean spec --by-spec` 用: トップレベルの文ごとの状態と結果を Lean の項で出す
  if let ["lean-steps", m, f] := args then
    let mode ← match m with
      | "cruby" => pure IntMode.cruby
      | "spinel" => pure IntMode.spinel
      | m => IO.eprintln s!"unknown mode: {m}"; return 4
    let input ← (← IO.getStdin).readToEnd
    let prog ← match Json.parse input >>= SpinelRun.decodeProgram with
      | .ok p => pure p
      | .error e => IO.eprintln s!"spinel-sem: cannot read program: {e}"; return 4
    match SpinelRun.stepsJson mode f.toNat! prog with
    | .ok j => IO.println j.compress; return 0
    | .error "fuel" => IO.eprintln "spinel-sem: out of fuel (LeanOutOfFuel)"; return 3
    | .error why => IO.eprintln s!"spinel-sem: {why}"; return 5
  let (mode, fuel) ← match args with
    | [m] => pure (m, 1000000)
    | [m, f] => pure (m, f.toNat!)
    | _ => IO.eprintln "usage: spinel-sem <cruby|spinel> [fuel] < program.json"; return 4
  let mode ← match mode with
    | "cruby" => pure IntMode.cruby
    | "spinel" => pure IntMode.spinel
    | m => IO.eprintln s!"unknown mode: {m}"; return 4
  let input ← (← IO.getStdin).readToEnd
  let prog ← match Json.parse input >>= SpinelRun.decodeProgram with
    | .ok p => pure p
    | .error e => IO.eprintln s!"spinel-sem: cannot read program: {e}"; return 4
  let r := runProgram mode fuel prog
  IO.print r.stdout
  match r.error with
  | none => return 0
  | some (.exc cls msg _) => IO.eprintln s!"spinel-sem: {msg} ({cls})"; return 1
  | some .outOfFuel => IO.eprintln "spinel-sem: out of fuel (LeanOutOfFuel)"; return 3
  | some (.outOfModel why) => IO.eprintln s!"spinel-sem: {why} (LeanOutOfModel)"; return 3
  -- ブロックか while の外まで出た next / break（spinelean の Ruby のプログラムでは起きない。Prism が構文エラーにする）
  | some (.next _) | some (.brk _) | some (.brkOut _ _) =>
    IO.eprintln "spinel-sem: next/break outside a block or loop (LeanOutOfModel)"; return 3
  -- メソッドの外まで出た return（harness/ast.rb はトップレベルの return を読まないので起きない）
  | some (.ret _) => IO.eprintln "spinel-sem: return outside a method (LeanOutOfModel)"; return 3
  -- rescue の節の外まで出た retry（harness/ast.rb は rescue の節の中にだけ retry を作るので起きない）
  | some .retry => IO.eprintln "spinel-sem: retry outside a rescue clause (LeanOutOfModel)"; return 3
  -- ブロックを渡した呼び出しの外まで出た return・受け止められなかった proc の break / return
  -- （topError が読み替えるので、while もブロックも Proc も含まないプログラムでしか起きない）
  | some (.retOut _ _) | some (.brkProc _ _) | some (.retProc _ _) | some (.retHome _ _) =>
    IO.eprintln "spinel-sem: return/break escaped from a block (LeanOutOfModel)"; return 3
