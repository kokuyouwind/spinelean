import SpinelSem.Syntax

namespace SpinelSem

/-!
# AST → Ruby ソース（証明の外）

生成した AST を Ruby のソース文字列にする。**この変換は証明の対象外** で、正しさは
`harness/gen_check.rb` が出力を Prism で再パースし、元の AST と一致するかで検査する。

二項演算と式の位置の if はすべて括弧で囲み、優先順位の問題を起こさない。
-/

/-- 二重引用符の Ruby の文字列リテラルの中身。`"`・`\`・`#` と制御文字はエスケープする（式展開にならないように）。 -/
def rubyStrBody (s : String) : String :=
  String.join <| s.toList.map fun c =>
    if c = '"' then "\\\"" else if c = '\\' then "\\\\" else if c = '#' then "\\#"
    else if c = '\n' then "\\n" else if c = '\t' then "\\t"
    else if c.toNat < 32 || c.toNat = 127 then
      let h := Nat.toDigits 16 c.toNat
      "\\x" ++ String.ofList (if h.length < 2 then '0' :: h else h)
    else String.singleton c

/-- Symbol のリテラル。識別子の形（末尾に `?`・`!`・`=` を1つまで）でない名前は `:"a b"` と引用符で囲む。 -/
def symToRuby (s : String) : String :=
  let ident (cs : List Char) : Bool :=
    match cs with
    | c :: r => (c.isAlpha || c == '_' || 128 ≤ c.toNat) && r.all (fun c => c.isAlphanum || c == '_' || 128 ≤ c.toNat)
    | [] => false
  let cs := s.toList
  if ident cs || (cs.getLast?.any (fun c => c == '?' || c == '!' || c == '=') && ident cs.dropLast) then s!":{s}"
  else s!":\"{rubyStrBody s}\""

def intToRuby (n : Int) : String := if n < 0 then s!"({n})" else toString n

/-- `when` のパターン（値と範囲）。 -/
def CasePat.toRuby : CasePat → String
  | .int n => intToRuby n
  | .str s => s!"\"{rubyStrBody s}\""
  | .range lo hi x => s!"{intToRuby lo}{if x then "..." else ".."}{intToRuby hi}"
  | .sym s => symToRuby s
  | .frange lo hi x => s!"{litToRuby lo}{if x then "..." else ".."}{litToRuby hi}"
where
  litToRuby : RangeLit → String
    | .int n => intToRuby n
    | .float neg m e => s!"{if neg then "-" else ""}{m}.0e{e}"
    | .nil => ""
    | .str s => s!"\"{rubyStrBody s}\""

/-- 多重代入の左辺。 -/
def MTarget.toRuby : MTarget → String
  | .var x | .cvar x | .ivar x => x

partial def Expr.toRuby : Expr → String
  | .int n => if n < 0 then s!"({n})" else toString n
  | .bool b => if b then "true" else "false"
  | .nil => "nil"
  | .var x => x
  -- initialize の中の `super(args)`（`%ctor = P#initialize(%ctor, args)` と読んだもの）
  | .assign x (.call f (a :: args)) =>
    if x = "%ctor" ∧ f.contains '#' then s!"super({", ".intercalate (args.map Expr.toRuby)})"
    else s!"({x} = {f}({", ".intercalate ((a :: args).map Expr.toRuby)}))"
  | .assign x e => s!"({x} = {e.toRuby})"
  | .neg e => s!"(-({e.toRuby}))"
  | .binop op a b | .opCall op a b => s!"({a.toRuby} {op.name} {b.toRuby})"
  | .ite c t e => s!"(if {c.toRuby} then {t.toRuby} else {e.toRuby} end)"
  | .seq a b => s!"({a.toRuby}; {b.toRuby})"
  -- `super(args)`（`P#m(self, args)` と読んだもの）
  | .call f (a :: args) =>
    if f.contains '#' then s!"super({", ".intercalate (args.map Expr.toRuby)})"
    else s!"{f}({", ".intercalate ((a :: args).map Expr.toRuby)})"
  | .call f args => s!"{f}({", ".intercalate (args.map Expr.toRuby)})"
  | .puts args => s!"puts({", ".intercalate (args.map Expr.toRuby)})"
  | .pOut args => s!"p({", ".intercalate (args.map Expr.toRuby)})"
  | .printOut args => s!"print({", ".intercalate (args.map Expr.toRuby)})"
  | .whileLoop c b => s!"(while {c.toRuby} do {b.toRuby} end)"
  | .doWhile b c => s!"(begin; {b.toRuby}; end while {c.toRuby})"
  | .str s => s!"\"{rubyStrBody s}\""
  | .interp parts => s!"\"{String.join (parts.map interpPart)}\""
  | .send r f args =>
    if f == "[]" then s!"{r.toRuby}[{", ".intercalate (args.map Expr.toRuby)}]"
    else s!"{r.toRuby}.{f}({", ".intercalate (args.map Expr.toRuby)})"
  | .self => "self"
  | .ivar x => x
  | .ivarSet x e => s!"({x} = {e.toRuby})"
  | .new c args => s!"{c}.new({", ".intercalate (args.map Expr.toRuby)})"
  | .arr es => s!"[{", ".intercalate (es.map Expr.toRuby)}]"
  | .hash [d] => s!"Hash.new({d.toRuby})"
  | .hash (_ :: kvs) =>
    let rec pairs : List Expr → List String
      | k :: v :: r => s!"{k.toRuby} => {v.toRuby}" :: pairs r
      | _ => []
    s!"\{{", ".intercalate (pairs kvs)}}"
  | .hash [] => "{}"
  | .sendBlock r f args ps _ body =>
    s!"{r.toRuby}.{f}({", ".intercalate (args.map Expr.toRuby)}) \{ |{", ".intercalate ps}| {body.toRuby} }"
  | .yield args => s!"(yield({", ".intercalate (args.map Expr.toRuby)}))"
  | .float m e => s!"{m}.0e{e}"
  | .blockGiven => "block_given?"
  | .next e => s!"(next ({e.toRuby}))"
  | .brk e => s!"(break ({e.toRuby}))"
  | .ret e => s!"(return ({e.toRuby}))"
  | .callBlock f args ps _ body =>
    s!"{f}({", ".intercalate (args.map Expr.toRuby)}) \{ |{", ".intercalate ps}| {body.toRuby} }"
  | .cvar x => x
  | .cassign x e => s!"({x} = {e.toRuby})"
  | .procLit lam ps _ body =>
    s!"{if lam then "lambda" else "proc"} \{ |{", ".intercalate ps}| {body.toRuby} }"
  | .callProc f args pe => s!"{f}({", ".intercalate ((args.map Expr.toRuby) ++ ["&" ++ pe.toRuby])})"
  | .sendProc r f args pe => s!"{r.toRuby}.{f}({", ".intercalate ((args.map Expr.toRuby) ++ ["&" ++ pe.toRuby])})"
  | .andOp a b => s!"({a.toRuby} && {b.toRuby})"
  | .orOp a b => s!"({a.toRuby} || {b.toRuby})"
  | .notOp e => s!"(!{e.toRuby})"
  | .caseWhen sub arms bodies =>
    let whens := (arms.zip bodies).map fun (ps, b) => s!" when {", ".intercalate (ps.map CasePat.toRuby)} then {b.toRuby}"
    let els := (bodies.drop arms.length).head?.map (fun e => s!" else {e.toRuby}") |>.getD ""
    s!"(case {sub.toRuby}{String.join whens}{els} end)"
  | .range a b x => s!"({a.toRuby}{if x then "..." else ".."}{b.toRuby})"
  | .sym s => symToRuby s
  | .const x => x
  | .constSet x e => s!"({x} = {e.toRuby})"
  | .masgn ts es => s!"({", ".intercalate (ts.map MTarget.toRuby)} = {", ".intercalate (es.map Expr.toRuby)}; nil)"
  | .isA e c => s!"{e.toRuby}.is_a?({c})"
  | .raiseC c e => s!"raise({c}, {e.toRuby})"
  | .raiseV e => s!"raise({e.toRuby})"
  | .rescue b arms hs =>
    let arm : RescueArm × Expr → String := fun (a, h) =>
      let v := (a.var.map fun t => s!" => {t.toRuby}").getD ""
      s!" rescue {", ".intercalate a.classes}{v}; {h.toRuby}"
    s!"(begin; {b.toRuby}{String.join ((arms.zip hs).map arm)}; end)"
  | .ensure b e => s!"(begin; {b.toRuby}; ensure; {e.toRuby}; end)"
  | .rescueEx b arms hs e he =>
    let arm : RescueArm × Expr → String := fun (a, h) =>
      let v := (a.var.map fun t => s!" => {t.toRuby}").getD ""
      s!" rescue {", ".intercalate a.classes}{v}; {h.toRuby}"
    let els := if he then s!"; else; {e.toRuby}" else ""
    s!"(begin; {b.toRuby}{String.join ((arms.zip hs).map arm)}{els}; end)"
  | .retry => "retry"
where
  /-- 式展開の部分。リテラルはそのまま、それ以外は `#{...}` で囲む。 -/
  interpPart : Expr → String
    | .str s => rubyStrBody s
    | e => s!"#\{{e.toRuby}}"

def indent (n : Nat) : String := "".pushn ' ' (2 * n)

/-- 文の位置の式。if と seq は複数行にする。 -/
partial def Expr.toRubyStmt (lv : Nat) : Expr → String
  | .ite c t e =>
    s!"{indent lv}if {c.toRuby}\n{t.toRubyStmt (lv + 1)}{indent lv}else\n{e.toRubyStmt (lv + 1)}{indent lv}end\n"
  | .seq a b => a.toRubyStmt lv ++ b.toRubyStmt lv
  | .whileLoop c b => s!"{indent lv}while {c.toRuby}\n{b.toRubyStmt (lv + 1)}{indent lv}end\n"
  | .doWhile b c => s!"{indent lv}begin\n{b.toRubyStmt (lv + 1)}{indent lv}end while {c.toRuby}\n"
  | e => s!"{indent lv}{e.toRuby}\n"

/-- 引数の並び（後ろの `defaults.length` 個は `x = 既定値`）。 -/
def MethodDef.paramsRuby (m : MethodDef) : String :=
  let req := m.params.length - m.defaults.length
  let ps := (m.params.take req) ++ ((m.params.drop req).zip m.defaults).map (fun (x, d) => s!"{x} = {d.toRuby}")
  ", ".intercalate (ps ++ m.rest.toList.map ("*" ++ ·))

def TopStmt.toRuby : TopStmt → String
  | .defn m => s!"def {m.name}({m.paramsRuby})\n{m.body.toRubyStmt 1}end\n"
  | .expr e => e.toRubyStmt 0
  | .classDef cd =>
    let mem : ClassMember → String
      | .reader x => s!"  attr_reader :{x}\n"
      | .writer x => s!"  attr_writer :{x}\n"
      | .defn m => s!"  def {m.name}({m.paramsRuby})\n{m.body.toRubyStmt 2}  end\n"
    let header := match cd.parent, cd.struct with
      -- Struct のクラスは `class C < Struct.new(:a, :b)` の形で書く（`harness/ast.rb` は `C = Struct.new(...) do ... end` と同じに読む）
      | _, some xs => s!"class {cd.name} < {if cd.data then "Data.define" else "Struct.new"}({", ".intercalate (xs.map (":" ++ ·))})"
      | some p, none => s!"class {cd.name} < {p}"
      | none, none => s!"{if cd.isModule then "module" else "class"} {cd.name}"
    -- include は本体の先頭に書く
    let incs := String.join (cd.includes.map (fun m => s!"  include {m}\n"))
    -- モジュールの関数 `def self.f`
    let sfs := String.join (cd.smethods.map (fun m => s!"  def self.{m.name}({m.paramsRuby})\n{m.body.toRubyStmt 2}  end\n"))
    s!"{header}\n{incs}{sfs}{String.join (cd.members.map mem)}end\n"

def Program.toRuby (p : Program) : String := "\n".intercalate (p.map TopStmt.toRuby)

end SpinelSem
