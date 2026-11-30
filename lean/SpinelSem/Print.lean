import SpinelSem.Syntax

namespace SpinelSem

/-!
# AST → Ruby ソース（証明の外）

生成した AST を Ruby のソース文字列にする。**この変換は証明の対象外** で、正しさは
`harness/gen_check.rb` が出力を Prism で再パースし、元の AST と一致するかで検査する。

二項演算と式の位置の if はすべて括弧で囲み、優先順位の問題を起こさない。
-/

partial def Expr.toRuby : Expr → String
  | .int n => if n < 0 then s!"({n})" else toString n
  | .bool b => if b then "true" else "false"
  | .nil => "nil"
  | .var x => x
  | .assign x e => s!"({x} = {e.toRuby})"
  | .neg e => s!"(-({e.toRuby}))"
  | .binop op a b => s!"({a.toRuby} {op.name} {b.toRuby})"
  | .ite c t e => s!"(if {c.toRuby} then {t.toRuby} else {e.toRuby} end)"
  | .seq a b => s!"({a.toRuby}; {b.toRuby})"
  | .call f args => s!"{f}({", ".intercalate (args.map Expr.toRuby)})"
  | .puts args => s!"puts({", ".intercalate (args.map Expr.toRuby)})"
  | .whileLoop c b => s!"(while {c.toRuby} do {b.toRuby} end)"

def indent (n : Nat) : String := "".pushn ' ' (2 * n)

/-- 文の位置の式。if と seq は複数行にする。 -/
partial def Expr.toRubyStmt (lv : Nat) : Expr → String
  | .ite c t e =>
    s!"{indent lv}if {c.toRuby}\n{t.toRubyStmt (lv + 1)}{indent lv}else\n{e.toRubyStmt (lv + 1)}{indent lv}end\n"
  | .seq a b => a.toRubyStmt lv ++ b.toRubyStmt lv
  | .whileLoop c b => s!"{indent lv}while {c.toRuby}\n{b.toRubyStmt (lv + 1)}{indent lv}end\n"
  | e => s!"{indent lv}{e.toRuby}\n"

def TopStmt.toRuby : TopStmt → String
  | .defn m => s!"def {m.name}({", ".intercalate m.params})\n{m.body.toRubyStmt 1}end\n"
  | .expr e => e.toRubyStmt 0

def Program.toRuby (p : Program) : String := "\n".intercalate (p.map TopStmt.toRuby)

end SpinelSem
