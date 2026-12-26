import SpinelJson
import SpinelSem.Eval

/-!
# SpinelDecode: JSON の AST を読んで、意味論で実行する

`spinel-sem`（SpinelRun.lean）と、実行だけの `spinel-sem-run`（SpinelRunOnly.lean）が共有する部分。`harness/ast.rb` が出力した JSON を
意味論の AST にして、評価器 `SpinelSem.runProgram` で動かす。出力の約束は SpinelRun.lean の先頭に書いてある。
`Lean` の下のモジュールを（間接にも）import しない: すると `spinel-sem-run` の起動が約5倍遅くなる
（docs/decisions/2026-12-23-cli-without-lean.md）。証明の外で、テストのための道具。
-/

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
    let parent : Option String := match j.getObjVal? "parent" >>= (·.getStr?) with
      | .ok p => some p
      | .error _ => none
    -- Struct のクラスはメンバーの名前の並び `struct`
    let struct ← match j.getObjVal? "struct" with
      | .ok .null => pure none
      | .ok a => pure (some (← (← a.getArr?).toList.mapM (·.getStr?)))
      | .error _ => pure none
    -- Data のクラス・モジュール・include
    let data := match j.getObjVal? "data" >>= (·.getBool?) with | .ok b => b | .error _ => false
    let isModule := match j.getObjVal? "module" >>= (·.getBool?) with | .ok b => b | .error _ => false
    let again := match j.getObjVal? "again" >>= (·.getBool?) with | .ok b => b | .error _ => false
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
    pure (.classDef { cd with data, isModule, includes, smethods, again })
  | t => throw s!"unknown top-level tag: {t}"

/-- オブジェクトの `k` の値を `v` にする。 -/
def setField (j : Json) (k : String) (v : Json) : Json :=
  match j with
  | .obj kvs => .obj ((k, v) :: kvs.filter (·.1 != k))
  | j => j

/-- RangeError でもその祖先でもない組み込みの例外クラス。これだけを捕まえる `rescue` の節は、桁あふれの RangeError を捕まえない。 -/
def notRangeClasses : List String :=
  ["ArgumentError", "EOFError", "Encoding::CompatibilityError", "FiberError", "FloatDomainError", "FrozenError", "IOError", "IndexError",
   "KeyError", "LocalJumpError", "Math::DomainError", "NameError", "NoMatchingPatternError", "NoMatchingPatternKeyError", "NoMethodError",
   "NotImplementedError", "RegexpError", "RuntimeError", "StopIteration", "ThreadError", "TypeError", "UncaughtThrowError", "ZeroDivisionError"]

/-- `rescue` の節が、桁あふれの RangeError を捕まえるかもしれないか。 -/
def catchesRange (arm : Json) : Bool :=
  match arm.getObjVal? "classes" with
  | .ok (.arr cs) => cs.isEmpty || cs.any fun c => match c with
    | .str n => !notRangeClasses.contains n
    | _ => true
  | _ => true

/-- `rescue` の節に、捕まえた例外の検査（`rangeRescueE`）を足す。変数が `=> e` のローカル変数でなければ、一時変数 `%rr` で受けてから
代入し直す。 -/
def checkArm (arm h : Json) : Json × Json :=
  let v (n : String) : Json := .mkObj [("t", "var"), ("name", .str n)]
  let seq (a b : Json) : Json := .mkObj [("t", "seq"), ("first", a), ("second", b)]
  let chk (e : Json) : Json := .mkObj [("t", "send"), ("recv", .mkObj [("t", "nil")]), ("name", "%range_rescue"), ("args", .arr #[e])]
  let tmp : Json := setField arm "var" (v "%rr")
  match arm.getObjVal? "var" with
  | .ok .null | .error _ => (tmp, seq (chk (v "%rr")) h)
  | .ok t =>
    if (t.getObjVal? "t" >>= (·.getStr?)).toOption = some "var" then (arm, seq (chk t) h)
    else
      let set : Json := .mkObj [("t", "masgn"), ("targets", .arr #[t]), ("values", .arr #[v "%rr"])]
      (tmp, seq (chk (v "%rr")) (seq set h))

/-- `ensure` の前の本体を、範囲の RangeError を検査してから起こし直す `rescue`（`Expr.rangeGuarded`）で包む。 -/
def guardBody (body : Json) : Json :=
  let rr : Json := .mkObj [("t", "var"), ("name", "%rr")]
  let arm : Json := .mkObj [("classes", .arr #["RangeError"]), ("var", rr)]
  let (arm, h) := checkArm arm (.mkObj [("t", "raise_v"), ("value", rr)])
  .mkObj [("t", "rescue"), ("body", body), ("arms", .arr #[arm]), ("handlers", .arr #[h])]

/-- プログラムのすべての `rescue` の節に `checkArm` を、`ensure` の前の本体に `guardBody` を当てる。 -/
partial def checkRescues : Json → Json
  | .arr a => .arr (a.map checkRescues)
  | .obj o =>
    let j : Json := .mkObj (o.map fun (k, x) => (k, checkRescues x))
    match (j.getObjVal? "t" >>= (·.getStr?)).toOption, j.getObjVal? "arms", j.getObjVal? "handlers" with
    | some "rescue", .ok (.arr as), .ok (.arr hs) | some "rescue_ex", .ok (.arr as), .ok (.arr hs) =>
      let r := (as.zip hs).map fun (a, h) => if catchesRange a then checkArm a h else (a, h)
      setField (setField j "arms" (.arr (r.map (·.1)))) "handlers" (.arr (r.map (·.2)))
    | some "ensure", _, _ => match j.getObjVal? "body" with
      | .ok b => setField j "body" (guardBody b)
      | _ => j
    | _, _, _ => j
  | j => j

/-- 整数の桁あふれが起きうる計算（`+`・`-`・`*`・`**`・`<<`・単項の `-`）を含むか。 -/
partial def hasArith : Json → Bool
  | .arr a => a.any hasArith
  | .obj o =>
    let j : Json := .obj o
    let str (k : String) := (j.getObjVal? k >>= (·.getStr?)).toOption.getD ""
    ["+", "-", "*"].contains (str "op") || str "t" == "neg" || (str "t" == "send" && ["**", "<<", "-@"].contains (str "name")) ||
      o.any fun (_, x) => hasArith x
  | _ => false

/-- Spinel が使わずに捨てる引数の計算を `guardBody` で包む。`fetch(k, d)` の `d` は `k` が見つかったとき、`[].count(x)` の `x` はいつも、
計算しないので桁あふれの RangeError が起きない。 -/
partial def guardDropped : Json → Json
  | .arr a => .arr (a.map guardDropped)
  | .obj o =>
    let j : Json := .mkObj (o.map fun (k, x) => (k, guardDropped x))
    match (j.getObjVal? "name" >>= (·.getStr?)).toOption, j.getObjVal? "args" with
    | some "fetch", .ok (.arr #[k, d]) => if hasArith d then setField j "args" (.arr #[k, guardBody d]) else j
    | some "count", .ok (.arr #[d]) =>
      if emptyArray ((j.getObjVal? "recv").toOption.getD .null) && hasArith d then setField j "args" (.arr #[guardBody d]) else j
    | _, _ => j
  | j => j
where
  emptyArray (r : Json) : Bool := match r.getObjVal? "t", r.getObjVal? "elems" with
    | .ok (.str "array"), .ok (.arr es) => es.isEmpty
    | _, _ => false

/-- 読む側（`harness/ast_growth.rb`）が、Spinel では Bignum の型になると言い切れた計算（`"exact": true`）を、正確な計算（`intExactE`）にする。 -/
partial def exactOpsOf : Json → Json
  | .arr a => .arr (a.map exactOpsOf)
  | .obj o =>
    let j : Json := .mkObj (o.map fun (k, x) => (k, exactOpsOf x))
    let send (r : Json) (f : String) (args : Array Json) : Json := .mkObj [("t", "send"), ("recv", r), ("name", .str f), ("args", .arr args)]
    match j.getObjVal? "exact", (j.getObjVal? "t" >>= (·.getStr?)).toOption with
    | .ok _, some "neg" => match j.getObjVal? "arg" with
      | .ok a => send a "%xneg" #[]
      | _ => j
    | .ok _, some "send" => match (j.getObjVal? "name" >>= (·.getStr?)).toOption with
      | some "**" => setField j "name" "%xpow"
      | some "<<" => setField j "name" "%xshl"
      | some "-@" => setField j "name" "%xneg"
      | _ => j
    | .ok _, some _ => match (j.getObjVal? "op" >>= (·.getStr?)).toOption, j.getObjVal? "lhs", j.getObjVal? "rhs" with
      | some "+", .ok a, .ok b => send a "%xadd" #[b]
      | some "-", .ok a, .ok b => send a "%xsub" #[b]
      | some "*", .ok a, .ok b => send a "%xmul" #[b]
      | _, _, _ => j
    | _, _ => j
  | j => j

/-- 読んだ AST に、正確な計算の印があるか。 -/
partial def hasExact : Json → Bool
  | .arr a => a.any hasExact
  | .obj o => o.any fun (k, x) => k == "exact" || hasExact x
  | _ => false

/-- Spinel が値を静的に Bignum の型にすることのあるプログラム（`Program.hasBigLit`・`Program.grows`）では、整数のオーバーフローの RangeError を
捕まえた `rescue` と `ensure` を、Spinel モードで意味論の対象外にする。Spinel が捨てる引数（`guardDropped`）の桁あふれも対象外にする（docs/decisions/2026-12-25-int-overflow.md）。 -/
def decodeProgram (j : Json) : Except String Program := do
  let decode (j : Json) : Except String Program := do (← j.getArr?).toList.mapM decodeTop
  let j := guardDropped j
  let p ← decode j
  if p.hasBigLit || p.grows then decode (checkRescues j) else pure p

/-- プログラムを動かした stdout と、stderr に出す1行（なければ空）と、終了ステータス。 -/
def runText (mode : IntMode) (fuel : Nat) (input : String) : String × String × UInt32 :=
  match Json.parse input >>= fun j => (SpinelRun.decodeProgram j).map (j, ·) with
  | .error e => ("", s!"spinel-sem: cannot read program: {e}", 4)
  | .ok (j, prog) =>
    let r := runProgram mode fuel prog
    -- 印を見ない読み方（証明の対象にする AST と同じ）で決まらなければ、印のある計算を正確な計算にして動かす。
    -- 印のある計算は、int64 に収まる間はもとの計算と同じ値になる（`intExactE`）。だから2回目の結果が変わるのは、印のある計算が
    -- 桁あふれしたときだけで、ほかの理由で止まったプログラムは2回目も同じところで止まる
    let r := match mode, r.error with
      | .spinel, some (.outOfModel _) =>
        if hasExact j then match SpinelRun.decodeProgram (exactOpsOf j) with
          | .ok p => runProgram mode fuel p
          | .error _ => r
        else r
      | _, _ => r
    let (err, status) : String × UInt32 := match r.error with
      | none => ("", 0)
      | some (.exc cls msg _) => (s!"spinel-sem: {msg} ({cls})", 1)
      | some .outOfFuel => ("spinel-sem: out of fuel (LeanOutOfFuel)", 3)
      | some (.outOfModel why) => (s!"spinel-sem: {why} (LeanOutOfModel)", 3)
      -- ブロックか while の外まで出た next / break（spinelean の Ruby のプログラムでは起きない。Prism が構文エラーにする）
      | some (.next _) | some (.brk _) | some (.brkOut _ _) => ("spinel-sem: next/break outside a block or loop (LeanOutOfModel)", 3)
      -- メソッドの外まで出た return（harness/ast.rb はトップレベルの return を読まないので起きない）
      | some (.ret _) => ("spinel-sem: return outside a method (LeanOutOfModel)", 3)
      -- rescue の節の外まで出た retry（harness/ast.rb は rescue の節の中にだけ retry を作るので起きない）
      | some .retry => ("spinel-sem: retry outside a rescue clause (LeanOutOfModel)", 3)
      -- ブロックを渡した呼び出しの外まで出た return・受け止められなかった proc の break / return
      -- （topError が読み替えるので、while もブロックも Proc も含まないプログラムでしか起きない）
      | some (.retOut _ _) | some (.brkProc _ _) | some (.retProc _ _) | some (.retHome _ _) =>
        ("spinel-sem: return/break escaped from a block (LeanOutOfModel)", 3)
    (r.stdout, err, status)

def parseMode? : String → Option IntMode
  | "cruby" => some .cruby
  | "spinel" => some .spinel
  | _ => none

/-- `spinel-sem <cruby|spinel> [fuel]`: 標準入力のプログラムを動かし、終了ステータスを返す。 -/
def runMain (args : List String) : IO UInt32 := do
  let (mode, fuel) ← match args with
    | [m] => pure (m, 1000000)
    | [m, f] => pure (m, f.toNat!)
    | _ => IO.eprintln "usage: spinel-sem <cruby|spinel> [fuel] < program.json"; return 4
  let some mode := parseMode? mode | IO.eprintln s!"unknown mode: {mode}"; return 4
  let (out, err, status) := runText mode fuel (← (← IO.getStdin).readToEnd)
  IO.print out
  unless err.isEmpty do IO.eprintln err
  return status

/-- ちょうど `n` バイト読む（途中で終わったら、そこまで）。 -/
partial def readBytes (h : IO.FS.Stream) (n : Nat) (acc : ByteArray := .empty) : IO ByteArray := do
  if acc.size ≥ n then return acc
  let b ← h.read (n - acc.size).toUSize
  if b.isEmpty then return acc
  readBytes h n (acc ++ b)

/-- 起動を使い回して、プログラムを順に動かす。1本は「`<cruby|spinel> <JSON のバイト数>` の行と JSON」で受け取り、
「`<終了ステータス> <stdout のバイト数> <stderr のバイト数>` の行と、stdout と stderr」を返す。 -/
partial def serve : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  let line ← stdin.getLine
  if line.isEmpty then return 0
  let [mode, size] := line.trimAscii.toString.splitOn " " | IO.eprintln s!"bad request: {line}"; return 4
  let some mode := parseMode? mode | IO.eprintln s!"unknown mode: {mode}"; return 4
  let (out, err, status) := runText mode 1000000 (String.fromUTF8! (← readBytes stdin size.toNat!))
  stdout.putStr s!"{status} {out.utf8ByteSize} {err.utf8ByteSize}\n"
  stdout.putStr out
  stdout.putStr err
  stdout.flush
  serve

end SpinelRun
