import SpinelSem.Syntax

namespace SpinelSem

/-!
# fuel 付き big-step 評価器

`#eval` で実行でき、`harness/` から CRuby / Spinel と突き合わせる。

Integer の扱いは `IntMode` で切り替える（docs/decisions/2026-11-29-minimal-subset.md）:
- `cruby`: 多倍長（Lean の `Int` そのまま）
- `spinel`: 符号付き64bit。演算の結果が範囲外なら `RangeError`
-/

inductive IntMode where
  | cruby
  | spinel
  deriving Repr, DecidableEq, Inhabited

inductive Value where
  | int : Int → Value
  | bool : Bool → Value
  | nil : Value
  deriving Repr, DecidableEq, Inhabited

/-- `puts` が出力する文字列（Ruby の `to_s`）。 -/
def Value.toS : Value → String
  | .int n => toString n
  | .bool true => "true"
  | .bool false => "false"
  | .nil => ""

/-- Ruby の真偽判定: false と nil だけが偽。 -/
def Value.truthy : Value → Bool
  | .bool false => false
  | .nil => false
  | _ => true

/-- Ruby のクラス名（例外メッセージ用）。 -/
def Value.className : Value → String
  | .int _ => "Integer"
  | .bool true => "TrueClass"
  | .bool false => "FalseClass"
  | .nil => "NilClass"

/-- 評価の失敗。
- `exc`: Ruby の例外（クラス名とメッセージ）
- `outOfFuel`: fuel 切れ
- `outOfModel`: このモードの意味論ではプログラムの挙動を定めない（推測で埋めない）。
  例: Spinel は int64 を超える整数リテラルを Bignum にするが、この意味論は Bignum を持たない -/
inductive Error where
  | exc : String → String → Error
  | outOfFuel : Error
  | outOfModel : String → Error
  deriving Repr, DecidableEq, Inhabited

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def inInt64 (n : Int) : Bool := int64Min ≤ n && n ≤ int64Max

/-- 演算の結果をモードに応じて検査する。Spinel は範囲外で `RangeError: integer overflow in <op>`。 -/
def IntMode.check (mode : IntMode) (opName : String) (n : Int) : Except Error Value :=
  match mode with
  | .cruby => .ok (.int n)
  | .spinel =>
    if inInt64 n then .ok (.int n)
    else .error (.exc "RangeError" s!"integer overflow in {opName}")

/-- 整数リテラル。Spinel モードで int64 の範囲外なら意味論の対象外。 -/
def evalLit (mode : IntMode) (n : Int) : Except Error Value :=
  match mode with
  | .cruby => .ok (.int n)
  | .spinel =>
    if inInt64 n then .ok (.int n)
    else .error (.outOfModel "integer literal outside int64 (Spinel makes it a Bignum)")

/-- Integer 同士の二項演算。`/` と `%` は Ruby と同じく床除算（Lean の `Int.fdiv` / `Int.fmod`）。 -/
def intBinOp (mode : IntMode) (op : BinOp) (a b : Int) : Except Error Value :=
  match op with
  | .add => mode.check "+" (a + b)
  | .sub => mode.check "-" (a - b)
  | .mul => mode.check "*" (a * b)
  | .div => if b = 0 then .error (.exc "ZeroDivisionError" "divided by 0") else mode.check "/" (a.fdiv b)
  | .mod => if b = 0 then .error (.exc "ZeroDivisionError" "divided by 0") else mode.check "%" (a.fmod b)
  | .lt => .ok (.bool (decide (a < b)))
  | .le => .ok (.bool (decide (a ≤ b)))
  | .gt => .ok (.bool (decide (a > b)))
  | .ge => .ok (.bool (decide (a ≥ b)))
  | .eq => .ok (.bool (decide (a = b)))
  | .ne => .ok (.bool (decide (a ≠ b)))

/-- 二項演算。`==` / `!=` はどの値の組でも定義される。それ以外は左辺が Integer でないと NoMethodError。 -/
def evalBinOp (mode : IntMode) (op : BinOp) : Value → Value → Except Error Value
  | .int a, .int b => intBinOp mode op a b
  | v, w =>
    match op with
    | .eq => .ok (.bool (decide (v = w)))
    | .ne => .ok (.bool (decide (v ≠ w)))
    | _ =>
      match v with
      | .int _ =>
        match op with
        | .lt | .le | .gt | .ge =>
          .error (.exc "ArgumentError" s!"comparison of Integer with {w.className} failed")
        | _ => .error (.exc "TypeError" s!"{w.className} can't be coerced into Integer")
      | _ => .error (.exc "NoMethodError" s!"undefined method '{op.name}' for an instance of {v.className}")

def evalNeg (mode : IntMode) : Value → Except Error Value
  | .int a => mode.check "-@" (-a)
  | v => .error (.exc "NoMethodError" s!"undefined method '-@' for an instance of {v.className}")

abbrev Env := List (String × Value)

/-- ローカル変数の参照。Prism が「ローカル変数」と判定した名前で、まだ代入されていなければ nil
（例: 実行されなかった if 分岐の中で代入された変数）。 -/
def Env.lookup (env : Env) (x : String) : Value :=
  match List.lookup x env with
  | some v => v
  | none => .nil

def Env.set (env : Env) (x : String) (v : Value) : Env := (x, v) :: env.filter (·.1 != x)

abbrev Methods := List MethodDef

def Methods.find? (ms : Methods) (f : String) : Option MethodDef :=
  List.find? (fun (m : MethodDef) => m.name == f) ms

/-- 評価の状態: ローカル変数と、これまでの stdout（行の逆順）。 -/
structure St where
  env : Env
  out : List String
  deriving Repr, Inhabited

/-- 評価の結果。例外で止まっても、それまでの出力は状態に残る。 -/
abbrev Outcome (α : Type) := Except Error α × St

def liftE (st : St) : Except Error α → Outcome α
  | .ok a => (.ok a, st)
  | .error e => (.error e, st)

mutual
/-- fuel 付きの big-step 評価器。fuel が尽きたら `Error.outOfFuel`。 -/
def eval (mode : IntMode) (ms : Methods) : Nat → Expr → St → Outcome Value
  | 0, _, st => (.error .outOfFuel, st)
  | _ + 1, .int n, st => liftE st (evalLit mode n)
  | _ + 1, .bool b, st => (.ok (.bool b), st)
  | _ + 1, .nil, st => (.ok .nil, st)
  | _ + 1, .var x, st => (.ok (st.env.lookup x), st)
  | fuel + 1, .assign x e, st =>
    match eval mode ms fuel e st with
    | (.ok v, st') => (.ok v, { st' with env := st'.env.set x v })
    | r => r
  | fuel + 1, .neg e, st =>
    match eval mode ms fuel e st with
    | (.ok v, st') => liftE st' (evalNeg mode v)
    | r => r
  | fuel + 1, .binop op a b, st =>
    match eval mode ms fuel a st with
    | (.ok va, st1) =>
      match eval mode ms fuel b st1 with
      | (.ok vb, st2) => liftE st2 (evalBinOp mode op va vb)
      | r => r
    | r => r
  | fuel + 1, .ite c t e, st =>
    match eval mode ms fuel c st with
    | (.ok vc, st1) => eval mode ms fuel (if vc.truthy then t else e) st1
    | r => r
  | fuel + 1, .seq a b, st =>
    match eval mode ms fuel a st with
    | (.ok _, st1) => eval mode ms fuel b st1
    | r => r
  | fuel + 1, .call f args, st =>
    match evalArgs mode ms fuel args st with
    | (.ok vs, st1) =>
      match ms.find? f with
      | none =>
        (.error (.exc "NoMethodError" s!"undefined method '{f}' for main"), st1)
      | some m =>
        if m.params.length = vs.length then
          match eval mode ms fuel m.body { st1 with env := m.params.zip vs } with
          | (.ok v, st2) => (.ok v, { st2 with env := st1.env })
          | (.error e, st2) => (.error e, st2)
        else
          (.error (.exc "ArgumentError"
            s!"wrong number of arguments (given {vs.length}, expected {m.params.length})"), st1)
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .puts args, st =>
    match evalArgs mode ms fuel args st with
    | (.ok vs, st1) =>
      let lines := if vs.isEmpty then [""] else vs.map Value.toS
      (.ok .nil, { st1 with out := lines.reverse ++ st1.out })
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .whileLoop c b, st =>
    match eval mode ms fuel c st with
    | (.ok vc, st1) =>
      if vc.truthy then
        match eval mode ms fuel b st1 with
        | (.ok _, st2) => eval mode ms fuel (.whileLoop c b) st2
        | r => r
      else (.ok .nil, st1)
    | r => r

/-- 引数を左から順に評価する。 -/
def evalArgs (mode : IntMode) (ms : Methods) : Nat → List Expr → St → Outcome (List Value)
  | 0, _, st => (.error .outOfFuel, st)
  | _ + 1, [], st => (.ok [], st)
  | fuel + 1, a :: as, st =>
    match eval mode ms fuel a st with
    | (.ok v, st1) =>
      match evalArgs mode ms fuel as st1 with
      | (.ok vs, st2) => (.ok (v :: vs), st2)
      | (.error e, st2) => (.error e, st2)
    | (.error e, st1) => (.error e, st1)
end

/-- トップレベルの文を順に実行する。`def` はその時点でメソッド表の先頭に入る（後の定義が優先）。 -/
def runTop (mode : IntMode) (fuel : Nat) : Methods → Program → St → Outcome Unit
  | _, [], st => (.ok (), st)
  | ms, .defn m :: rest, st => runTop mode fuel (m :: ms) rest st
  | ms, .expr e :: rest, st =>
    match eval mode ms fuel e st with
    | (.ok _, st1) => runTop mode fuel ms rest st1
    | (.error e, st1) => (.error e, st1)

/-- プログラム全体の実行結果: stdout と、例外で止まったならその失敗。 -/
structure RunResult where
  stdout : String
  error : Option Error
  deriving Repr

def St.stdout (st : St) : String :=
  String.join (st.out.reverse.map (· ++ "\n"))

mutual
/-- 式が `while` を含むか。 -/
def Expr.hasWhile : Expr → Bool
  | .int _ | .bool _ | .nil | .var _ => false
  | .assign _ e | .neg e => e.hasWhile
  | .binop _ a b | .seq a b => a.hasWhile || b.hasWhile
  | .ite c t e => c.hasWhile || t.hasWhile || e.hasWhile
  | .call _ args | .puts args => Expr.hasWhileList args
  | .whileLoop _ _ => true

def Expr.hasWhileList : List Expr → Bool
  | [] => false
  | e :: es => e.hasWhile || Expr.hasWhileList es
end

def TopStmt.hasWhile : TopStmt → Bool
  | .defn m => m.body.hasWhile
  | .expr e => e.hasWhile

def Program.hasWhile (p : Program) : Bool := p.any TopStmt.hasWhile

/-- Spinel の既定のモードは、`while` の中で `x = x * y` のように増えていくローカル変数を
自動で Bignum にする（README の Integer overflow の節。判定は静的解析で、その変数から代入された変数や
メソッドの戻り値にも広がる）。この意味論は Bignum を持たず、どの変数が昇格するかも定めないので、
**Spinel モードで `while` を含むプログラムが整数のオーバーフローを起こしたら意味論の対象外** にする
（docs/decisions/2026-11-30-while.md）。範囲に収まる計算は昇格してもしなくても同じ結果になる。 -/
def spinelPromotion (mode : IntMode) (p : Program) : Error → Error
  | .exc "RangeError" msg =>
    if mode = .spinel ∧ p.hasWhile = true then
      .outOfModel s!"integer overflow in a program with while ({msg}); Spinel may promote the local to a Bignum"
    else .exc "RangeError" msg
  | e => e

/-- 意味論で実行した結果（`spinelPromotion` を当てる前）。 -/
def runProgramRaw (mode : IntMode) (fuel : Nat) (p : Program) : RunResult :=
  match runTop mode fuel [] p { env := [], out := [] } with
  | (.ok (), st) => { stdout := st.stdout, error := none }
  | (.error e, st) => { stdout := st.stdout, error := some e }

def RunResult.adjust (mode : IntMode) (p : Program) (r : RunResult) : RunResult :=
  { r with error := r.error.map (spinelPromotion mode p) }

def runProgram (mode : IntMode) (fuel : Nat) (p : Program) : RunResult :=
  (runProgramRaw mode fuel p).adjust mode p

/-- `while` を含まないプログラムでは、`runProgram` は `runTop` の結果そのもの。 -/
theorem runProgram_of_noWhile {p : Program} (h : p.hasWhile = false) (mode : IntMode) (fuel : Nat) :
    runProgram mode fuel p =
      match runTop mode fuel [] p { env := [], out := [] } with
      | (.ok (), st) => { stdout := st.stdout, error := none }
      | (.error e, st) => { stdout := st.stdout, error := some e } := by
  have hs : ∀ e, spinelPromotion mode p e = e := by
    intro e
    unfold spinelPromotion
    split
    · simp [h]
    · rfl
  unfold runProgram runProgramRaw RunResult.adjust
  split <;> simp [hs]

end SpinelSem
