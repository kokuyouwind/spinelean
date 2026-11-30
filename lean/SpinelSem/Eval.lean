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
  /-- 不変な文字列（段階2）。中身は ASCII に限る（`evalStr`） -/
  | str : String → Value
  /-- 値オブジェクト（段階3）: クラス名と、インスタンス変数の表（名前は `@` を含む。後に代入したものが先頭）。
  インスタンス変数は initialize の中でしか書けず、同一性を見る操作はないので、ヒープを持たずに値として扱う
  （docs/decisions/2026-11-30-value-object.md） -/
  | obj : String → List (String × Value) → Value
  deriving Repr, Inhabited

mutual
/-- `Value` の等しさの判定（`obj` が `List (String × Value)` を入れ子に持つので、`deriving DecidableEq` が使えない）。 -/
def Value.beq : Value → Value → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .nil, .nil => true
  | .str a, .str b => a == b
  | .obj c fs, .obj d gs => c == d && Value.beqFields fs gs
  | _, _ => false

def Value.beqFields : List (String × Value) → List (String × Value) → Bool
  | [], [] => true
  | (x, v) :: fs, (y, w) :: gs => x == y && Value.beq v w && Value.beqFields fs gs
  | _, _ => false
end

mutual
theorem Value.beq_iff : ∀ a b : Value, Value.beq a b = true ↔ a = b
  | .int a, .int b => by simp [Value.beq]
  | .bool a, .bool b => by simp [Value.beq]
  | .nil, .nil => by simp [Value.beq]
  | .str a, .str b => by simp [Value.beq]
  | .obj c fs, .obj d gs => by simp [Value.beq, Value.beqFields_iff fs gs]
  | .int _, .bool _ | .int _, .nil | .int _, .str _ | .int _, .obj _ _
  | .bool _, .int _ | .bool _, .nil | .bool _, .str _ | .bool _, .obj _ _
  | .nil, .int _ | .nil, .bool _ | .nil, .str _ | .nil, .obj _ _
  | .str _, .int _ | .str _, .bool _ | .str _, .nil | .str _, .obj _ _
  | .obj _ _, .int _ | .obj _ _, .bool _ | .obj _ _, .nil | .obj _ _, .str _ => by simp [Value.beq]

theorem Value.beqFields_iff : ∀ fs gs : List (String × Value), Value.beqFields fs gs = true ↔ fs = gs
  | [], [] => by simp [Value.beqFields]
  | (x, v) :: fs, (y, w) :: gs => by simp [Value.beqFields, Value.beq_iff v w, Value.beqFields_iff fs gs]
  | [], _ :: _ | _ :: _, [] => by simp [Value.beqFields]
end

instance : DecidableEq Value := fun a b => decidable_of_iff _ (Value.beq_iff a b)

/-- 値オブジェクトか（`puts`・式展開・`==` で、意味論の対象外になる場合を分けるのに使う）。 -/
def Value.isObj : Value → Bool
  | .obj _ _ => true
  | _ => false

@[simp] theorem Value.isObj_int (n : Int) : (Value.int n).isObj = false := rfl
@[simp] theorem Value.isObj_bool (b : Bool) : (Value.bool b).isObj = false := rfl
@[simp] theorem Value.isObj_nil : Value.nil.isObj = false := rfl
@[simp] theorem Value.isObj_str (s : String) : (Value.str s).isObj = false := rfl
@[simp] theorem Value.isObj_obj (c : String) (fs : List (String × Value)) : (Value.obj c fs).isObj = true := rfl

/-- `puts` と式展開が使う文字列（Ruby の `to_s`）。 -/
def Value.toS : Value → String
  | .int n => toString n
  | .bool true => "true"
  | .bool false => "false"
  | .nil => ""
  | .str s => s
  -- 使われない（`puts` と式展開は、値オブジェクトを意味論の対象外にする）
  | .obj _ _ => ""

/-- `puts` が1行として出す文字列。Ruby の `puts` は、文字列が改行で終わっていれば改行を足さないので、
最後の改行を落としておく（`St.stdout` が行ごとに改行を足す）。 -/
def Value.putsLine : Value → String
  | .str s => if s.toList.getLast? = some '\n' then String.ofList s.toList.dropLast else s
  | v => v.toS

@[simp] theorem Value.putsLine_int (n : Int) : (Value.int n).putsLine = toString n := rfl
@[simp] theorem Value.putsLine_bool (b : Bool) : (Value.bool b).putsLine = (Value.bool b).toS := rfl
@[simp] theorem Value.putsLine_nil : Value.nil.putsLine = "" := rfl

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
  | .str _ => "String"
  | .obj c _ => c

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

/-- 式展開と `Integer#to_s` 以外で文字列の値を作るときの検査。意味論が扱う文字列は ASCII（0〜127）だけ
（エンコーディングの差を避ける。docs/decisions/2026-11-30-string.md）。`harness/ast.rb` も ASCII でないリテラルを読まない。 -/
def isAscii (s : String) : Bool := s.toList.all (·.toNat < 128)

/-- 文字列リテラル。ASCII でなければ意味論の対象外。 -/
def evalStr (s : String) : Except Error Value :=
  if isAscii s then .ok (.str s) else .error (.outOfModel "non-ASCII string literal")

/-- 左辺が String の二項演算（`==` / `!=` は `evalBinOp` が先に扱う）。
`+` は連結、右辺が String でなければ TypeError。String にない `-` と `/` は NoMethodError。
String にあるが段階2に入れていない `*`・`%`・比較は意味論の対象外。 -/
def strBinOp (op : BinOp) (a : String) (w : Value) : Except Error Value :=
  match op, w with
  | .add, .str b => .ok (.str (a ++ b))
  | .add, .nil => .error (.exc "TypeError" "no implicit conversion of nil into String")
  | .add, w => .error (.exc "TypeError" s!"no implicit conversion of {w.className} into String")
  | .sub, _ | .div, _ => .error (.exc "NoMethodError" s!"undefined method '{op.name}' for an instance of String")
  | _, _ => .error (.outOfModel s!"String#{op.name} is not in the semantics")

/-- 両辺が値オブジェクトの `==` / `!=`。Ruby の既定（`BasicObject#==`）は同一性で比べるので、意味論の対象外（段階3）。
片方だけが値オブジェクトなら、同一でないことが確かなので `false` / `true`（BalasRuby は `==` を定義させない）。 -/
def objEqOutOfModel : Except Error Value :=
  .error (.outOfModel "== between objects compares identity, which the semantics does not model")

/-- 二項演算。`==` / `!=` はどの値の組でも定義される（両辺が値オブジェクトなら意味論の対象外）。
それ以外は左辺が Integer でないと NoMethodError。 -/
def evalBinOp (mode : IntMode) (op : BinOp) : Value → Value → Except Error Value
  | .int a, .int b => intBinOp mode op a b
  | v, w =>
    match op with
    | .eq => if v.isObj && w.isObj then objEqOutOfModel else .ok (.bool (decide (v = w)))
    | .ne => if v.isObj && w.isObj then objEqOutOfModel else .ok (.bool (decide (v ≠ w)))
    | _ =>
      match v with
      | .str a => strBinOp op a w
      | .int _ =>
        match op with
        | .lt | .le | .gt | .ge =>
          .error (.exc "ArgumentError" s!"comparison of Integer with {w.className} failed")
        | _ => .error (.exc "TypeError" s!"{w.className} can't be coerced into Integer")
      | _ => .error (.exc "NoMethodError" s!"undefined method '{op.name}' for an instance of {v.className}")

def evalNeg (mode : IntMode) : Value → Except Error Value
  | .int a => mode.check "-@" (-a)
  | v => .error (.exc "NoMethodError" s!"undefined method '-@' for an instance of {v.className}")

/-- 式展開の結果: 部分の `to_s` を左からつなぐ。 -/
def interpStr (vs : List Value) : String := String.join (vs.map Value.toS)

/-- Ruby の `String#to_i` が読み飛ばす空白（C の isspace）。 -/
def isRubySpace (c : Char) : Bool :=
  c = ' ' || c = '\t' || c = '\n' || c = '\x0b' || c = '\x0c' || c = '\r'

def digitVal (c : Char) : Nat := c.toNat - '0'.toNat

/-- 1桁目を読んだ後の10進の数字の並び。数字の間の `_` は1つだけ読み飛ばす（`"1_000"` は 1000、`"1__0"` は 1）。 -/
def readDec (acc : Nat) : List Char → Nat
  | c :: r =>
    if c.isDigit then readDec (acc * 10 + digitVal c) r
    else if c = '_' then
      match r with
      | d :: r' => if d.isDigit then readDec (acc * 10 + digitVal d) r' else acc
      | [] => acc
    else acc
  | [] => acc

/-- 符号の後ろの数字の並びを読む（1文字目が数字でなければ 0）。 -/
def readDigits : List Char → Nat
  | c :: r => if c.isDigit then readDec (digitVal c) r else 0
  | [] => 0

/-- 先頭の符号を読む（`-` なら負）。 -/
def splitSign : List Char → Bool × List Char
  | '-' :: r => (true, r)
  | '+' :: r => (false, r)
  | r => (false, r)

/-- `0d` / `0D` で始まるか。 -/
def has0dPrefix : List Char → Bool
  | '0' :: d :: _ => d = 'd' || d = 'D'
  | _ => false

/-- `String#to_i`（10進）。先頭の空白、符号、数字の並びを読み、読めなければ 0。
- `"0d12"` のような `0d` / `0D` の接頭辞は、CRuby は10進の印として読み飛ばす（12）が、Spinel は 0 を返す
  （2026-11-30 に実機で確認）。CRuby モードは CRuby に合わせ、Spinel モードは意味論の対象外にする
- 結果が int64 に収まらないとき、Spinel は `RangeError: integer overflow parsing "..."`（2026-11-30 に実機で確認）。
  CRuby は多倍長の整数を返す -/
def strToI (mode : IntMode) (s : String) : Except Error Value :=
  let p := splitSign (s.toList.dropWhile isRubySpace)
  let signed (n : Nat) : Int := if p.1 then -(n : Int) else n
  if has0dPrefix p.2 then
    match mode with
    | .cruby => .ok (.int (signed (readDigits (p.2.drop 2))))
    | .spinel => .error (.outOfModel "String#to_i with a 0d prefix (CRuby reads it as decimal, Spinel returns 0)")
  else
    match mode with
    | .cruby => .ok (.int (signed (readDigits p.2)))
    | .spinel =>
      let v := signed (readDigits p.2)
      if inInt64 v then .ok (.int v) else .error (.exc "RangeError" s!"integer overflow parsing {s.quote}")

/-- `String#[]` に Integer を1つ渡した形。負の添字は後ろから数え、範囲外なら nil。 -/
def strIndex (s : String) (i : Int) : Value :=
  let cs := s.toList
  let j : Int := if i < 0 then i + cs.length else i
  if 0 ≤ j ∧ j < cs.length then .str (String.singleton (cs.getD j.toNat 'a')) else .nil

/-- レシーバつきの組み込みメソッド（段階2）。これ以外の組（`nil.to_s`、`String#*`、`s[i, n]` など）は
Ruby では定義されていても意味論の対象外にする（推測で埋めない。docs/decisions/2026-11-30-string.md）。 -/
def evalSend (mode : IntMode) : Value → String → List Value → Except Error Value
  | .int n, "to_s", [] => .ok (.str (toString n))
  | .str s, "length", [] => .ok (.int s.length)
  | .str s, "[]", [.int i] => .ok (strIndex s i)
  | .str s, "to_i", [] => strToI mode s
  | v, f, vs => .error (.outOfModel s!"{v.className}#{f} with {vs.length} argument(s) is not in the semantics")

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

/-! ## 値オブジェクト（段階3。docs/decisions/2026-11-30-value-object.md）

クラス `C` のインスタンスメソッド `m` は、メソッド表に `C#m` という名前で入る（Ruby のメソッド名は `#` を含まない）。
レシーバは1つ目の引数として渡し、ローカル変数 `self` に入れる。initialize は作りかけのオブジェクトをローカル変数
`%ctor` に入れて呼び、本体の後に `%ctor` を返す（`C.new` の値）。`self` も `%ctor` も Ruby のローカル変数の名前にはならない。
initialize の中には `self` がないので、作りかけのオブジェクトは外に出ない（`self` もレシーバなしのインスタンスメソッドの呼び出しも意味論の対象外）。 -/

/-- インスタンスメソッドの中で、レシーバを入れておくローカル変数の名前。 -/
def selfKey : String := "self"

/-- initialize の中で、作りかけのオブジェクトを入れておくローカル変数の名前。 -/
def ctorKey : String := "%ctor"

/-- クラス `c` のインスタンスメソッド `f` の、メソッド表での名前。 -/
def methodKey (c f : String) : String := c ++ "#" ++ f

/-- クラス `c` の initialize の、メソッド表での名前（`C.new` が呼ぶ）。 -/
def ctorName (c : String) : String := methodKey c "initialize"

/-- `self`。インスタンスメソッドの外（initialize の中を含む）では意味論の対象外。 -/
def evalSelf (env : Env) : Except Error Value :=
  match List.lookup selfKey env with
  | some v => .ok v
  | none => .error (.outOfModel "self outside an instance method (or inside initialize)")

/-- いまのオブジェクトのインスタンス変数（initialize の中なら作りかけのもの）。 -/
def curFields (env : Env) : Option (List (String × Value)) :=
  match List.lookup ctorKey env with
  | some (.obj _ fs) => some fs
  | _ =>
    match List.lookup selfKey env with
    | some (.obj _ fs) => some fs
    | _ => none

/-- インスタンス変数 `@x` を読む。代入されていなければ nil（Ruby と同じ）。 -/
def evalIvar (env : Env) (x : String) : Except Error Value :=
  match curFields env with
  | some fs => .ok (Env.lookup fs x)
  | none => .error (.outOfModel "instance variable outside an instance method")

/-- インスタンス変数 `@x` に代入する。initialize の中だけ（それ以外ではオブジェクトの変更になるので意味論の対象外）。 -/
def setIvar (env : Env) (x : String) (v : Value) : Except Error Env :=
  match List.lookup ctorKey env with
  | some (.obj c fs) => .ok (env.set ctorKey (.obj c (Env.set fs x v)))
  | _ => .error (.outOfModel "instance variable assignment outside initialize")

/-- メソッド表にないメソッドを呼んだときの失敗。
- `C#initialize`（`C.new`）: クラス `C` が定義されていない（NameError）
- `C#m`: クラス `C` に `m` がない。Ruby では Object のメソッド（`to_s`・`inspect`・`object_id` など）が呼ばれうるので、意味論の対象外
- それ以外（トップレベルのメソッド）: NoMethodError

Spinel はクラスをコンパイル時に解決するので、定義より前の `C.new` も動く（2026-11-30 に実機で確認）。
Spinel モードでは NameError の代わりに意味論の対象外にする。 -/
def missingMethod (mode : IntMode) (f : String) : Error :=
  if f.endsWith "#initialize" then
    match mode with
    | .cruby => .exc "NameError" s!"uninitialized constant ({f})"
    | .spinel => .outOfModel s!"{f} before the class is defined (Spinel resolves classes at compile time)"
  else if f.contains '#' then .outOfModel s!"method {f} is not defined (methods of Object are not in the semantics)"
  else .exc "NoMethodError" s!"undefined method '{f}' for main"

/-- 引数の数が合わないときの ArgumentError。インスタンスメソッドはレシーバの分を数えない。 -/
def arityError (m : MethodDef) (vs : List Value) : Error :=
  let d := if m.name.contains '#' then 1 else 0
  .exc "ArgumentError" s!"wrong number of arguments (given {vs.length - d}, expected {m.params.length - d})"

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

/-- `@x = v` の結果。 -/
def ivarSetO (st : St) (x : String) (v : Value) : Outcome Value :=
  match setIvar st.env x v with
  | .ok env' => (.ok v, { st with env := env' })
  | .error e => (.error e, st)

/-- メソッド表 `ms` の中のメソッドを呼ぶ。本体は `run m` で実行し、呼び出しの後はローカル変数を元に戻す。
引数の数が合わなければ ArgumentError、見つからなければ `missingMethod`（評価器の `call` と同じ）。 -/
def invokeO (mode : IntMode) (ms : Methods) (run : MethodDef → St → Outcome Value) (f : String) (vs : List Value)
    (st : St) : Outcome Value :=
  match ms.find? f with
  | none => (.error (missingMethod mode f), st)
  | some m =>
    if m.params.length = vs.length then
      match run m { st with env := m.params.zip vs } with
      | (.ok v, st2) => (.ok v, { st2 with env := st.env })
      | (.error e, st2) => (.error e, st2)
    else
      (.error (arityError m vs), st)

/-- `obj.initialize(...)`（Ruby では private なので NoMethodError だが、メッセージの形を決めずに意味論の対象外にする）。 -/
def initPrivate : Error := .outOfModel "calling initialize directly (it is private)"

/-- レシーバつきの呼び出し `v.f(vs)`。値オブジェクトならクラスのインスタンスメソッド `C#f` を、
レシーバを1つ目の引数にして呼ぶ（`inv`）。それ以外は組み込みのメソッド（`evalSend`）。 -/
def dispatchO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (v : Value) (f : String)
    (vs : List Value) (st : St) : Outcome Value :=
  match v with
  | .obj c _ => if f = "initialize" then (.error initPrivate, st) else inv (methodKey c f) (v :: vs) st
  | _ => liftE st (evalSend mode v f vs)

@[simp] theorem dispatchO_int (mode : IntMode) (inv : String → List Value → St → Outcome Value) (n : Int)
    (f : String) (vs : List Value) (st : St) :
    dispatchO mode inv (.int n) f vs st = liftE st (evalSend mode (.int n) f vs) := rfl
@[simp] theorem dispatchO_bool (mode : IntMode) (inv : String → List Value → St → Outcome Value) (b : Bool)
    (f : String) (vs : List Value) (st : St) :
    dispatchO mode inv (.bool b) f vs st = liftE st (evalSend mode (.bool b) f vs) := rfl
@[simp] theorem dispatchO_nil (mode : IntMode) (inv : String → List Value → St → Outcome Value)
    (f : String) (vs : List Value) (st : St) :
    dispatchO mode inv .nil f vs st = liftE st (evalSend mode .nil f vs) := rfl
@[simp] theorem dispatchO_str (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String)
    (f : String) (vs : List Value) (st : St) :
    dispatchO mode inv (.str s) f vs st = liftE st (evalSend mode (.str s) f vs) := rfl

/-- `puts(vs)`。値オブジェクトを出力すると Ruby はアドレスを含む文字列（`#<C:0x...>`）を出すので、意味論の対象外（段階3）。 -/
def putsO (vs : List Value) (st : St) : Outcome Value :=
  if vs.any Value.isObj then (.error (.outOfModel "puts of an object (its to_s shows the address)"), st)
  else
    let lines := if vs.isEmpty then [""] else vs.map Value.putsLine
    (.ok .nil, { st with out := lines.reverse ++ st.out })

/-- 式展開。値オブジェクトを埋め込むのは `puts` と同じ理由で意味論の対象外（段階3）。 -/
def interpO (vs : List Value) (st : St) : Outcome Value :=
  if vs.any Value.isObj then (.error (.outOfModel "interpolation of an object (its to_s shows the address)"), st)
  else (.ok (.str (interpStr vs)), st)

@[simp] theorem putsO_of_noObj {vs : List Value} (h : vs.any Value.isObj = false) (st : St) :
    putsO vs st = (.ok .nil, { st with out := (if vs.isEmpty then [""] else vs.map Value.putsLine).reverse ++ st.out }) := by
  simp [putsO, h]

@[simp] theorem interpO_of_noObj {vs : List Value} (h : vs.any Value.isObj = false) (st : St) :
    interpO vs st = (.ok (.str (interpStr vs)), st) := by
  simp [interpO, h]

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
      | none => (.error (missingMethod mode f), st1)
      | some m =>
        if m.params.length = vs.length then
          match eval mode ms fuel m.body { st1 with env := m.params.zip vs } with
          | (.ok v, st2) => (.ok v, { st2 with env := st1.env })
          | (.error e, st2) => (.error e, st2)
        else
          (.error (arityError m vs), st1)
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .puts args, st =>
    match evalArgs mode ms fuel args st with
    | (.ok vs, st1) => putsO vs st1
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
  | _ + 1, .str s, st => liftE st (evalStr s)
  | fuel + 1, .interp parts, st =>
    match evalArgs mode ms fuel parts st with
    | (.ok vs, st1) => interpO vs st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .send r f args, st =>
    match eval mode ms fuel r st with
    | (.ok v, st1) =>
      match evalArgs mode ms fuel args st1 with
      | (.ok vs, st2) =>
        dispatchO mode (fun g ws s => invokeO mode ms (fun m s' => eval mode ms fuel m.body s') g ws s) v f vs st2
      | (.error e, st2) => (.error e, st2)
    | r => r
  | _ + 1, .self, st => liftE st (evalSelf st.env)
  | _ + 1, .ivar x, st => liftE st (evalIvar st.env x)
  | fuel + 1, .ivarSet x e, st =>
    match eval mode ms fuel e st with
    | (.ok v, st') => ivarSetO st' x v
    | r => r
  | fuel + 1, .new c args, st =>
    match evalArgs mode ms fuel args st with
    | (.ok vs, st1) => invokeO mode ms (fun m s => eval mode ms fuel m.body s) (ctorName c) (.obj c [] :: vs) st1
    | (.error e, st1) => (.error e, st1)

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

/-! ## クラスの定義（段階3） -/

/-- 識別子（英数字と `_`）。証明の中で `decide` が計算できるよう、文字のリストで書く。 -/
def isIdentChars (cs : List Char) : Bool := !cs.isEmpty && cs.all (fun c => c.isAlphanum || c == '_')

/-- BalasRuby のメソッド名: 小文字か `_` で始まる識別子で、末尾に `?` か `!` を1つ付けてよい。 -/
def isMethodName (s : String) : Bool :=
  let cs := s.toList
  let core := if cs.getLast? = some '?' || cs.getLast? = some '!' then cs.dropLast else cs
  isIdentChars core && (match core.head? with | some c => c.isLower || c == '_' | none => false)

/-- クラスに定義させないメソッド名。Ruby が暗黙に呼ぶもの（変換 `to_str` / `coerce` など、`method_missing`、
`respond_to?`）と、レシーバなしで書くと組み込みと区別できないもの（`puts` など）。 -/
def reservedMethodNames : List String :=
  ["coerce", "to_str", "to_int", "to_ary", "to_hash", "to_proc", "to_sym", "to_io", "to_path", "to_regexp",
   "method_missing", "respond_to_missing?", "respond_to?", "initialize_copy", "initialize_clone", "initialize_dup",
   "puts", "p", "print", "raise", "new", "allocate", "class", "send", "__send__", "public_send",
   "instance_variable_get", "instance_variable_set", "freeze", "dup", "clone", "equal?", "object_id", "__id__",
   "hash", "eql?", "inspect", "to_s"]

/-- 組み込みのクラス（再オープンになるのでクラス名にさせない）。 -/
def reservedClassNames : List String :=
  ["Integer", "String", "NilClass", "TrueClass", "FalseClass", "Object", "BasicObject", "Kernel", "Comparable",
   "Numeric", "Float", "Symbol", "Array", "Hash", "Class", "Module", "Struct", "Proc", "Range"]

def ClassMember.ok : ClassMember → Bool
  | .reader x => isMethodName x && !(reservedMethodNames.contains x) && x != "initialize"
  | .defn m =>
    isMethodName m.name && !(reservedMethodNames.contains m.name) &&
      m.params.all (fun p => p != selfKey && p != ctorKey)

/-- 意味論が扱えるクラスの定義か: 大文字で始まる識別子の名前、組み込みのクラスでない、まだ定義されていない
（再オープンでない）、メンバーの名前が BalasRuby のメソッド名。 -/
def ClassDef.ok (ms : Methods) (cd : ClassDef) : Bool :=
  isIdentChars cd.name.toList && (match cd.name.toList.head? with | some c => c.isUpper | none => false) &&
    !(reservedClassNames.contains cd.name) && (ms.find? (ctorName cd.name)).isNone &&
    cd.members.all ClassMember.ok

/-- クラス `c` のメンバーを、メソッド表に入れるメソッドにする。
- `attr_reader :x` は `C#x(self)`、本体は `@x`
- `def initialize(ps)` は `C#initialize(%ctor, ps)`、本体の後に作ったオブジェクト `%ctor` を返す
- `def m(ps)` は `C#m(self, ps)` -/
def ClassMember.toMethod (c : String) : ClassMember → MethodDef
  | .reader x => { name := methodKey c x, params := [selfKey], body := .ivar ("@" ++ x) }
  | .defn m =>
    if m.name = "initialize" then { name := ctorName c, params := ctorKey :: m.params, body := .seq m.body (.var ctorKey) }
    else { name := methodKey c m.name, params := selfKey :: m.params, body := m.body }

def ClassMember.isInit : ClassMember → Bool
  | .defn m => m.name == "initialize"
  | .reader _ => false

/-- クラスの定義でメソッド表の先頭に足すメソッド（後に書いたものが先頭）。initialize がなければ引数なしの initialize を足す。 -/
def ClassDef.toMethods (cd : ClassDef) : Methods :=
  let ms := cd.members.reverse.map (ClassMember.toMethod cd.name)
  if cd.members.any ClassMember.isInit then ms
  else ms ++ [{ name := ctorName cd.name, params := [ctorKey], body := .var ctorKey }]

def classDefError : Error :=
  .outOfModel "class definition outside BalasRuby (reopening, builtin class or reserved method name)"

/-- トップレベルの文を順に実行する。`def` はその時点でメソッド表の先頭に入る（後の定義が優先）。 -/
def runTop (mode : IntMode) (fuel : Nat) : Methods → Program → St → Outcome Unit
  | _, [], st => (.ok (), st)
  | ms, .defn m :: rest, st => runTop mode fuel (m :: ms) rest st
  | ms, .classDef cd :: rest, st =>
    if cd.ok ms then runTop mode fuel (cd.toMethods ++ ms) rest st else (.error classDefError, st)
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
  | .int _ | .bool _ | .nil | .var _ | .str _ | .self | .ivar _ => false
  | .assign _ e | .neg e | .ivarSet _ e => e.hasWhile
  | .binop _ a b | .seq a b => a.hasWhile || b.hasWhile
  | .ite c t e => c.hasWhile || t.hasWhile || e.hasWhile
  | .call _ args | .puts args | .interp args | .new _ args => Expr.hasWhileList args
  | .send r _ args => r.hasWhile || Expr.hasWhileList args
  | .whileLoop _ _ => true

def Expr.hasWhileList : List Expr → Bool
  | [] => false
  | e :: es => e.hasWhile || Expr.hasWhileList es
end

def ClassMember.hasWhile : ClassMember → Bool
  | .defn m => m.body.hasWhile
  | .reader _ => false

def TopStmt.hasWhile : TopStmt → Bool
  | .defn m => m.body.hasWhile
  | .expr e => e.hasWhile
  | .classDef cd => cd.members.any ClassMember.hasWhile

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
