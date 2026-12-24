import SpinelSem.ByteStrOps
import SpinelSem.CoreMethodData
import SpinelSem.FormatOps
import SpinelSem.IntBitOps
import SpinelSem.KernelConvOps
import SpinelSem.MarshalOps
import SpinelSem.MathInvTrigOps
import SpinelSem.MathLibmOps
import SpinelSem.RegexOps
import SpinelSem.StrBlockOps
import SpinelSem.StrKey
import SpinelSem.StrMiscOps
import SpinelSem.StrQueryOps
import SpinelSem.StrToCOps
import SpinelSem.Syntax
import SpinelSem.TimeOps
import SpinelSem.UnicodeNormOps
import SpinelSem.UnpackOps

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

/-- Float の Range の端（docs/decisions/2026-12-05-float-range.md）: Integer か Float。端のない側の `nil`
（終わりのない `1..`・始まりのない `..5`。docs/decisions/2026-12-05-endless-range.md）を足した。 -/
inductive RangeEnd where
  | int : Int → RangeEnd
  | float : Float.Model → RangeEnd
  | nil : RangeEnd
  /-- String の端（`"a".."e"`・`"a"..`・`.."e"`。docs/decisions/2026-12-06-string-range.md）。String の Range は、両端が
  String か、一方が String で他方が nil のものだけ（`evalRange`） -/
  | str : String → RangeEnd
  deriving Repr, DecidableEq, Inhabited

/-- 端がない（`1..` の終わり・`..3` の始まり）か。 -/
def RangeEnd.isNil : RangeEnd → Bool
  | .nil => true
  | _ => false

/-- 端が String か。 -/
def RangeEnd.isStr : RangeEnd → Bool
  | .str _ => true
  | _ => false

@[simp] theorem RangeEnd.isStr_int (n : Int) : (RangeEnd.int n).isStr = false := rfl
@[simp] theorem RangeEnd.isStr_float (f : Float.Model) : (RangeEnd.float f).isStr = false := rfl
@[simp] theorem RangeEnd.isStr_nil : RangeEnd.nil.isStr = false := rfl
@[simp] theorem RangeEnd.isStr_str (s : String) : (RangeEnd.str s).isStr = true := rfl

/-- 端の `to_s`（`nil` は空の文字列。`(1..).to_s` は `"1.."`）。 -/
def RangeEnd.toS : RangeEnd → String
  | .int n => toString n
  | .float f => floatToS f
  | .nil => ""
  | .str s => s

inductive Value where
  | int : Int → Value
  | bool : Bool → Value
  | nil : Value
  /-- 不変な文字列。エンコーディングは UTF-8（ASCII だけの中身は US-ASCII と区別しない。docs/decisions/2026-12-17-utf8-strings.md） -/
  | str : String → Value
  /-- 値オブジェクト: クラス名と、インスタンス変数の表（名前は `@` を含む。後に代入したものが先頭）。
  インスタンス変数は initialize の中でしか書けず、同一性を見る操作はないので、ヒープを持たずに値として扱う
  （docs/decisions/2026-11-30-value-object.md） -/
  | obj : String → List (String × Value) → Value
  /-- ヒープに置いたオブジェクトへの参照: クラス名（配列は `"Array"`）と番地。
  クラスは後から変わらないので、例外メッセージのために参照の側にも持たせる（docs/decisions/2026-11-30-heap-array-block.md） -/
  | ref : String → Nat → Value
  /-- 倍精度の浮動小数点数。IEEE 754 binary64 の論理モデル `Float.Model`（Lean のコア。`@[extern]` を使わない）。
  NaN は1つにまとめてある（Ruby から NaN のビット列は観測できない）（docs/decisions/2026-11-30-float.md） -/
  | float : Float.Model → Value
  /-- Integer を両端にした Range `lo..hi`（`excl = true` なら `lo...hi`）。Range は不変で、同一性を見る操作も
  入れていないので、ヒープに置かずに値として扱う（docs/decisions/2026-12-01-range-until.md） -/
  | range : Int → Int → Bool → Value
  /-- 端の少なくとも一方が Float の Range（`1.0..2.0`・`1..2.5`・`0.5...3`）。両端は `<=>` で比べられる
  （NaN を含まない。作るときに ArgumentError にする）。Integer の Range と同じく不変なので値として扱う
  （docs/decisions/2026-12-05-float-range.md） -/
  | frange : RangeEnd → RangeEnd → Bool → Value
  /-- Symbol（docs/decisions/2026-12-02-symbol-const-masgn.md）。名前で決まる不変の値で、同じ名前の Symbol は
  同じオブジェクトなので、ヒープに置かずに値として扱う -/
  | sym : String → Value
  /-- 例外のオブジェクト（docs/decisions/2026-12-02-raise-rescue-defaults.md）: クラス名とメッセージ。`rescue => e` で受け取る。
  メソッドは `message`・`to_s`・`is_a?` だけで、同一性を見る操作（`==` など）は意味論の対象外なので、ヒープに置かずに値として扱う -/
  | exc : String → String → Value → Value
  deriving Repr, Inhabited

mutual
/-- `Value` の等しさの判定（`obj` が `List (String × Value)` を入れ子に持つので、`deriving DecidableEq` が使えない）。 -/
def Value.beq : Value → Value → Bool
  | .int a, .int b => a == b
  | .bool a, .bool b => a == b
  | .nil, .nil => true
  | .str a, .str b => a == b
  | .obj c fs, .obj d gs => c == d && Value.beqFields fs gs
  | .ref c a, .ref d b => c == d && a == b
  | .float a, .float b => decide (a = b)
  | .range a b x, .range c d y => a == c && b == d && x == y
  | .frange a b x, .frange c d y => decide (a = c) && decide (b = d) && x == y
  | .sym a, .sym b => a == b
  | .exc c m r, .exc d n q => c == d && m == n && Value.beq r q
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
  | .ref c a, .ref d b => by simp [Value.beq]
  | .float a, .float b => by simp [Value.beq]
  | .range a b x, .range c d y => by simp [Value.beq, and_assoc]
  | .frange a b x, .frange c d y => by simp [Value.beq, and_assoc]
  | .sym a, .sym b => by simp [Value.beq]
  | .exc c m r, .exc d n q => by simp [Value.beq, Value.beq_iff r q, and_assoc]
  | .int _, .bool _ | .int _, .nil | .int _, .str _ | .int _, .obj _ _ | .int _, .ref _ _ | .int _, .float _ | .int _, .range _ _ _ | .int _, .frange _ _ _ | .int _, .sym _ | .int _, .exc _ _ _
  | .bool _, .int _ | .bool _, .nil | .bool _, .str _ | .bool _, .obj _ _ | .bool _, .ref _ _ | .bool _, .float _ | .bool _, .range _ _ _ | .bool _, .frange _ _ _ | .bool _, .sym _ | .bool _, .exc _ _ _
  | .nil, .int _ | .nil, .bool _ | .nil, .str _ | .nil, .obj _ _ | .nil, .ref _ _ | .nil, .float _ | .nil, .range _ _ _ | .nil, .frange _ _ _ | .nil, .sym _ | .nil, .exc _ _ _
  | .str _, .int _ | .str _, .bool _ | .str _, .nil | .str _, .obj _ _ | .str _, .ref _ _ | .str _, .float _ | .str _, .range _ _ _ | .str _, .frange _ _ _ | .str _, .sym _ | .str _, .exc _ _ _
  | .obj _ _, .int _ | .obj _ _, .bool _ | .obj _ _, .nil | .obj _ _, .str _ | .obj _ _, .ref _ _ | .obj _ _, .float _ | .obj _ _, .range _ _ _ | .obj _ _, .frange _ _ _ | .obj _ _, .sym _ | .obj _ _, .exc _ _ _
  | .ref _ _, .int _ | .ref _ _, .bool _ | .ref _ _, .nil | .ref _ _, .str _ | .ref _ _, .obj _ _ | .ref _ _, .float _ | .ref _ _, .range _ _ _ | .ref _ _, .frange _ _ _ | .ref _ _, .sym _ | .ref _ _, .exc _ _ _
  | .float _, .int _ | .float _, .bool _ | .float _, .nil | .float _, .str _ | .float _, .obj _ _ | .float _, .ref _ _ | .float _, .range _ _ _ | .float _, .frange _ _ _ | .float _, .sym _ | .float _, .exc _ _ _
  | .range _ _ _, .int _ | .range _ _ _, .bool _ | .range _ _ _, .nil | .range _ _ _, .str _ | .range _ _ _, .obj _ _ | .range _ _ _, .ref _ _ | .range _ _ _, .float _ | .range _ _ _, .frange _ _ _ | .range _ _ _, .sym _ | .range _ _ _, .exc _ _ _
  | .sym _, .int _ | .sym _, .bool _ | .sym _, .nil | .sym _, .str _ | .sym _, .obj _ _ | .sym _, .ref _ _ | .sym _, .float _ | .sym _, .range _ _ _ | .sym _, .frange _ _ _ | .sym _, .exc _ _ _
  | .exc _ _ _, .int _ | .exc _ _ _, .bool _ | .exc _ _ _, .nil | .exc _ _ _, .str _ | .exc _ _ _, .obj _ _ | .exc _ _ _, .ref _ _ | .exc _ _ _, .float _ | .exc _ _ _, .range _ _ _ | .exc _ _ _, .frange _ _ _ | .exc _ _ _, .sym _
  | .frange _ _ _, .int _ | .frange _ _ _, .bool _ | .frange _ _ _, .nil | .frange _ _ _, .str _ | .frange _ _ _, .obj _ _ | .frange _ _ _, .ref _ _ | .frange _ _ _, .float _ | .frange _ _ _, .range _ _ _ | .frange _ _ _, .sym _ | .frange _ _ _, .exc _ _ _ => by
    simp [Value.beq]

theorem Value.beqFields_iff : ∀ fs gs : List (String × Value), Value.beqFields fs gs = true ↔ fs = gs
  | [], [] => by simp [Value.beqFields]
  | (x, v) :: fs, (y, w) :: gs => by simp [Value.beqFields, Value.beq_iff v w, Value.beqFields_iff fs gs]
  | [], _ :: _ | _ :: _, [] => by simp [Value.beqFields]
end

instance : DecidableEq Value := fun a b => decidable_of_iff _ (Value.beq_iff a b)

/-- オブジェクト（値オブジェクトかヒープへの参照）か（`puts`・式展開・`==` で、意味論の対象外になる場合を分けるのに使う）。 -/
def Value.isObj : Value → Bool
  | .obj _ _ => true
  | .ref _ _ => true
  -- 例外のオブジェクト（`==` は同一性とバックトレースを見るので対象外。`puts` と式展開はメッセージ）
  | .exc _ _ _ => true
  | _ => false

@[simp] theorem Value.isObj_int (n : Int) : (Value.int n).isObj = false := rfl
@[simp] theorem Value.isObj_bool (b : Bool) : (Value.bool b).isObj = false := rfl
@[simp] theorem Value.isObj_nil : Value.nil.isObj = false := rfl
@[simp] theorem Value.isObj_str (s : String) : (Value.str s).isObj = false := rfl
@[simp] theorem Value.isObj_obj (c : String) (fs : List (String × Value)) : (Value.obj c fs).isObj = true := rfl
@[simp] theorem Value.isObj_ref (c : String) (a : Nat) : (Value.ref c a).isObj = true := rfl
@[simp] theorem Value.isObj_float (f : Float.Model) : (Value.float f).isObj = false := rfl
@[simp] theorem Value.isObj_range (a b : Int) (x : Bool) : (Value.range a b x).isObj = false := rfl
@[simp] theorem Value.isObj_frange (a b : RangeEnd) (x : Bool) : (Value.frange a b x).isObj = false := rfl
@[simp] theorem Value.isObj_sym (s : String) : (Value.sym s).isObj = false := rfl
@[simp] theorem Value.isObj_exc (c m : String) (r : Value) : (Value.exc c m r).isObj = true := rfl

/-- 書き換えできる String（ヒープに置いた文字列。docs/decisions/2026-12-07-mutable-string.md）への参照か。
ヒープを読まない計算（`evalBinOp` など）は、この参照を中身の文字列と取り違えないよう意味論の対象外にする。 -/
def Value.isStrRef : Value → Bool
  | .ref c _ => c == "String"
  | .int _ | .bool _ | .nil | .str _ | .obj _ _ | .float _ | .range _ _ _ | .frange _ _ _ | .sym _ | .exc _ _ _ => false

@[simp] theorem Value.isStrRef_ref (c : String) (a : Nat) : (Value.ref c a).isStrRef = (c == "String") := rfl
@[simp] theorem Value.isStrRef_int (n : Int) : (Value.int n).isStrRef = false := rfl
@[simp] theorem Value.isStrRef_bool (b : Bool) : (Value.bool b).isStrRef = false := rfl
@[simp] theorem Value.isStrRef_nil : Value.nil.isStrRef = false := rfl
@[simp] theorem Value.isStrRef_str (s : String) : (Value.str s).isStrRef = false := rfl
@[simp] theorem Value.isStrRef_obj (c : String) (fs : List (String × Value)) : (Value.obj c fs).isStrRef = false := rfl
@[simp] theorem Value.isStrRef_float (f : Float.Model) : (Value.float f).isStrRef = false := rfl
@[simp] theorem Value.isStrRef_range (a b : Int) (x : Bool) : (Value.range a b x).isStrRef = false := rfl
@[simp] theorem Value.isStrRef_frange (a b : RangeEnd) (x : Bool) : (Value.frange a b x).isStrRef = false := rfl
@[simp] theorem Value.isStrRef_sym (s : String) : (Value.sym s).isStrRef = false := rfl
@[simp] theorem Value.isStrRef_exc (c m : String) (r : Value) : (Value.exc c m r).isStrRef = false := rfl

theorem Value.isStrRef_of_isObj {v : Value} (h : v.isObj = false) : v.isStrRef = false := by
  cases v <;> simp_all [Value.isObj]

/-- `puts` と式展開が使う文字列（Ruby の `to_s`）。 -/
def Value.toS : Value → String
  | .int n => toString n
  | .bool true => "true"
  | .bool false => "false"
  | .nil => ""
  | .str s => s
  -- 使われない（`puts` と式展開は、値オブジェクトを意味論の対象外にする）
  | .obj _ _ => ""
  | .ref _ _ => ""
  -- 往復できる最短の10進表記（`floatToS`）
  | .float f => floatToS f
  -- `1..5`・`1...5`（Range#to_s は両端の to_s を `..` か `...` でつなぐ）
  | .range a b x => toString a ++ (if x then "..." else "..") ++ toString b
  -- Float の Range も両端の to_s を `..` か `...` でつなぐ
  | .frange a b x => a.toS ++ (if x then "..." else "..") ++ b.toS
  -- `Symbol#to_s` は名前
  | .sym s => s
  -- `Exception#to_s` はメッセージ（使われない: `puts` と式展開は `objToS?` を使う）
  | .exc _ m _ => m

/-- `puts` が1行として出す文字列。Ruby の `puts` は、文字列が改行で終わっていれば改行を足さないので、
最後の改行を落としておく（`putsO` が行ごとに改行を足す）。 -/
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
  | .ref c _ => c
  | .float _ => "Float"
  | .range _ _ _ => "Range"
  | .frange _ _ _ => "Range"
  | .sym _ => "Symbol"
  | .exc c _ _ => c

/-- NoMethodError のメッセージの受け手（CRuby 4.0 の `undefined method 'f' for ...`）。nil・true・false はその値の名前、
ほかは `an instance of クラス名`。 -/
def Value.noMethodRecv : Value → String
  | .nil => "nil"
  | .bool true => "true"
  | .bool false => "false"
  | v => s!"an instance of {v.className}"

/-! ## クラスの継承関係（docs/decisions/2026-12-02-raise-rescue-defaults.md）

`is_a?` と `rescue` が使う。組み込みのクラスは、CRuby 4.0 の `ancestors` のうち意味論が扱うクラスとモジュールだけを並べる
（例外クラスは、意味論が起こすものと `raise` で書けるもの）。ユーザーが定義したクラス（継承なし）は `C, Object, Kernel, BasicObject`。 -/

/-- 組み込みの例外クラスと、そのすぐ上のクラス。 -/
def excParent : String → Option String
  | "Exception" => some "Object"
  | "StandardError" => some "Exception"
  | "RuntimeError" => some "StandardError"
  | "FrozenError" => some "RuntimeError"
  | "ArgumentError" => some "StandardError"
  -- `Integer#digits` の負の受け手（docs/decisions/2026-12-13-int-arrays.md）
  | "Math::DomainError" => some "StandardError"
  | "TypeError" => some "StandardError"
  | "ZeroDivisionError" => some "StandardError"
  | "NameError" => some "StandardError"
  | "NoMethodError" => some "NameError"
  | "IndexError" => some "StandardError"
  | "KeyError" => some "IndexError"
  | "StopIteration" => some "IndexError"
  | "RangeError" => some "StandardError"
  | "FloatDomainError" => some "RangeError"
  | "LocalJumpError" => some "StandardError"
  -- StringIO の `readline` など（docs/decisions/2026-12-17-stringio.md）
  | "IOError" => some "StandardError"
  | "EOFError" => some "IOError"
  -- Mutex・Queue（docs/decisions/2026-12-17-mutex-queue.md）
  | "ThreadError" => some "StandardError"
  | "ClosedQueueError" => some "StopIteration"
  -- 受け止める catch のない throw（docs/decisions/2026-12-18-catch-throw-method.md）
  | "UncaughtThrowError" => some "ArgumentError"
  -- 合わなかったパターンマッチ（docs/decisions/2026-12-18-pattern-matching.md）
  | "NoMatchingPatternError" => some "StandardError"
  | "NoMatchingPatternKeyError" => some "NoMatchingPatternError"
  -- エンコーディングの合わない文字列（docs/decisions/2026-12-19-byte-strings.md）
  | "EncodingError" => some "StandardError"
  | "Encoding::CompatibilityError" => some "EncodingError"
  | _ => none

/-- 組み込みの例外クラスの名前か（`raise C` と `rescue C` に書ける）。 -/
def isExcClass (c : String) : Bool := (excParent c).isSome

/-- 例外クラス `c` の祖先（`c` から `Exception` まで。例外クラスでなければ `[c]`）。深さは 5 段まで。 -/
def excChain : Nat → String → List String
  | 0, c => [c]
  | n + 1, c =>
    match excParent c with
    | some "Object" => [c]
    | some p => c :: excChain n p
    | none => [c]

/-- 組み込みのクラス（再オープンになるのでクラス名にさせない）。 -/
def reservedClassNames : List String :=
  ["Integer", "String", "NilClass", "TrueClass", "FalseClass", "Object", "BasicObject", "Kernel", "Comparable",
   "Numeric", "Float", "Symbol", "Array", "Hash", "Class", "Module", "Struct", "Proc", "Range", "Data", "Enumerator", "Set",
   "Rational", "Complex", "Time", "StringIO", "Mutex", "Queue", "Method"]

/-- `Object` から上（`Kernel` は `Object` に include されたモジュール）。 -/
def objectTail : List String := ["Object", "Kernel", "BasicObject"]

/-- クラス `c` のインスタンスの祖先（`ancestors`）。 -/
def classAncestors (c : String) : List String :=
  match c with
  | "Integer" => ["Integer", "Numeric", "Comparable"] ++ objectTail
  | "Float" => ["Float", "Numeric", "Comparable"] ++ objectTail
  | "String" => ["String", "Comparable"] ++ objectTail
  | "Symbol" => ["Symbol", "Comparable"] ++ objectTail
  | "Array" => ["Array", "Enumerable"] ++ objectTail
  | "Hash" => ["Hash", "Enumerable"] ++ objectTail
  | "Set" => ["Set", "Enumerable"] ++ objectTail
  | "StringIO" => ["StringIO", "Enumerable"] ++ objectTail
  | "Rational" => ["Rational", "Numeric", "Comparable"] ++ objectTail
  | "Complex" => ["Complex", "Numeric", "Comparable"] ++ objectTail
  | "Range" => ["Range", "Enumerable"] ++ objectTail
  | "Enumerator" => ["Enumerator", "Enumerable"] ++ objectTail
  | "Struct" => ["Struct", "Enumerable"] ++ objectTail
  -- Data のクラスのすぐ上
  | "Data" => ["Data"] ++ objectTail
  | c => if isExcClass c then excChain 5 c ++ objectTail else c :: objectTail

/-- `v.is_a?(c)`。 -/
def isAV (v : Value) (c : String) : Bool := (classAncestors v.className).contains c

/-- `is_a?` に書ける組み込みのクラスとモジュールの名前（`harness/ast.rb` がこれとプログラムで定義したクラスだけを読む）。 -/
def builtinClassNames : List String :=
  ["Integer", "Float", "String", "Symbol", "Array", "Hash", "Range", "Proc", "NilClass", "TrueClass", "FalseClass",
   "Numeric", "Comparable", "Enumerable", "Object", "Kernel", "BasicObject", "Struct", "Data", "Enumerator", "Set",
   "Rational", "Complex", "StringIO", "Method"]

/-- 評価の失敗。
- `exc`: Ruby の例外（クラス名とメッセージと、StopIteration の `result` の値。3つ目を足した。書かなければ nil）
- `outOfFuel`: fuel 切れ
- `outOfModel`: このモードの意味論ではプログラムの挙動を定めない（推測で埋めない）。
  例: Spinel は int64 を超える整数リテラルを Bignum にするが、この意味論は Bignum を持たない -/
inductive Error where
  | exc : String → String → (result : Value := .nil) → Error
  | outOfFuel : Error
  | outOfModel : String → Error
  /-- `next v` が、いちばん内側のブロック（か while）まで伝わっているところ（docs/decisions/2026-11-30-block-control.md）。
  spinelean の Ruby のプログラム（ブロックか while の外の `next` は Prism が構文エラーにする）では、外まで出てこない -/
  | next : Value → Error
  /-- `break v` が、いちばん内側のブロック（か while）まで伝わっているところ -/
  | brk : Value → Error
  /-- `yield` で呼ばれたブロックの `break v` が、ブロックを渡した呼び出し（`callBlockO`）まで伝わっているところ。
  `d` は、ブロックを渡した呼び出しの直前の `frames` の長さ（どの呼び出しで止まるかの印） -/
  | brkOut : Nat → Value → Error
  /-- `return v` が、いまのメソッドの呼び出し（`invokeO`）まで伝わっているところ（docs/decisions/2026-12-01-return.md）。
  while とブロックつきの組み込みメソッド（`each` など）の本体はそのまま通す。lambda の本体なら lambda の値になり、
  `yield` で呼ばれるブロックと proc の本体からは意味論の対象外にする。トップレベルの `return` は `harness/ast.rb` が読まない -/
  | ret : Value → Error
  /-- `yield` で呼ばれるブロックの `return v` が、そのブロックを渡した呼び出し（`callBlockO`）まで伝わっているところ（
  docs/decisions/2026-12-01-block-return.md）。`d` は `brkOut` と同じ印。`callBlockO` が `ret v` に戻し、ブロックを書いたメソッドから戻る -/
  | retOut : Nat → Value → Error
  /-- proc（lambda でない Proc）の本体の `break v` が伝わっているところ。`a` は Proc のヒープの番地。
  `&blk` を受け取るメソッドにブロックを書いた呼び出し（`homeO`）が、その番地のものなら値 v で終える。
  どこにも受け止められずにトップレベルまで来たら LocalJumpError（`topError`） -/
  | brkProc : Nat → Value → Error
  /-- proc の本体の `return v` が伝わっているところ。`a` は Proc のヒープの番地。
  `&blk` を受け取るメソッドにブロックを書いた呼び出し（`homeO`）が、その番地のものなら `ret v` に戻す（呼び出しを書いたメソッドから戻る）。
  受け止められずにトップレベルまで来たら意味論の対象外（`topError`） -/
  | retProc : Nat → Value → Error
  /-- proc の本体の `return v` が、その proc を作ったメソッド（か lambda）の呼び出しまで伝わっているところ（
  docs/decisions/2026-12-01-proc-return-home.md）。`k` は、作ったときに動いていた呼び出しの印（ヒープの `HeapObj.home` の番地）。
  印 `k` の呼び出し（`withHomeO`）が値 v で戻る。どこにも受け止められずにトップレベルまで来たら、作った呼び出しがもう終わっているので
  LocalJumpError（`topError`）。トップレベルで作った proc（印がない）の `return` は `retProc` のまま -/
  | retHome : Nat → Value → Error
  /-- `retry` が、それを書いた `rescue` の節を囲む `begin`（`rescueEx`）まで伝わっているところ（
  docs/decisions/2026-12-02-struct-retry.md）。spinelean の Ruby のプログラム（`harness/ast.rb` が `rescue` の節の中にだけ `retry` を作る）では、
  外まで出てこない -/
  | retry : Error
  deriving Repr, DecidableEq, Inhabited

def int64Min : Int := -9223372036854775808
def int64Max : Int := 9223372036854775807

def inInt64 (n : Int) : Bool := int64Min ≤ n && n ≤ int64Max

/-- `inInt64` と同じ（`int64Ok_eq`）。検査に使うのは、値に変数があるときにカーネルの計算がすぐ止まるように書いたこの形にする。
`inInt64` の引き算の比較は、変数があると 2^63 を1つずつ数えはじめる。 -/
def int64Ok : Int → Bool
  | .ofNat n => n.ble 9223372036854775807
  | .negSucc n => n.ble 9223372036854775807

@[simp] theorem int64Ok_eq (n : Int) : int64Ok n = inInt64 n := by
  have h1 : int64Min = -9223372036854775808 := rfl
  have h2 : int64Max = 9223372036854775807 := rfl
  rw [Bool.eq_iff_iff, inInt64, Bool.and_eq_true, decide_eq_true_iff, decide_eq_true_iff, h1, h2]
  cases n <;> rw [int64Ok, Nat.ble_eq] <;> try rw [Int.ofNat_eq_natCast]
  all_goals constructor <;> omega

/-- 演算の結果をモードに応じて検査する。Spinel は範囲外で `RangeError: integer overflow in <op>`。 -/
def IntMode.check (mode : IntMode) (opName : String) (n : Int) : Except Error Value :=
  if int64Ok n then .ok (.int n)
  else match mode with
    | .cruby => .ok (.int n)
    | .spinel => .error (.exc "RangeError" s!"integer overflow in {opName}")

@[simp] theorem check_cruby (op : String) (n : Int) : IntMode.cruby.check op n = .ok (.int n) := by
  rw [IntMode.check]; split <;> rfl

/-- 被演算子 `args` を見てから検査する（docs/decisions/2026-12-18-bignum.md）。int64 の外の被演算子（Bignum）を含む演算は、
Spinel も CRuby と同じく多倍長で計算するので検査しない。被演算子がすべて int64 に収まるときだけ `check` と同じ。
収まるときにモードを見ないのは、結果がモードによらないプログラムを1回の計算で確かめるため（`outputOk_all`）。 -/
def IntMode.checkArgs (mode : IntMode) (opName : String) (args : List Int) (n : Int) : Except Error Value :=
  if args.all int64Ok then mode.check opName n else .ok (.int n)

@[simp] theorem checkArgs_cruby (op : String) (args : List Int) (n : Int) :
    IntMode.cruby.checkArgs op args n = .ok (.int n) := by
  rw [IntMode.checkArgs]; split <;> simp

theorem checkArgs_spinel (op : String) (args : List Int) (n : Int) : IntMode.spinel.checkArgs op args n =
    if args.all inInt64 then IntMode.spinel.check op n else .ok (.int n) := by
  simp only [IntMode.checkArgs, show int64Ok = inInt64 from funext int64Ok_eq]

/-- `lo` から `hi` までの Integer の和（`hi < lo` なら 0）。 -/
def intRangeSum (lo hi : Int) : Int := if hi < lo then 0 else (hi - lo + 1) * (lo + hi) / 2

/-- Spinel が `Range#sum` で配列にできる要素の数の上限（これを超えると黙って 2^30 個に切り詰める。2026-12-01 に確認） -/
def spinelRangeSumMax : Int := 2 ^ 30

/-- `(a..b).sum(s)`（`x` なら `a...b`）。CRuby は閉じた式で計算する。Spinel モードは、要素の数が 2^30 以下で、
0 からの途中の和・`s` からの途中の和・結果がすべて int64 に収まるときだけ扱う（Spinel は範囲を配列にして 0 から足し、最後に `s` を足すので、
あふれ方が CRuby の左からの和と違う場合がある。あふれるときは意味論の対象外）。 -/
def rangeSumE (mode : IntMode) (a b : Int) (x : Bool) (s : Int) : Except Error Value :=
  let hi := if x then b - 1 else b
  let total := intRangeSum a hi
  match mode with
  | .cruby => .ok (.int (s + total))
  | .spinel =>
    let neg := if a < 0 then intRangeSum a (min hi (-1)) else 0
    if hi - a + 1 ≤ spinelRangeSumMax ∧ inInt64 neg ∧ inInt64 total ∧ inInt64 (s + neg) ∧ inInt64 (s + total) then
      .ok (.int (s + total))
    else .error (.outOfModel "Range#sum that overflows int64 or has more than 2**30 elements (Spinel mode)")

/-! ## count・min・max・sort（docs/decisions/2026-12-01-count-sort-inject.md） -/

/-- 要素がすべて Integer なら、その整数の並び。 -/
def intsOf? : List Value → Option (List Int)
  | [] => some []
  | .int n :: vs => (intsOf? vs).map (n :: ·)
  | _ :: _ => none

/-- Integer でない要素を含む配列の `min`・`max`・`sort`（`<=>` が要る。意味論に入れていない）。 -/
def minMaxNonInt (f : String) : Error := .outOfModel s!"Array#{f} of an array with a non-Integer element"

/-- 整数の配列の `min`（空なら nil）。 -/
def intsMin : List Int → Value
  | [] => .nil
  | n :: ns => .int (ns.foldl min n)

/-- 整数の配列の `max`（空なら nil）。 -/
def intsMax : List Int → Value
  | [] => .nil
  | n :: ns => .int (ns.foldl max n)

/-- 小さい順の並びに整数を入れる。 -/
def intInsert (x : Int) : List Int → List Int
  | [] => [x]
  | y :: ys => if x ≤ y then x :: y :: ys else y :: intInsert x ys

/-- 整数を小さい順に並べる（挿入ソート。Integer だけなので、CRuby の並べ方（安定でない）との違いは結果に現れない）。 -/
def intSort : List Int → List Int
  | [] => []
  | x :: xs => intInsert x (intSort xs)

/-! ### Integer と Float の混ざった配列の `min`・`max`・`sort`（docs/decisions/2026-12-03-enumerator-chunk.md）

CRuby の `ary_min`・`ary_max` は、要素がどれも Integer（Float）のあいだは速い道で、ほかの数が出てきたら `OPTIMIZED_CMP`（`<=>`）で
比べ続ける。どれも「前の結果より真に小さい（大きい）ときだけ入れ替える」ので、Integer と Float を正確に比べて（`cmpIntFloat`）
同じ手順で求める。等しい値どうし（`1` と `1.0`、`0.0` と `-0.0`）は前のものが残る（CRuby 4.0.4・Spinel で確かめた）。
NaN を含む配列は `<=>` が nil になる場合と速い道の比べ方が違うので意味論の対象外。
`sort` は CRuby の並べ方が安定でないので、値として区別できる等しい要素（`1` と `1.0`、`0.0` と `-0.0`）があれば意味論の対象外。 -/

/-- 数どうしの正確な比較。数でないか NaN を含めば none。 -/
def numOrd : Value → Value → Option Ordering
  | .int a, .int b => some (compare a b)
  | .int a, .float f => cmpIntFloat a f
  | .float f, .int b => (cmpIntFloat b f).map Ordering.swap
  | .float f, .float g => cmpFloat f g
  | _, _ => none

/-- 端の値。 -/
def RangeEnd.toValue : RangeEnd → Value
  | .int n => .int n
  | .float f => .float f
  | .nil => .nil
  | .str s => .str s

/-- Range どうしの `==`（CRuby の `range_eq`）: 両端を `==` で比べ（`1..2` と `1.0..2.0` は等しい）、端を含むかが同じか。
Range でない値とは等しくない。 -/
def rangeEqB : Value → Value → Bool
  | .frange a b x, .frange c d y => endEq a c && endEq b d && x == y
  | .frange a b x, .range c d y => endEq a (.int c) && endEq b (.int d) && x == y
  | .range a b x, .frange c d y => endEq (.int a) c && endEq (.int b) d && x == y
  | .range a b x, .range c d y => a == c && b == d && x == y
  | _, _ => false
where
  -- 端のない側どうしは `nil == nil` で等しい
  endEq (a b : RangeEnd) : Bool :=
    if a = .nil ∧ b = .nil then true
    -- String の端どうしは String#==
    else match a, b with
      | .str s, .str t => s == t
      | _, _ => numOrd a.toValue b.toValue == some .eq

/-- 左辺が Float の Range の二項演算（と、Integer の Range と Float の Range の組）。`==`・`!=` は `rangeEqB`。
`%` は Integer の Range と同じく、リテラルでなければ意味論の対象外。ほかは NoMethodError。 -/
def frangeBinOp (op : BinOp) (v w : Value) : Except Error Value :=
  match op with
  | .eq => .ok (.bool (rangeEqB v w))
  | .ne => .ok (.bool !(rangeEqB v w))
  | .mod => .error (.outOfModel "Range#% on a value that is not a Range literal (write step)")
  | _ => .error (.exc "NoMethodError" s!"undefined method '{op.name}' for an instance of Range")

/-- 要素がどれも数（NaN でない Integer か Float）か。 -/
def numsOk (xs : List Value) : Bool := xs.all (fun v => (numOrd v v).isSome)

/-- 数の配列の `min`（`lt = true`）・`max`: 真に小さい（大きい）ときだけ入れ替える。空なら nil。 -/
def numsPick (lt : Bool) : List Value → Value
  | [] => .nil
  | x :: xs => xs.foldl (fun m v => if numOrd v m = some (if lt then .lt else .gt) then v else m) x

/-- 数を小さい順の位置に入れる（挿入ソート）。 -/
def numInsert (x : Value) : List Value → List Value
  | [] => [x]
  | y :: ys => if numOrd y x = some .lt then y :: numInsert x ys else x :: y :: ys

def numSort : List Value → List Value
  | [] => []
  | x :: xs => numInsert x (numSort xs)

/-- 値として区別できる等しい数の組があるか（`sort` の並べ方が CRuby の手順に依存する）。 -/
def numsTie : List Value → Bool
  | [] => false
  | x :: xs => xs.any (fun y => numOrd x y = some .eq && !Value.beq x y) || numsTie xs

/-- 文字列の配列の要素（String でない要素があれば none）。 -/
def strsOf? : List Value → Option (List String)
  | [] => some []
  | .str s :: vs => (strsOf? vs).map (s :: ·)
  | _ :: _ => none

/-- キーと値の組を、キーが `lt` で小さい順になる位置に入れる（`sort_by`）。 -/
def keyInsert (lt : α → α → Bool) (p : α × Value) : List (α × Value) → List (α × Value)
  | [] => [p]
  | q :: qs => if lt q.1 p.1 then q :: keyInsert lt p qs else p :: q :: qs

/-- キーの小さい順に値を並べる（挿入ソート）。キーがどれも違うときだけ使うので、CRuby の並べ方（安定でない）との違いは結果に現れない。 -/
def keySort (lt : α → α → Bool) (ps : List (α × Value)) : List Value :=
  (ps.foldr (keyInsert lt) []).map (·.2)

/-- `sort_by` の並べ替え（docs/decisions/2026-12-02-enum-more.md）: キー `ks` の小さい順に値 `xs` を並べる。
要素が1つ以下なら CRuby はキーを比べない（どんなキーでもよい）。2つ以上なら、キーがどれも Integer かどれも String で、
どれも違うときだけを扱う（同じキーがあると、CRuby の並べ方が安定でないため結果が決まらない。ほかのキーは `<=>` を呼ぶ順が CRuby の
クイックソートの手順で決まるため）。 -/
def sortByKeys (ks xs : List Value) : Except Error (List Value) :=
  if xs.length ≤ 1 then .ok xs else
  match intsOf? ks, strsOf? ks with
  | some ns, _ =>
    if ns.eraseDups.length = ns.length then .ok (keySort (fun a b => decide (a < b)) (ns.zip xs))
    else .error (.outOfModel "sort_by with equal keys (CRuby's sort is not stable)")
  | none, some ss =>
    if ss.eraseDups.length = ss.length then .ok (keySort (fun a b => decide (a < b)) (ss.zip xs))
    else .error (.outOfModel "sort_by with equal keys (CRuby's sort is not stable)")
  | none, none => .error (.outOfModel "sort_by with keys other than Integers or Strings")

/-- `sort_by` が使う配列の内部のメソッドの名前（`%` を含むので Ruby からは呼べない）。 -/
def sortByName : String := "%sort_by"

/-- Range `a..b`（`x` なら `a...b`）の要素の数。 -/
def rangeSize (a b : Int) (x : Bool) : Int :=
  let hi := if x then b - 1 else b
  if hi < a then 0 else hi - a + 1

/-- `(a..b).count`。CRuby は要素の数を返す。Spinel モードで int64 に収まらなければ意味論の対象外。 -/
def rangeCountE (mode : IntMode) (a b : Int) (x : Bool) : Except Error Value :=
  if int64Ok (rangeSize a b x) then .ok (.int (rangeSize a b x))
  else match mode with
  | .cruby => .ok (.int (rangeSize a b x))
  | .spinel => .error (.outOfModel "Range#count that overflows int64 (Spinel mode)")

/-- `(a..b).min`・`(a..b).max`（空なら nil。`a...b` の `max` は `b - 1`）。 -/
def rangeMin (a b : Int) (x : Bool) : Value := if rangeSize a b x = 0 then .nil else .int a
def rangeMax (a b : Int) (x : Bool) : Value := if rangeSize a b x = 0 then .nil else .int (if x then b - 1 else b)

/-- 整数リテラル（翻訳したコードの `RubyM.lit` が使う。評価器の `eval` は `.ok (.int n)` と直接書く）。int64 の範囲外のリテラルは、
Spinel モードでも Bignum（多倍長の値）になる（docs/decisions/2026-12-18-bignum.md。それまでは Spinel モードの意味論の対象外だった）。
どちらのモードも同じ値だが、モードで場合分けしておく。モードが変数のときに Lean の型検査（kernel・whnf）がリテラルの先の
プログラムまで評価を進めて重くなるのを、ここで止めるため（場合分けをやめると Specs のいくつかの証明が時間切れになった）。 -/
def evalLit (mode : IntMode) (n : Int) : Except Error Value :=
  match mode with
  | .cruby => .ok (.int n)
  | .spinel => .ok (.int n)

/-- Integer 同士の二項演算。`/` と `%` は Ruby と同じく床除算（Lean の `Int.fdiv` / `Int.fmod`）。 -/
def intBinOp (mode : IntMode) (op : BinOp) (a b : Int) : Except Error Value :=
  match op with
  | .add => mode.checkArgs "+" [a, b] (a + b)
  | .sub => mode.checkArgs "-" [a, b] (a - b)
  | .mul => mode.checkArgs "*" [a, b] (a * b)
  | .div => if b = 0 then .error (.exc "ZeroDivisionError" "divided by 0") else mode.checkArgs "/" [a, b] (a.fdiv b)
  | .mod => if b = 0 then .error (.exc "ZeroDivisionError" "divided by 0") else mode.checkArgs "%" [a, b] (a.fmod b)
  | .lt => .ok (.bool (decide (a < b)))
  | .le => .ok (.bool (decide (a ≤ b)))
  | .gt => .ok (.bool (decide (a > b)))
  | .ge => .ok (.bool (decide (a ≥ b)))
  | .eq => .ok (.bool (decide (a = b)))
  | .ne => .ok (.bool (decide (a ≠ b)))

/-- 式展開と `Integer#to_s` 以外で文字列の値を作るときの検査。意味論が扱う文字列は ASCII（0〜127）だけ
（エンコーディングの差を避ける。docs/decisions/2026-11-30-string.md）。`harness/ast.rb` も ASCII でないリテラルを読まない。 -/
def isAscii (s : String) : Bool := s.toList.all (·.toNat < 128)

/-- 文字列リテラル。Lean の `String` はいつも正しい UTF-8 なので、どのリテラルもそのまま値になる
（正しくないバイト列のリテラルは `harness/ast.rb` が読まない。docs/decisions/2026-12-17-utf8-strings.md）。 -/
def evalStr (s : String) : Except Error Value := .ok (.str s)

/-! ## `format`・`String#%`（docs/decisions/2026-12-03-format-print.md） -/

/-- 整数の指示子に渡す値: Integer はそのまま、Float は 0 の方へ切り捨てる（int64 に収まらないものは意味論の対象外。
NaN・無限大は FloatDomainError）、nil は TypeError。文字列（CRuby は `Integer(s)` で読む）などは意味論の対象外。 -/
def fmtIntArg : Value → Except Error Int
  | .int n => .ok n
  | .float f =>
    match floatToIntWith .trunc f with
    | none => .error (.exc "FloatDomainError" (floatDomainMsg f))
    | some n => if inInt64 n then .ok n else .error (.outOfModel "format %d of a Float out of the int64 range")
  | .nil => .error (.exc "TypeError" "can't convert nil into Integer")
  | v => .error (.outOfModel s!"format %d of {v.className}")

/-- `%f` に渡す値: Float はそのまま、Integer は Float にする、nil は TypeError。ほかは意味論の対象外。 -/
def fmtFloatArg : Value → Except Error Float.Model
  | .float f => .ok f
  | .int n => .ok (intToFloat n)
  | .nil => .error (.exc "TypeError" "can't convert nil into Float")
  | v => .error (.outOfModel s!"format %f of {v.className}")

/-- 指示子1つで値を1つ出す。 -/
def fmtOne (sp : FmtSpec) (v : Value) : Except Error String :=
  if sp.conv = 's' then
    if v.isObj then .error (.outOfModel "format %s of an object") else .ok (fmtStr sp v.toS)
  else if sp.conv = 'f' then
    match fmtFloatArg v with
    | .ok f =>
      match fmtFixed sp f with
      | some s => .ok s
      | none => .error (.outOfModel "format %f of Infinity or NaN")
    | .error e => .error e
  else
    match fmtIntArg v with
    | .ok n =>
      match fmtInt sp n with
      | some s => .ok s
      | none => .error (.outOfModel "format %x/%o/%b of a negative number without a sign flag")
    | .error e => .error e

/-- 読んだ書式に、引数を左から1つずつ当てはめる。足りなければ ArgumentError、余った引数は使わない（CRuby は `$DEBUG` のときだけ例外）。 -/
def fmtPieces : List FmtPiece → List Value → Except Error String
  | [], _ => .ok ""
  | .lit s :: ps, vs => (fmtPieces ps vs).map (s ++ ·)
  | .spec _ :: _, [] => .error (.exc "ArgumentError" "too few arguments")
  | .spec sp :: ps, v :: vs =>
    match fmtOne sp v with
    | .ok s => (fmtPieces ps vs).map (s ++ ·)
    | .error e => .error e

/-- `format(fmt, *args)`（`fmt % [args]` も）。書式の文字列に意味論の外の指示子があれば対象外。 -/
def formatE (fmt : String) (vs : List Value) : Except Error Value :=
  match parseFmt fmt with
  | .ok ps => (fmtPieces ps vs).map .str
  | .error msg => .error (.outOfModel s!"format: {msg}")

/-- 文字の並びを辞書順で比べる（String の比較と Range のためにここに置く。String#<=>。UTF-8 のバイトの順は文字の番号の順と同じなので、
CRuby のバイトの辞書順と同じ）。 -/
def charsCmp : List Char → List Char → Int
  | [], [] => 0
  | [], _ :: _ => -1
  | _ :: _, [] => 1
  | a :: as, b :: bs => if a.toNat < b.toNat then -1 else if b.toNat < a.toNat then 1 else charsCmp as bs

/-- 文字列の辞書順の比べ方: `t` が `s` より前なら true。意味論の文字列は ASCII だけなので、文字の番号の辞書順は
CRuby の `rb_str_cmp`（バイトの辞書順）と同じ。 -/
def strBefore (t s : String) : Bool := decide (charsCmp t.toList s.toList < 0)

/-- `rb_cmperr` の相手の書き方（`cmpReprE` の値の版）: fixnum の範囲の Integer・Float・Symbol・nil・true・false は `inspect`、
ほかはクラスの名前。 -/
def cmpRepr : Value → String
  | .int n => if -(2 ^ 62) ≤ n ∧ n < 2 ^ 62 then toString n else "Integer"
  | .float f => Value.toS (.float f)
  | .sym s => ":" ++ s
  | .nil => "nil"
  | .bool b => toString b
  | v => v.className

/-- 書き換えできる String を、ヒープを読まない計算に渡したとき。 -/
def strRefPure (what : String) : Error :=
  .outOfModel s!"a mutable String (made with +\"\", String.new or dup) given to {what}, which does not read the heap"

/-- 片方が文字列の値で、もう片方が書き換えできる String の参照か。ヒープを読まない `==` では中身を比べられない組。 -/
@[simp] def strValRef : Value → Value → Bool
  | .str _, .ref c _ | .ref c _, .str _ => decide (c = "String")
  -- 数と、`x.hash` の値（`hashValue`。どの数かは決めない）
  | .int _, .obj c _ | .obj c _, .int _ | .float _, .obj c _ | .obj c _, .float _ => decide (c = "Integer")
  | _, _ => false

/-- `strValRef` の組の `==`・`!=` を対象外にする理由。 -/
def strValErr (what : String) : Value → Value → Error
  | .obj _ _, _ | _, .obj _ _ => .outOfModel "comparing the value of a method hash with a number"
  | _, _ => strRefPure what

/-- 数の計算の相手 `w` が数でないときの TypeError。`x.hash` の値（`hashValue`）は数なので意味論の対象外。 -/
@[simp] def coerceErr (w : Value) (cls : String) : Error :=
  match w with
  | .obj "Integer" _ => .outOfModel "arithmetic on the value of a method hash"
  | _ => .exc "TypeError" s!"{cmpRepr w} can't be coerced into {cls}"

/-- 左辺が String の二項演算（`==` / `!=` は `evalBinOp` が先に扱う）。
`+` は連結、右辺が String でなければ TypeError。String にない `-` と `/` は NoMethodError。
`*`（右辺が Integer）は足した。比較 `< <= > >=`（Comparable。docs/decisions/2026-12-08-str-sym-compare.md）は右辺が String なら
辞書順（`strBefore`）、右辺がオブジェクトでない String 以外の値なら `<=>` が nil なので ArgumentError。右辺がオブジェクトの比較
（CRuby は相手の `<=>` を呼ぶ）と、`*` の右辺が Integer でないものは意味論の対象外。 -/
def strBinOp (op : BinOp) (a : String) (w : Value) : Except Error Value :=
  match op, w with
  | .add, .str b => .ok (.str (a ++ b))
  | .add, .ref "String" _ => .error (strRefPure "String#+")
  | .add, .nil => .error (.exc "TypeError" "no implicit conversion of nil into String")
  -- true・false は名前で書く（`convert_type_with_id` の `special_const_p`。クラスの名前ではない）
  | .add, .bool b => .error (.exc "TypeError" s!"no implicit conversion of {b} into String")
  | .add, w => .error (.exc "TypeError" s!"no implicit conversion of {w.className} into String")
  | .sub, _ | .div, _ => .error (.exc "NoMethodError" s!"undefined method '{op.name}' for an instance of String")
  -- `s * n`（n 回つなぐ。負なら ArgumentError。結果が 2^30 文字を超えるものは、CRuby が長さの上限で
  -- ArgumentError にしうるので意味論の対象外）
  | .mul, .int n =>
    if n < 0 then .error (.exc "ArgumentError" "negative argument")
    else if a.length * n.toNat > 2 ^ 30 then .error (.outOfModel "String#* with a result longer than 2^30 characters")
    else .ok (.str (String.join (List.replicate n.toNat a)))
  -- `fmt % v`（`v` が配列なら要素を引数にする。配列はヒープにあり、ここでは読めないので意味論の対象外。
  -- 配列のリテラルを右辺に書いた形は `harness/ast.rb` が `format` と同じ形に読む）
  | .mod, w => if w.isObj then .error (.outOfModel "String#% with an object argument") else formatE a [w]
  | .lt, .str b => .ok (.bool (strBefore a b))
  | .le, .str b => .ok (.bool !(strBefore b a))
  | .gt, .str b => .ok (.bool (strBefore b a))
  | .ge, .str b => .ok (.bool !(strBefore a b))
  | .lt, w | .le, w | .gt, w | .ge, w =>
    if w.isObj then .error (.outOfModel s!"String#{op.name} with an object argument (CRuby calls the other's <=>)")
    else .error (.exc "ArgumentError" s!"comparison of String with {cmpRepr w} failed")
  | _, _ => .error (.outOfModel s!"String#{op.name} is not in the semantics")

/-- `hash` の中で Integer を直に返した値と、`hash` の値から計算した値の印（docs/decisions/2026-12-24-value-object-keys.md）。 -/
def rawHashTag : Value := .ref "%hint" 0
def mixHashTag (n : Nat) : Value := .ref "%hmix" n

/-- `hash` の値の形に、形が違っても同じ数になりうるもの（直に返した Integer・計算した値）があるか。 -/
def hashOpaque (f : List Value) : Bool :=
  f.any (fun v => match v with
    | .ref c _ => c == "%hint" || c == "%hmix"
    | _ => false)

/-- 両辺がオブジェクトの `==`。ヒープの参照同士は同一性（番地）で比べる（`BasicObject#==`）。
ただし配列同士は `Array#==` が要素を比べるので、番地が違えば意味論の対象外（同じ番地なら true）。
値オブジェクトを含む組は前と同じく対象外。 -/
def objEq : Value → Value → Except Error Bool
  | .ref c a, .ref d b =>
    if c = "Array" ∧ d = "Array" ∧ a ≠ b then .error (.outOfModel "== between different arrays compares elements, which the semantics does not model")
    else if c = "Hash" ∧ d = "Hash" ∧ a ≠ b then .error (.outOfModel "== between different hashes compares entries, which the semantics does not model")
    else .ok (decide (a = b))
  -- `Exception#==`（CRuby 4.0.4 の `exc_equal`）: クラスが違えば false、同じクラスならメッセージと backtrace を比べる。
  -- backtrace は意味論にないので、メッセージが違うときだけ決まる（docs/decisions/2026-12-13-exception-methods.md）
  | .exc c m _, .exc d n _ =>
    if c = d ∧ m = n then .error (.outOfModel "Exception#== between exceptions of the same class and message compares backtraces")
    -- UncaughtThrowError はタグを入れる前の書式（どれも `uncaught throw %p`）をメッセージとして比べる
    else if c = d ∧ c = "UncaughtThrowError" then .error (.outOfModel "UncaughtThrowError#== compares the message format, not the message")
    else .ok false
  | .exc _ _ _, _ => .ok false
  -- クラスは名前ごとに1つのオブジェクトで、ほかの値とは等しくない（docs/decisions/2026-12-22-class-values.md）
  | .obj "Class" fs, w => .ok (decide (.obj "Class" fs = w))
  | _, .obj "Class" _ => .ok false
  -- Encoding は名前ごとに1つのオブジェクト（docs/decisions/2026-12-15-string-unpack.md）
  | .obj "Encoding" fs, .obj "Encoding" gs => .ok (decide (fs = gs))
  -- `x.hash` の値（`hashValue`）。同じ形なら同じ数、違う形なら違う数（ぶつからないとする）。計算した値で形が違うものは決めない
  | .obj "Integer" fs, .obj "Integer" gs =>
    if fs = gs then .ok true
    else if hashOpaque (fs.map (·.2)) || hashOpaque (gs.map (·.2)) then .error (.outOfModel "== between computed hash values")
    else .ok false
  | _, _ => .error (.outOfModel "== between objects compares identity, which the semantics does not model")

/-! ## Float が絡む二項演算（docs/decisions/2026-11-30-float.md） -/

/-- Float が絡む比較の結果。Integer と Float は、Integer を double に変換せずに正確に比べる（CRuby の
`rb_integer_float_cmp` と同じ。Spinel も同じことを 2026-11-30 に確認）。数でない値とは比べられない（外側の `none`）。
内側の `none` は NaN を含む比較。 -/
def cmpNum : Value → Value → Option (Option Ordering)
  | .float a, .float b => some (cmpFloat a b)
  | .int n, .float b => some (cmpIntFloat n b)
  | .float a, .int n => some ((cmpIntFloat n a).map Ordering.swap)
  | _, _ => none

/-- 四則演算のために Float にする（Integer は round-to-nearest-even で変換。C の `(double)` と CRuby の `big2dbl` と同じ）。 -/
def Value.toFloat? : Value → Option Float.Model
  | .float a => some a
  | .int n => some (intToFloat n)
  | _ => none

/-- Rational の分子と分母。 -/
def ratParts? : Value → Option (Int × Int)
  | .obj "Rational" fs =>
    match fs.lookup "@n", fs.lookup "@d" with
    | some (.int n), some (.int d) => some (n, d)
    | _, _ => none
  | _ => none

/-- Rational の `to_f`（`n.fdiv(d)`）。 -/
def ratToFloatE (n d : Int) : Except Error Float.Model :=
  if 2 ^ 53 < n.natAbs ∨ 2 ^ 53 < d.natAbs then .error (.outOfModel "Rational#to_f of a numerator or denominator larger than 2**53")
  else .ok (intToFloat n / intToFloat d)

/-- 引数を `coerce` で揃える数の値オブジェクト（Rational・Complex）か。 -/
def isNumObj : Value → Bool
  | .obj c _ => c = "Rational" ∨ c = "Complex"
  | _ => false

/-- Float の四則演算・`%` の、Integer・Float でない引数 w（docs/decisions/2026-12-23-cruby-mismatches.md）。CRuby の Float は Rational の
引数を `coerce` で `w.to_f` にしてから計算する。Complex は結果が Complex になるので意味論の対象外。ほかの値は TypeError。
二項演算子の `x % w` は `binopD` が Rational の本体に渡すのでここに来ない。来るのは `x.modulo(w)`・`x.fdiv(w)` などのメソッド。 -/
def floatArgE (cls : String) (w : Value) : Except Error Float.Model :=
  if isNumObj w then
    match ratParts? w with
    | some (n, d) => ratToFloatE n d
    | none => .error (.outOfModel s!"{cls} arithmetic with a Complex argument")
  else .error (coerceErr w cls)

/-- 既約で分母が正の Rational `n/d` の値オブジェクト（d ≠ 0）。 -/
def ratValue (n d : Int) : Value :=
  let g : Int := if d < 0 then -(Int.gcd n d : Int) else Int.gcd n d
  .obj "Rational" [("@d", .int (d / g)), ("@n", .int (n / g))]

/-- `n.modulo(w)` の、Integer・Float でない引数 w。CRuby は Rational の w に `Rational(n, 1) % w`（床除算の余り）を返す。Spinel は Rational を
int64 の組で持つので、Spinel モードでは n・分子・分母のどれかが 2^31 以上なら意味論の対象外。Complex は意味論の対象外、ほかの値は
TypeError。 -/
def intModObjE (mode : IntMode) (n : Int) (w : Value) : Except Error Value :=
  if isNumObj w then
    match ratParts? w with
    | some (rn, rd) =>
      if rn = 0 then .error (.exc "ZeroDivisionError" "divided by 0")
      else if mode = .spinel ∧ (2 ^ 31 ≤ n.natAbs ∨ 2 ^ 31 ≤ rn.natAbs ∨ 2 ^ 31 ≤ rd.natAbs) then
        .error (.outOfModel "a Rational or Complex part this large in Spinel mode")
      else .ok (ratValue ((n * rd).fmod rn) rd)
    | none => .error (.outOfModel "Integer arithmetic with a Complex argument")
  else .error (coerceErr w "Integer")

/-- 左辺が Float か、左辺が Integer で右辺が Float の二項演算。
- `+ - * /`: 両辺を Float にして IEEE の演算（0 で割っても例外にならず、Infinity か NaN）。右辺が数でなければ TypeError
- `< <= > >=`: 正確な比較（NaN を含めば false）。右辺が数でなければ ArgumentError
- `==` / `!=`: 正確な比較（NaN は自分とも等しくない。`0.0 == -0.0`）。数でない値とは等しくない
- `%`: CRuby の `flodivmod` と同じ（`floatMod`。符号の合わせ方だけ Spinel モードでは Spinel に合わせる）。右辺が 0 なら ZeroDivisionError、数でなければ TypeError -/
def floatBinOp (mode : IntMode) (op : BinOp) (v w : Value) : Except Error Value :=
  match op with
  | .eq => .ok (.bool (match cmpNum v w with | some o => ordEq o | none => false))
  | .ne => .ok (.bool (match cmpNum v w with | some o => !ordEq o | none => true))
  | .lt | .le | .gt | .ge =>
    match cmpNum v w with
    | some o =>
      .ok (.bool (match op with | .lt => ordLt o | .le => ordLe o | .gt => ordGt o | _ => ordGe o))
    | none => .error (.exc "ArgumentError" s!"comparison of {v.className} with {cmpRepr w} failed")
  | .add | .sub | .mul | .div =>
    match v.toFloat?, w.toFloat? with
    | some a, some b =>
      .ok (.float (match op with | .add => a + b | .sub => a - b | .mul => a * b | _ => a / b))
    | some a, none => (floatArgE v.className w).map fun b =>
      .float (match op with | .add => a + b | .sub => a - b | .mul => a * b | _ => a / b)
    | _, _ => .error (coerceErr w v.className)
  | .mod =>
    match v.toFloat?, w.toFloat? with
    | some a, some b =>
      match floatMod (decide (mode = .cruby)) a b with
      | some r => .ok (.float r)
      | none => .error (.exc "ZeroDivisionError" "divided by 0")
    | some a, none => (floatArgE v.className w).bind fun b =>
      match floatMod (decide (mode = .cruby)) a b with
      | some r => .ok (.float r)
      | none => .error (.exc "ZeroDivisionError" "divided by 0")
    | _, _ => .error (coerceErr w v.className)


/-- 二項演算。`==` / `!=` はどの値の組でも定義される（両辺が値オブジェクトなら意味論の対象外）。
それ以外は左辺が Integer でないと NoMethodError。 -/
def evalBinOp (mode : IntMode) (op : BinOp) : Value → Value → Except Error Value
  | .int a, .int b => intBinOp mode op a b
  | .float a, w => floatBinOp mode op (.float a) w
  | .int a, .float b => floatBinOp mode op (.int a) (.float b)
  -- 左辺が Float の Range か、Integer の Range と Float の Range の組（`frangeBinOp`）
  | .frange a b x, w => frangeBinOp op (.frange a b x) w
  | .range a b x, .frange c d y => frangeBinOp op (.range a b x) (.frange c d y)
  | v, w =>
    match op with
    | .eq => if v.isObj && w.isObj then (objEq v w).map .bool
      else if strValRef v w then .error (strValErr "==" v w) else .ok (.bool (decide (v = w)))
    | .ne => if v.isObj && w.isObj then (objEq v w).map (fun b => .bool !b)
      else if strValRef v w then .error (strValErr "!=" v w) else .ok (.bool (decide (v ≠ w)))
    | _ =>
      match v with
      | .str a => strBinOp op a w
      -- 書き換えできる String は `binopO` が中身を読んでから渡す。ここまで来たもの（右辺が数などの `s * 3`）は対象外
      | .ref "String" _ => .error (strRefPure op.name)
      -- 配列は `+`・`-`・`*` などを持つが、意味論に入れていない
      | .ref "Array" _ => .error (.outOfModel s!"Array#{op.name} is not in the semantics")
      -- Hash は `<`・`<=` など（部分集合の比較）を持つが、意味論に入れていない
      | .ref "Hash" _ => .error (.outOfModel s!"Hash#{op.name} is not in the semantics")
      -- Symbol の `<`・`<=` など（Comparable。`sym_cmp` は名前の `rb_str_cmp`）: 相手が Symbol なら名前の辞書順、ほかは
      -- `<=>` が nil なので ArgumentError（docs/decisions/2026-12-08-str-sym-compare.md）。`+` などは持たない（NoMethodError）
      | .sym a =>
        match op, w with
        | .lt, .sym b => .ok (.bool (strBefore a b))
        | .le, .sym b => .ok (.bool !(strBefore b a))
        | .gt, .sym b => .ok (.bool (strBefore b a))
        | .ge, .sym b => .ok (.bool !(strBefore a b))
        | .lt, _ | .le, _ | .gt, _ | .ge, _ => .error (.exc "ArgumentError" s!"comparison of Symbol with {cmpRepr w} failed")
        | _, _ => .error (.exc "NoMethodError" s!"undefined method '{op.name}' for an instance of Symbol")
      | .int _ =>
        match op with
        | .lt | .le | .gt | .ge =>
          .error (.exc "ArgumentError" s!"comparison of Integer with {cmpRepr w} failed")
        | _ => .error (coerceErr w "Integer")
      -- Range#% は `step` と同じ ArithmeticSequence を返す（`harness/ast.rb` は左辺が Range のリテラルなら `%range_mod` に読む）。
      -- 二項演算はヒープを持たずに評価するので、左辺が変数などの `r % s` は意味論の対象外にする
      | .range _ _ _ =>
        match op with
        | .mod => .error (.outOfModel "Range#% on a value that is not a Range literal (write step)")
        | _ => .error (.exc "NoMethodError" s!"undefined method '{op.name}' for an instance of Range")
      -- クラスの `<`・`<=` など（継承の比較）は意味論に入れていない
      | .obj "Class" _ => .error (.outOfModel s!"Class#{op.name} is not in the semantics")
      -- Enumerator の `+`（Enumerator::Chain）は意味論に入れていない
      | .ref "Enumerator" _ => .error (.outOfModel s!"Enumerator#{op.name} is not in the semantics")
      | _ => .error (.exc "NoMethodError" s!"undefined method '{op.name}' for {v.noMethodRecv}")

/-! ## sum（docs/decisions/2026-12-01-map-select-sum.md）

`sum` は初期値（なければ 0）に要素を左から順に `+` で足す。Spinel も1つずつ足して、途中であふれたら RangeError（2026-12-01 に確認）。
Integer 以外の要素や初期値は意味論の対象外だった（Float は CRuby も Spinel も Kahan-Babuska の補正つきで足すので `+` の繰り返しと違う）。
Float を補正つきで足せるようにした（下の `kbSum`）。 -/

/-- Integer と Float 以外を `sum` で足すとき。 -/
def sumNonInt : Error := .outOfModel "sum of a value other than Integer and Float"

/-! ### Float の sum（docs/decisions/2026-12-01-each-with-index.md）

CRuby の `rb_ary_sum`（Array）と `sum_iter_Kahan_Babuska`（Enumerable）は、最初の Float から先を Kahan-Babuska の補正つきで足す。
`f` が途中の和、`c` が補正。最後に `f + c` を返す。Spinel も同じ式で足す（2026-12-01 に確認）。 -/

/-- Kahan-Babuska の1歩（`x` は足す値を double にしたもの）。NaN と無限大は補正をせず、CRuby と同じ順に場合を分ける:
`f` が NaN ならそのまま、`x` が NaN なら NaN、`x` が無限大なら（`f` が逆の符号の無限大なら NaN、そうでなければ）`x`、
`f` が無限大ならそのまま。そうでなければ `t = f + x` とし、絶対値の大きい方から落ちた分を `c` に足す。 -/
def kbStep (f c x : Float.Model) : Float.Model × Float.Model :=
  if f.isNaN then (f, c)
  else if x.isNaN then (x, c)
  else if x.isInf then
    match f.unpack, x.unpack with
    | .infinity sf, .infinity sx => (if sf = sx then x else Float.Model.nan, c)
    | _, _ => (x, c)
  else if f.isInf then (f, c)
  else
    let t := f + x
    if Float.Model.abs x ≤ Float.Model.abs f then (t, c + ((f - t) + x)) else (t, c + ((x - t) + f))

/-- 補正つきで足していく。Integer は double にする（C の `(double)` と `rb_big2dbl`。`intToFloat`）。
Integer と Float 以外の値が来たら none（CRuby は補正を捨てて `+` を呼ぶ。意味論の対象外）。 -/
def kbLoop (f c : Float.Model) : List Value → Option (Float.Model × Float.Model)
  | [] => some (f, c)
  | x :: xs =>
    match x with
    | .float y => let r := kbStep f c y; kbLoop r.1 r.2 xs
    | .int n => let r := kbStep f c (intToFloat n); kbLoop r.1 r.2 xs
    | _ => none

/-- `sum` の、数でないものが出てきた後の足し算（`rb_ary_sum` の `init_is_a_value`。`acc = acc + x` を繰り返す）。
オブジェクト（`+` がメソッドの呼び出しになる）は意味論の対象外。 -/
def sumRest (mode : IntMode) : Value → List Value → Except Error Value
  | v, [] => .ok v
  | v, x :: xs =>
    if v.isObj || x.isObj then .error sumNonInt
    else match evalBinOp mode .add v x with
      | .ok w => sumRest mode w xs
      | .error e => .error e

/-- `kbLoop` の途中で Integer と Float 以外の値が来たとき: 補正を捨てて、そこから先は `+` で足す（`rb_ary_sum` の `not_float`）。 -/
def kbRest (mode : IntMode) (f c : Float.Model) : List Value → Except Error Value
  | [] => .error sumNonInt
  | x :: xs =>
    match x with
    | .float y => let r := kbStep f c y; kbRest mode r.1 r.2 xs
    | .int n => let r := kbStep f c (intToFloat n); kbRest mode r.1 r.2 xs
    | _ => sumRest mode (.float f) (x :: xs)

/-- 途中の和 `f`（補正 0.0）から、残りを補正つきで足した値。 -/
def kbSum (mode : IntMode) (f : Float.Model) (xs : List Value) : Except Error Value :=
  match kbLoop f posZero xs with
  | some r => .ok (.float (r.1 + r.2))
  | none => kbRest mode f posZero xs

/-- `sum` の足し算: `acc` に `xs` を左から順に足す（Spinel モードは途中であふれたら RangeError）。
Integer の途中の和に Float が来たら、そこから先は Kahan-Babuska の補正つきで足す（`kbSum`）。
初期値が Float の場合はここでは扱わない（Array と Enumerable で違う。`sumArrInit`・`sumEnumInit`）。 -/
def sumInts (mode : IntMode) : Value → List Value → Except Error Value
  | .int acc, [] => .ok (.int acc)
  | .int acc, .int x :: xs =>
    match mode.checkArgs "+" [acc, x] (acc + x) with
    | .ok v => sumInts mode v xs
    | .error e => .error e
  | .int acc, .float x :: xs => kbSum mode (intToFloat acc) (.float x :: xs)
  | .float _, _ => .error sumNonInt
  | v, xs => sumRest mode v xs

/-- 初期値が Float の `+` の繰り返し（CRuby の `Array#sum(0.0)` は補正をしない。`rb_ary_sum` の `init_is_a_value`）。 -/
def plainFloatSum (mode : IntMode) : Float.Model → List Value → Except Error Value
  | f, [] => .ok (.float f)
  | f, .float y :: xs => plainFloatSum mode (f + y) xs
  | f, .int n :: xs => plainFloatSum mode (f + intToFloat n) xs
  | f, v :: xs => sumRest mode (.float f) (v :: xs)

/-- `Array#sum(init)`。初期値が Float なら、CRuby は補正せずに `+` で足す。Spinel は補正つきで足す（2026-12-01 に確認。
`reports/2026-12-01-array-sum-float-init.md`）ので、Spinel モードでは意味論の対象外。 -/
def sumArrInit (mode : IntMode) (init : Value) (xs : List Value) : Except Error Value :=
  match init with
  | .float f =>
    match mode with
    | .cruby => plainFloatSum mode f xs
    | .spinel =>
      -- 補正のある足し方と結果が同じなら、Spinel も同じ値
      match plainFloatSum mode f xs, kbSum mode f xs with
      | .ok a, .ok b =>
        if a = b then .ok a
        else .error (.outOfModel "Array#sum with a Float initial value (Spinel compensates, CRuby does not)")
      | .error e, _ => .error e
      | _, .error e => .error e
  | _ => sumInts mode init xs

/-- Enumerable の `sum(init)`（Range・Hash のブロックつき）。初期値が Float なら、CRuby も Spinel も最初から補正つきで足す。 -/
def sumEnumInit (mode : IntMode) (init : Value) (xs : List Value) : Except Error Value :=
  match init with
  | .float f => kbSum mode f xs
  | _ => sumInts mode init xs

def evalNeg (mode : IntMode) : Value → Except Error Value
  | .int a => mode.checkArgs "-@" [a] (-a)
  | .float a => .ok (.float (-a))
  -- String#-@（2026-12-05）: 凍結して重複をなくした同じ内容の文字列。意味論の文字列は書き換えのない値なので、そのまま返す
  | .str s => .ok (.str s)
  | .ref "String" _ => .error (strRefPure "-@")
  | v => .error (.exc "NoMethodError" s!"undefined method '-@' for {v.noMethodRecv}")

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

/-- Float を Integer にする（`to_i`・`floor`・`ceil`・`round`）。NaN と無限大は FloatDomainError。
結果が int64 に収まらないとき、CRuby は多倍長の整数を返し、Spinel は `RangeError: float out of Integer range`
（2026-11-30 に実機で確認）。 -/
def floatToInt (mode : IntMode) (r : FloatRound) (f : Float.Model) : Except Error Value :=
  match floatToIntWith r f with
  | none => .error (.exc "FloatDomainError" (floatDomainMsg f))
  | some n =>
    match mode with
    | .cruby => .ok (.int n)
    | .spinel => if inInt64 n then .ok (.int n) else .error (.exc "RangeError" "float out of Integer range")

/-- `Float#round(nd)`（docs/decisions/2026-11-30-float-mod-round.md）。CRuby の `flo_round` と同じ（`floatRoundDigits`）。
- `nd` が C の `int` に収まらないとき: CRuby は RangeError、Spinel は桁数を読み違えるので対象外
- `nd = 0`: 引数なしの `round`
- `nd < 0`: `to_i` してから Integer として丸める。Spinel は倍精度の割り算と掛け算で計算する（2^53 を超えると CRuby と違う値になる）
  ので、Spinel モードでは対象外
- `nd > 0`: 0 でない値から `-0.0` になる場合（`-0.001.round(2)`）は CRuby・Spinel（3e1072e301）とも `-0.0`
  （2026.10.25 の Spinel は `nd` がリテラルのとき `0.0` にしていた）。
  `nd ≥ 15` で CRuby が有理数で計算する場合（`usesRationalRound`）、Spinel は10進の文字列に直して丸める別の計算
  （`sp_prec_decimal_round`）で、CRuby と違う値になることがある（reports/ に下書き）ので、Spinel モードでは対象外 -/
def floatRoundN (mode : IntMode) (f : Float.Model) (nd : Int) : Except Error Value :=
  if ¬(-2147483648 ≤ nd ∧ nd < 2147483648) then .error (.outOfModel "Float#round with digits outside C int")
  else if isZero f then .ok (if 0 < nd then .float f else .int 0)
  else if nd = 0 then floatToInt mode .round f
  else if nd < 0 then
    match mode with
    | .spinel => .error (.outOfModel "Float#round with negative digits (Spinel rounds in double arithmetic)")
    | .cruby =>
      match floatToIntWith .trunc f with
      | none => .error (.exc "FloatDomainError" (floatDomainMsg f))
      | some n => .ok (.int (intRoundPow10 n (-nd).toNat))
  else
    let r := floatRoundDigits f nd
    match mode with
    | .spinel =>
      if usesRationalRound f nd then
        .error (.outOfModel "Float#round with 15 or more digits (Spinel rounds by decimal conversion, not by Rational)")
      else .ok (.float r)
    | .cruby => .ok (.float r)

/-- `Float#floor(nd)` / `Float#ceil(nd)`（docs/decisions/2026-12-01-fuzz-proc-float-floor.md）。
CRuby の `rb_float_floor` / `rb_float_ceil` と同じ（`floatFloorCeilDigits`）。
- `nd` が C の `int` に収まらないとき: 対象外（`round(nd)` と同じ）
- 値が 0: `nd > 0` なら値そのもの（`-0.0` を保つ）、それ以外は Integer の 0
- `nd = 0`: 引数なしの `floor` / `ceil`
- `nd < 0`: floor / ceil で Integer にしてから、Integer として `10^(-nd)` の倍数に切り捨て / 切り上げる（正確な整数の計算）。
  Spinel は倍精度の `floor(x / 10^k) * 10^k` で計算する（2^53 を超えると CRuby と違う）ので、Spinel モードでは対象外。
  `-nd > 400` も対象外（どの有限の倍精度の値より `10^400` が大きく、CRuby の `10 ** k` の計算に頼る桁数は読んでいない）
- `nd > 0`: Float。Spinel も同じ式（`sp_float_prec_op`）で、`round(nd)` と違って `-0.0` を `0.0` に直さない -/
def floatFloorCeilN (mode : IntMode) (ceil : Bool) (f : Float.Model) (nd : Int) : Except Error Value :=
  let r : FloatRound := if ceil then .ceil else .floor
  if ¬(-2147483648 ≤ nd ∧ nd < 2147483648) then .error (.outOfModel "Float#floor/ceil with digits outside C int")
  else if isZero f then .ok (if 0 < nd then .float f else .int 0)
  else if nd = 0 then floatToInt mode r f
  else if nd < 0 then
    match mode with
    | .spinel => .error (.outOfModel "Float#floor/ceil with negative digits (Spinel computes in double arithmetic)")
    | .cruby =>
      if nd < -400 then .error (.outOfModel "Float#floor/ceil with more than 400 negative digits")
      else
        match floatToIntWith r f with
        | none => .error (.exc "FloatDomainError" (floatDomainMsg f))
        | some n => .ok (.int (if ceil then intCeilPow10 n (-nd).toNat else intFloorPow10 n (-nd).toNat))
  else
    match floatFloorCeilDigits ceil f nd with
    | none => .error (.outOfModel "Float#floor/ceil with 23 or more digits (10^n is not exact)")
    | some x => .ok (.float x)

/-- 丸め方 `r` で Integer `n` を `10^k` の倍数にする（正確な整数の計算。`trunc` は 0 の方向、`round` はちょうど半分なら 0 から遠い方）。 -/
def intRoundTo (r : FloatRound) (n : Int) (k : Nat) : Int :=
  match r with
  | .floor => intFloorPow10 n k
  | .ceil => intCeilPow10 n k
  | .round => intRoundPow10 n k
  | .trunc => if 0 ≤ n then intFloorPow10 n k else intCeilPow10 n k

/-- `Integer#floor(nd)`・`ceil(nd)`・`round(nd)`・`truncate(nd)`（docs/decisions/2026-12-01-block-return.md）。
- `nd` が C の `int` に収まらないとき: 対象外（CRuby は RangeError、Spinel はそのまま計算する）
- `nd ≥ 0`: 値そのもの
- `nd < 0`: `10^(-nd)` の倍数に丸める。CRuby モードは正確な整数（Bignum になりうる）。`-nd > 400` は対象外（Float のものと同じ線引き）。
  Spinel モードは `-nd ≤ 18` で結果が int64 に収まるときだけ（2026-12-01 に確かめた。`-nd ≥ 19` で Spinel は 0 を返し、
  結果が int64 を超えるとき例外にならず違う値を返すので、どちらも対象外。`reports/2026-12-01-int-round-digits-overflow.md`） -/
def intRoundN (mode : IntMode) (r : FloatRound) (n nd : Int) : Except Error Value :=
  if ¬(-2147483648 ≤ nd ∧ nd < 2147483648) then .error (.outOfModel "Integer#floor/ceil/round/truncate with digits outside C int")
  else if 0 ≤ nd then .ok (.int n)
  else if nd < -400 then .error (.outOfModel "Integer#floor/ceil/round/truncate with more than 400 negative digits")
  else
    let x := intRoundTo r n (-nd).toNat
    match mode with
    | .cruby => .ok (.int x)
    | .spinel =>
      if -18 ≤ nd ∧ inInt64 x = true then .ok (.int x)
      else .error (.outOfModel "Integer#floor/ceil/round/truncate whose result or 10^digits leaves int64 (Spinel returns a different value)")

/-- `String#[]` に Integer を1つ渡した形。負の添字は後ろから数え、範囲外なら nil。 -/
def strIndex (s : String) (i : Int) : Value :=
  let cs := s.toList
  let j : Int := if i < 0 then i + cs.length else i
  if 0 ≤ j ∧ j < cs.length then .str (String.singleton (cs.getD j.toNat 'a')) else .nil

/-! ## Range（docs/decisions/2026-12-01-range-until.md） -/

/-- 端の少なくとも一方が Float の Range を作る。CRuby の `range_init` は、両端が Fixnum でなければ `lo <=> hi` を呼び、
nil なら ArgumentError「bad value for range」にする（数どうしで nil になるのは NaN を含むとき）。 -/
def mkFRange (lo hi : RangeEnd) (excl : Bool) : Except Error Value :=
  if (numOrd lo.toValue hi.toValue).isSome then .ok (.frange lo hi excl)
  else .error (.exc "ArgumentError" "bad value for range")

/-- `lo..hi`（`excl` なら `lo...hi`）を作る。両端が Integer なら `range`、Integer か Float で少なくとも一方が Float なら
`frange`。端の一方が nil（`1..`・`..5`）なら端のない Range。ほかの端（`nil..nil`・`"a".."z"` など）は
Ruby では作れても意味論の対象外。 -/
def evalRange (excl : Bool) : Value → Value → Except Error Value
  | .int a, .int b => .ok (.range a b excl)
  | .int a, .float b => mkFRange (.int a) (.float b) excl
  | .float a, .int b => mkFRange (.float a) (.int b) excl
  | .float a, .float b => mkFRange (.float a) (.float b) excl
  -- 終わりのない `1..`（`1..nil`）と始まりのない `..5`。CRuby の `range_init` は端の一方が nil なら比べない
  | .int a, .nil => .ok (.frange (.int a) .nil excl)
  | .float a, .nil => .ok (.frange (.float a) .nil excl)
  | .nil, .int b => .ok (.frange .nil (.int b) excl)
  | .nil, .float b => .ok (.frange .nil (.float b) excl)
  -- String の Range（CRuby の `range_init` は `"a" <=> "e"` を比べ、String どうしはいつも比べられる）。String と数の組は
  -- `<=>` が nil なので ArgumentError
  | .str a, .str b => .ok (.frange (.str a) (.str b) excl)
  | .str a, .nil => .ok (.frange (.str a) .nil excl)
  | .nil, .str b => .ok (.frange .nil (.str b) excl)
  | .str _, .int _ | .str _, .float _ | .int _, .str _ | .float _, .str _ => .error (.exc "ArgumentError" "bad value for range")
  | _, _ => .error (.outOfModel "a range whose ends are not both Integer or Float or String (or one of them nil)")

/-- `Range#cover?`（`include?`・`member?`・`===` も Integer の Range では同じ）。Integer と Float は正確に比べる
（`lo <=> v` と `v <=> hi`。NaN は false）。数でない値は `<=>` が nil なので false（2026-12-01 に CRuby と Spinel で確認）。
ユーザー定義のクラスのオブジェクトは `coerce` を定義できるので意味論の対象外。 -/
def rangeCover (lo hi : Int) (excl : Bool) : Value → Except Error Bool
  | .int n => .ok (decide (lo ≤ n) && (if excl then decide (n < hi) else decide (n ≤ hi)))
  | .float f => .ok (ordLe (cmpIntFloat lo f) && (if excl then ordGt (cmpIntFloat hi f) else ordGe (cmpIntFloat hi f)))
  -- Float の Range を要素として比べると `<=>` が nil なので false（`include?`・`member?`・`===`。`cover?` に Range を
  -- 渡す形は `rangeCoverArg` が先に `coverRangeR` で扱う）
  -- Array・Hash は `<=>`・`coerce`・`to_str` を書き換えられないので、比べると nil で false（パターンマッチの `1..5 === v`。
  -- docs/decisions/2026-12-18-pattern-matching.md）
  | .ref "Array" _ | .ref "Hash" _ => .ok false
  | v => if v.isObj then .error (.outOfModel "Range#cover? with an object") else .ok false

/-- `(lo..hi).cover?(c..d)`（`excl`・`y` は `...` か）: `c..d` が空でなく、`c` が範囲に入り、終わりが範囲に収まる（CRuby の
`r_cover_range_p` を Integer の範囲で写したもの。終わりを含む範囲に終わりを含まない `c...d` を比べるときは、最大の要素 `d - 1` で比べる）。 -/
def rangeCoverRange (lo hi : Int) (excl : Bool) (c d : Int) (y : Bool) : Bool :=
  !(decide (d < c) || (y && decide (c = d))) && (decide (lo ≤ c) && (if excl then decide (c < hi) else decide (c ≤ hi))) &&
    (if excl == y then decide (d ≤ hi) else if excl then decide (d < hi) else decide (d - 1 ≤ hi))

/-! ### Float の Range（docs/decisions/2026-12-05-float-range.md） -/

/-- String の Range の `cover?`・`===`（CRuby の `r_cover_p`。docs/decisions/2026-12-06-string-range.md）: 端と `<=>` で比べる（端のない側は比べない）。String でない値は
`<=>` が nil なので false。オブジェクトは CRuby が相手の `<=>` を呼ぶので意味論の対象外。 -/
def srangeCover (lo hi : RangeEnd) (x : Bool) : Value → Except Error Bool
  | .str t =>
    let le (a b : List Char) := charsCmp a b ≤ 0
    .ok ((match lo with | .str a => le a.toList t.toList | _ => true) &&
      (match hi with | .str b => if x then charsCmp t.toList b.toList < 0 else le t.toList b.toList | _ => true))
  -- Array・Hash は `<=>`・`coerce`・`to_str` を書き換えられないので、比べると nil で false（パターンマッチの `1..5 === v`。
  -- docs/decisions/2026-12-18-pattern-matching.md）
  | .ref "Array" _ | .ref "Hash" _ => .ok false
  | .obj _ _ | .ref _ _ => .error (.outOfModel "String Range#cover? with an object")
  | .range _ _ _ | .frange _ _ _ => .error (.outOfModel "String Range#cover? with a Range")
  | _ => .ok false

/-- `Range#cover?`（`include?`・`member?`・`===` も同じ）: `lo <=> v` が 0 以下で、`v <=> hi` が 0 未満（端を含めば 0 以下）。
Integer と Float は正確に比べる。数でない値・NaN・Range は `<=>` が nil なので false。オブジェクトは意味論の対象外。 -/
def frangeCover (lo hi : RangeEnd) (excl : Bool) (v : Value) : Except Error Bool :=
  -- String の Range は `srangeCover`
  if lo.isStr || hi.isStr then srangeCover lo hi excl v else frangeCoverN lo hi excl v
where
  /-- 端が数か nil の Range -/
  frangeCoverN (lo hi : RangeEnd) (excl : Bool) : Value → Except Error Bool
  -- Range を要素として比べると `<=>` が nil なので false（`cover?` に Range を渡す形は `frangeSend` の `coverRangeR`）
  | .range _ _ _ | .frange _ _ _ => .ok false
  -- Array・Hash は `<=>`・`coerce`・`to_str` を書き換えられないので、比べると nil で false（パターンマッチの `1..5 === v`。
  -- docs/decisions/2026-12-18-pattern-matching.md）
  | .ref "Array" _ | .ref "Hash" _ => .ok false
  | v => if v.isObj then .error (.outOfModel "Range#cover? with an object")
    -- 端のない側は比べない（CRuby の `r_cover_p` は `NIL_P(beg) || r_less(beg, val) <= 0`。終わりも同じ）
    else .ok ((lo.isNil || ordLe (numOrd lo.toValue v)) &&
      (hi.isNil || (if excl then ordLt (numOrd v hi.toValue) else ordLe (numOrd v hi.toValue))))

/-- `Range#min`（引数・ブロックなし。CRuby の `range_min`）: `lo > hi` か、端を含まずに `lo = hi` なら nil、ほかは `lo`。 -/
def frangeMin (lo hi : RangeEnd) (excl : Bool) : Value :=
  match numOrd lo.toValue hi.toValue with
  | some .gt => .nil
  | some .eq => if excl then .nil else lo.toValue
  | _ => lo.toValue

/-- `Range#max`（引数・ブロックなし。CRuby の `range_max`）: `lo > hi` なら nil。端を含まないとき、終わりが Integer でなければ
TypeError、`lo = hi` なら nil、始まりが Integer でなければ TypeError（Float の Range では、始まりが Integer で終わりが Integer の
ものはないので、ここで終わる）。端を含めば `hi`。 -/
def frangeMax (lo hi : RangeEnd) (excl : Bool) : Except Error Value :=
  -- 終わりのない Range は RangeError（`range_max` の最初の検査）。始まりのない Range は `numOrd` が none になる
  if hi = .nil then .error (.exc "RangeError" "cannot get the maximum of endless range")
  else match numOrd lo.toValue hi.toValue with
  | some .gt => .ok .nil
  | o =>
    if !excl then .ok hi.toValue
    else match hi with
      | .int n =>
        if o = some .eq then .ok .nil
        else match lo with
          | .float _ => .error (.exc "TypeError" "cannot exclude end value with non Integer begin value")
          -- 始まりのない Range（`...3`）も `n - 1`（CRuby の `range_max` は始まりが nil なら比べずに進む）
          | _ => .ok (.int (n - 1))
      | _ => .error (.exc "TypeError" "cannot exclude non Integer end value")

/-! ### `cover?` に Range を渡す形（docs/decisions/2026-12-05-float-range-more.md） -/

/-- CRuby の `r_less(a, b)`: `a <=> b` の符号。nil なら `INT_MAX`（`.gt` と同じに扱う）。 -/
def rLess (a b : RangeEnd) : Ordering := (numOrd a.toValue b.toValue).getD .gt

/-- `Range#max`（引数・ブロックなし）を TypeError を nil に読み替えて呼んだ値（CRuby の `r_cover_range_p` の
`rb_rescue2(r_call_max, val, 0, Qnil, rb_eTypeError, 0)`）。両端が Integer なら `rangeMax`、ほかは `frangeMax`。 -/
def rangeEndsMax : RangeEnd → RangeEnd → Bool → Value
  | .int c, .int d, y => rangeMax c d y
  | c, d, y => match frangeMax c d y with
    | .ok v => v
    | .error _ => .nil

/-- `(lo..hi).cover?(c..d)`（`excl`・`y` は `...` か。端は Integer か Float）。CRuby の `r_cover_range_p` をそのまま写した:
`c..d` が空なら false、`c` が範囲に入らなければ false。終わりどうしを `r_less(hi, d)` で比べ、端を含むかが同じなら 0 以上、
受け手だけが含まないなら正、受け手が含み `c...d` が含まないときは、0 以上なら true、そうでなければ `(c...d).max`
（TypeError なら false）と比べる。両端が Integer の場合は `rangeCoverRange` と同じ値になる（`coverRangeR_int`）。 -/
def coverRangeR (lo hi : RangeEnd) (excl : Bool) (c d : RangeEnd) (y : Bool) : Bool :=
  let empty := if y then rLess c d != .lt else rLess c d == .gt
  let inBeg := rLess lo c != .gt && (if excl then rLess c hi == .lt else rLess c hi != .gt)
  let cmpEnd := rLess hi d
  !empty && inBeg &&
    (if excl == y then cmpEnd != .lt
     else if excl then cmpEnd == .gt
     else if cmpEnd != .lt then true
     else match rangeEndsMax c d y with
       | .nil => false
       | m => (numOrd hi.toValue m).getD .gt != .lt)

/-- Integer の Range の `cover?(v)`: Integer の Range を渡せば `rangeCoverRange`、Float の Range を渡せば `coverRangeR`、
ほかは要素として比べる（`rangeCover`）。 -/
def rangeCoverArg (a b : Int) (x : Bool) : Value → Except Error Value
  | .range c d y => .ok (.bool (rangeCoverRange a b x c d y))
  | .frange c d y => .ok (.bool (coverRangeR (.int a) (.int b) x c d y))
  | v => (rangeCover a b x v).map .bool

/-- Integer の Range がブロックつきで繰り返す組み込みのメソッド（`blockSendO` の Range の場合）。 -/
def rangeIterBlockNames : List String :=
  ["each", "map", "select", "filter", "reject", "sum", "count", "inject", "reduce", "each_with_index", "each_with_object"]

/-- Integer の Range がブロックなしで繰り返す組み込みのメソッド（`evalSend` の `sum`・`count` と、CRuby で `size` も）。 -/
def rangeIterPlainNames : List String := ["sum", "count", "size"]

/-- Float の Range を繰り返そうとしたときの例外。CRuby の `range_each`（`size` は `range_size`）は始まりが Float なら TypeError
「can't iterate from Float」（始まりのない Range は「can't iterate from NilClass」）。始まりが Integer の Range（`1..2.5`・
`1..`）は Integer を渡して繰り返せる（ブロックつきの `each` と Enumerable の本体、ブロックなしの `sum`・`count`・
`size` と `first(n)` を入れた）。`last(n)` は`rangeLastM`（`to_a` の `last(n)`）。 -/
def frangeIterErr (lo : RangeEnd) (f : String) : Error :=
  match lo with
  | .float _ => .exc "TypeError" "can't iterate from Float"
  | .nil => .exc "TypeError" "can't iterate from NilClass"
  | .int _ => .outOfModel s!"Range#{f} on a Range from an Integer to a Float or nil"
  | .str _ => .outOfModel s!"Range#{f} on a String Range"

/-! ### 始まりが Integer で終わりが Float か nil の Range のブロックなしの `sum`・`count`・`size`（
docs/decisions/2026-12-05-endless-range.md） -/

/-- `(a..f).sum(s)`（`f` は Float。CRuby の `enum_sum` は終わりが Integer でないので `each` で足す）: 渡す Integer は `a` から、
`f` 以下（端を含まなければ `f` 未満）の最大の Integer までなので、その Integer の Range の和（`rangeSumE`）と同じ。
`f` が -Infinity なら空で `s`。+Infinity か終わりのない Range は終わらないので意味論の対象外。 -/
def frangeSumE (mode : IntMode) (lo hi : RangeEnd) (x : Bool) (s : Int) : Except Error Value :=
  match lo, hi with
  | .int a, .float f =>
    match floatToIntWith (if x then .ceil else .floor) f with
    | some k => rangeSumE mode a (if x then k - 1 else k) false s
    | none => if Float.Model.lt f posZero then .ok (.int s) else .error (.outOfModel "Range#sum on a Range that never ends")
  | .int a, .int b => rangeSumE mode a b x s
  | .int _, .nil => .error (.outOfModel "Range#sum on a Range that never ends")
  | _, _ => .error (frangeIterErr lo "sum")

/-- 始まりが Integer で終わりが Float の Range の `size`（CRuby 4.0.4 の `range_size` → `ruby_num_interval_step_size` →
`ruby_float_step_size(a.to_f, f, 1.0, excl)`。倍精度で数えるので、とても大きい端では `each` が渡す数と違いうる）。
無限大なら Float の Infinity（3e1072e301 の Spinel も同じ。2026.10.25 は int64 の端の Integer にしていた。
`reports/2026-12-05-range-size-infinity.md`）。有限の値は、Spinel モードでは int64 に収まるものだけ。 -/
def frangeSizeF (mode : IntMode) (a : Int) (f : Float.Model) (x : Bool) : Except Error Value :=
  let n := floatStepSize (intToFloat a) f floatOne x
  if n.isInf then .ok (.float n)
  else match floatToIntWith .trunc n with
    | some k => match mode with
      | .cruby => .ok (.int k)
      | .spinel => if inInt64 k then .ok (.int k) else .error (.outOfModel "Range#size or #count that leaves int64 (Spinel mode)")
    | none => .error (.outOfModel "Range#size of NaN")

/-- `size`（CRuby 4.0.4 の `range_size`）: 始まりが Integer なら、終わりが数なら `frangeSizeF`、nil なら Infinity。始まりが Float か
nil なら TypeError（繰り返せない）。 -/
def frangeSizeE (mode : IntMode) (lo hi : RangeEnd) (x : Bool) : Except Error Value :=
  match lo, hi with
  | .int a, .float f => frangeSizeF mode a f x
  | .int a, .int b => rangeCountE mode a b x
  | .int _, .nil => .ok (.float Float.Model.inf)
  | _, _ => .error (frangeIterErr lo "size")

/-- `count`（引数・ブロックなし。CRuby 4.0.4 の `range_count`）: 端の一方が nil なら Infinity、始まりが Integer なら `size`、
ほかは Enumerable#count（`each` で TypeError）。 -/
def frangeCountE (mode : IntMode) (lo hi : RangeEnd) (x : Bool) : Except Error Value :=
  if lo = .nil ∨ hi = .nil then .ok (.float Float.Model.inf)
  else match lo with
    | .int _ => frangeSizeE mode lo hi x
    | _ => .error (frangeIterErr lo "count")

/-! ## 値の inspect（Hash の表示のために入れ、`inspect` メソッドにも使う。docs/decisions/2026-12-01-each-with-index.md） -/

/-- `String#inspect` の1文字（ASCII だけ。CRuby の `rb_str_inspect`）。`"` と `\` は `\` を前に置き、`#` は次が `$`・`@`・`{` なら
`\#` にする。名前のある制御文字は `\n` などに、ほかの制御文字（0x00〜0x1f と 0x7f）は `\u00XX` にする
（UTF-8 の文字列の場合。US-ASCII の文字列は `\xXX` になるが、意味論の文字列で制御文字を含みうるのは UTF-8 のリテラル由来だけ）。
ASCII でない文字は、CRuby ではロケールで変わる。意味論は UTF-8 のロケール（`Encoding.default_external` が UTF-8）を写し、
表示できる文字（`ucPrintable`）はそのまま、ほかは `ucEscape` にする（docs/decisions/2026-12-18-utf8-case-inspect.md）。 -/
def inspectChar? (c : Char) (nxt : Option Char) : Option String :=
  let n := c.toNat
  if c = '"' then some "\\\""
  else if c = '\\' then some "\\\\"
  else if c = '#' then
    if nxt = some '$' ∨ nxt = some '@' ∨ nxt = some '{' then some "\\#" else some "#"
  else if n = 10 then some "\\n"
  else if n = 13 then some "\\r"
  else if n = 9 then some "\\t"
  else if n = 12 then some "\\f"
  else if n = 11 then some "\\v"
  else if n = 8 then some "\\b"
  else if n = 7 then some "\\a"
  else if n = 27 then some "\\e"
  else if n < 32 ∨ n = 127 then some ("\\u00" ++ String.singleton (hexDigitU (n / 16)) ++ String.singleton (hexDigitU (n % 16)))
  else if n < 127 then some (String.singleton c)
  -- docs/decisions/2026-12-18-utf8-case-inspect.md: ASCII でない文字は、UTF-8 のロケールで表示できる文字ならそのまま、
  -- ほかは `\uXXXX`・`\u{XXXXX}`
  else some (if ucPrintable c then String.singleton c else ucEscape c)

/-- 文字の並びの `inspect`（引用符の内側）。 -/
def inspectChars? : List Char → Option String
  | [] => some ""
  | c :: cs => do
    let a ← inspectChar? c cs.head?
    let b ← inspectChars? cs
    pure (a ++ b)

/-- `String#inspect`。 -/
def strInspect? (s : String) : Option String := (inspectChars? s.toList).map (fun t => "\"" ++ t ++ "\"")

/-- `String#dump` の1文字（CRuby 4.0.4 の `rb_str_dump`。docs/decisions/2026-12-13-string-misc.md）。ASCII の文字は、名前のない
制御文字（0x00〜0x1f と 0x7f）が `\xXX` になるほかは `inspect` と同じ。ASCII でない文字はいつも `\u` にする（`ucEscape`）。 -/
def dumpChar (c : Char) (nxt : Option Char) : String :=
  if 128 ≤ c.toNat then ucEscape c else
  match inspectChar? c nxt with
  | some t => if t.startsWith "\\u00" then "\\x" ++ (t.drop 4).toString else t
  | none => String.singleton c

/-- `String#dump`: 引用符で囲み、各文字を `dumpChar` にしたもの。 -/
def strDump (s : String) : String :=
  let rec go : List Char → String
    | [] => ""
    | c :: cs => dumpChar c cs.head? ++ go cs
  "\"" ++ go s.toList ++ "\""

/-- Range の端の `inspect`（String は `"a"`。nil の端は空）。 -/
def RangeEnd.inspect? : RangeEnd → Option String
  | .str s => strInspect? s
  | e => some e.toS

/-! ## Symbol（docs/decisions/2026-12-02-symbol-const-masgn.md） -/

/-- 識別子の文字の並び: 英字か `_` で始まり、英数字と `_` が続く。ASCII でない文字は、CRuby と同じく英字と同じに扱う
（表示できるかどうかは見ない。`:"\u0085"` の `inspect` もそのまま書く。docs/decisions/2026-12-18-utf8-case-inspect.md）。 -/
def symIdent : List Char → Bool
  | c :: r => (c.isAlpha || c == '_' || 128 ≤ c.toNat) && r.all (fun c => c.isAlphanum || c == '_' || 128 ≤ c.toNat)
  | [] => false

/-- `inspect` が `:name` と引用符なしになる Symbol の名前: 識別子と、その後に `?`・`!`・`=` を1つまで。
これ以外の名前（`:"a b"`・`:+` など）の表示は意味論の対象外にする。 -/
def symSimple (s : String) : Bool :=
  let cs := s.toList
  match cs.getLast? with
  | some '?' | some '!' | some '=' => symIdent cs.dropLast
  | _ => symIdent cs

/-- `Symbol#inspect`。 -/
def symInspect? (s : String) : Option String := if symSimple s then some (":" ++ s) else none

/-! ## 正規表現の値（docs/decisions/2026-12-13-regexp.md）

Regexp と MatchData は値オブジェクト（`.obj`）で持つ。どちらも作ったあと変わらず、同一性を見る操作（`equal?` など）は
意味論の対象外なので、ヒープに置かない。照合そのものは `RegexOps.lean`。
- Regexp: `.obj "Regexp" [("@source", 中身), ("@options", オプションの数)]`
- MatchData: `.obj "MatchData" [("@regexp", Regexp), ("@string", 対象の文字列), ("@caps", 組の位置)]`。組の位置は
  `.obj "%caps" [("", 始まり..終わり または nil), …]`（0番が全体） -/

/-- Regexp の値。 -/
def regexpVal (src : String) (o : Int) : Value := .obj "Regexp" [("@source", .str src), ("@options", .int o)]

/-- Regexp の値の中身とオプション。 -/
def regexpOf? : Value → Option (String × Int)
  | .obj "Regexp" [("@source", .str src), ("@options", .int o)] => some (src, o)
  | _ => none

/-- Regexp の値を照合できる形に読む（読めない書き方は none）。 -/
def reProgOf? (v : Value) : Option ReProg := (regexpOf? v).bind (fun (src, o) => reCompile src o)

/-- 組の位置の値。 -/
def capsVal (caps : ReCaps) : Value :=
  .obj "%caps" (caps.map (fun c => ("", match c with
    | some (b, e) => .range (b : Int) (e : Int) false
    | none => .nil)))

/-- MatchData の値。 -/
def mdVal (re : Value) (s : String) (caps : ReCaps) : Value :=
  .obj "MatchData" [("@regexp", re), ("@string", .str s), ("@caps", capsVal caps)]

/-- MatchData の値の Regexp・対象の文字列・組の位置。 -/
def mdOf? : Value → Option (Value × String × ReCaps)
  | .obj "MatchData" [("@regexp", re), ("@string", .str s), ("@caps", .obj "%caps" fs)] =>
    (fs.mapM (fun (p : String × Value) => match p.2 with
      | .range b e _ => some (some (b.toNat, e.toNat))
      | .nil => some none
      | _ => none)).map (fun caps => (re, s, caps))
  | _ => none

/-- Regexp の `inspect`・`to_s` に出す中身: `\` の後ろの1文字はそのまま、ほかの `/` は `\/`（CRuby の `rb_reg_expr_str`）。 -/
def reShowSrc : List Char → List Char
  | '\\' :: c :: r => '\\' :: c :: reShowSrc r
  | '/' :: r => '\\' :: '/' :: reShowSrc r
  | c :: r => c :: reShowSrc r
  | [] => []

/-- `Regexp#inspect`（`/中身/` の後ろに m・i・x の順でオプション。CRuby の `rb_reg_desc`）。 -/
def regexpInspect (src : String) (o : Int) : String :=
  "/" ++ String.ofList (reShowSrc src.toList) ++ "/" ++ (if reOptHas o 4 then "m" else "") ++
    (if reOptHas o 1 then "i" else "") ++ (if reOptHas o 2 then "x" else "")

/-- `Regexp#to_s` が中身の頭から読むオプション（m・i・x）。`(?` の後ろの `imx` で付け、`-` の後ろの `imx` で外す。 -/
abbrev ReShowOpts := Bool × Bool × Bool

/-- オプションの文字 c を v にする（`imx` でない文字はそのまま）。 -/
def reShowSet (v : Bool) (o : ReShowOpts) (c : Char) : ReShowOpts :=
  if c == 'm' then (v, o.2.1, o.2.2) else if c == 'i' then (o.1, v, o.2.2) else if c == 'x' then (o.1, o.2.1, v) else o

/-- `Regexp#to_s` の中身の頭を外す（CRuby の `rb_reg_str_with_term`）。中身が4文字以上で `(?` で始まるあいだ、
`(?imx-imx)` を外してオプションに入れて続け、`(?imx-imx:…)` で終わりが `)` なら、内側がそのオプションで読めるときだけ
内側にする。ほかの形（`(?=…)` など）や読めない内側は `none`（CRuby は中身とオプションを最初のものに戻す）。 -/
def reShowStrip : Nat → ReShowOpts → List Char → Option (ReShowOpts × List Char)
  | 0, o, cs => some (o, cs)
  | fuel + 1, o, cs =>
    match cs with
    | '(' :: '?' :: r =>
      if cs.length < 4 then some (o, cs)
      else
        let isFlag (c : Char) := c == 'm' || c == 'i' || c == 'x'
        let on := r.takeWhile isFlag
        let o := on.foldl (reShowSet true) o
        let r := r.drop on.length
        let (o, r) := match r with
          | '-' :: r' =>
            if 1 < r.length then
              let off := r'.takeWhile isFlag
              (off.foldl (reShowSet false) o, r'.drop off.length)
            else (o, r)
          | _ => (o, r)
        match r with
        | ')' :: rest => reShowStrip fuel o rest
        | ':' :: rest =>
          if rest.getLast? = some ')' ∧ (reParse (String.ofList rest.dropLast) o.2.2).isSome then some (o, rest.dropLast)
          else none
        | _ => none
    | _ => some (o, cs)

/-- `Regexp#to_s`（`(?mi-x:中身)` の形。CRuby の `rb_reg_to_s`）。中身の頭の `(?imx-imx)` と、全体を囲む `(?imx-imx:…)` を
オプションに入れて外す（`reShowStrip`）。 -/
def regexpToS (src : String) (o : Int) : String :=
  let cs := src.toList
  let o0 : ReShowOpts := (reOptHas o 4, reOptHas o 1, reOptHas o 2)
  let (opts, body) := (reShowStrip cs.length o0 cs).getD (o0, cs)
  let (m, i, x) := opts
  let on := (if m then "m" else "") ++ (if i then "i" else "") ++ (if x then "x" else "")
  let off := (if m then "" else "m") ++ (if i then "" else "i") ++ (if x then "" else "x")
  "(?" ++ on ++ (if off.isEmpty then "" else "-" ++ off) ++ ":" ++ String.ofList (reShowSrc body) ++ ")"

/-- 組 g の文字列の値（当たっていなければ nil）。 -/
def mdGroup (s : String) (caps : ReCaps) (g : Nat) : Value :=
  match capStr s.toList caps g with
  | some cs => .str (String.ofList cs)
  | none => .nil

/-- Regexp の組の名前（名前つきの組がなければ空）。 -/
def reNamesOf (re : Value) : List String := ((reProgOf? re).map (·.names)).getD []

/-- `MatchData#inspect`（`#<MatchData "全体" 1:"組1" 2:nil>`。名前つきの組なら番号の代わりに名前）。 -/
def mdInspect? (names : List String) (s : String) (caps : ReCaps) : Option String :=
  let grp (g : Nat) : Option String := match capStr s.toList caps g with
    | some cs => strInspect? (String.ofList cs)
    | none => some "nil"
  let label (g : Nat) : String := (names[g]?).getD (toString (g + 1))
  do
    let w ← grp 0
    let gs ← (List.range (caps.length - 1)).mapM (fun g => (grp (g + 1)).map (fun t => " " ++ label g ++ ":" ++ t))
    pure ("#<MatchData " ++ w ++ String.join gs ++ ">")

/-! ### Time（docs/decisions/2026-12-16-time-utc.md）
Time は値オブジェクト（`.obj`）: `.obj "Time" [("@ns", エポックからのナノ秒), ("@utc", UTC か)]`。`Time.at(n)` はローカル時間
（`@utc` が偽）で、時刻帯が決まらないので、年月日などはその値では意味論の対象外。`.utc` で UTC にした値だけが全部のメソッドを持つ。 -/
def timeVal (ns : Int) (utc : Bool) : Value := .obj "Time" [("@ns", .int ns), ("@utc", .bool utc)]

def timeOf? : Value → Option (Int × Bool)
  | .obj "Time" [("@ns", .int n), ("@utc", .bool u)] => some (n, u)
  | _ => none

/-- `Time#inspect`（UTC で、年が 0〜9999 のときだけ）。 -/
def timeInspect? (v : Value) : Option String :=
  match timeOf? v with
  | some (ns, true) => if TimeOps.yearShown (TimeOps.parts ns) then some (TimeOps.inspectStr (TimeOps.parts ns)) else none
  | _ => none

/-- `Time#to_s`（UTC で、年が 0〜9999 のときだけ）。 -/
def timeToS? (v : Value) : Option String :=
  match timeOf? v with
  | some (ns, true) => if TimeOps.yearShown (TimeOps.parts ns) then some (TimeOps.toS (TimeOps.parts ns)) else none
  | _ => none

/-- Encoding のオブジェクト（docs/decisions/2026-12-15-string-unpack.md）: `.obj "Encoding" [("@name", 名前)]`。
いまは `Symbol#encoding` だけが作る（US-ASCII と UTF-8）。CRuby の Encoding は名前ごとに1つなので、等しさは値の等しさ。 -/
def encodingVal (n : String) : Value := .obj "Encoding" [("@name", .str n)]

/-- `Encoding#inspect`（ASCII-8BIT は CRuby 4.0 では `BINARY (ASCII-8BIT)` と出す）。 -/
def encodingInspect (n : String) : String :=
  if n = "ASCII-8BIT" then "#<Encoding:BINARY (ASCII-8BIT)>" else "#<Encoding:" ++ n ++ ">"

def encodingOf? : Value → Option String
  | .obj "Encoding" [("@name", .str n)] => some n
  | _ => none

/-! ### クラスの値（docs/decisions/2026-12-22-exception-cause.md・2026-12-22-class-values.md）

`x.class` と、値として書いたクラスの定数（`Integer`・このファイルのクラス）の値 `.obj "Class" [("@name", クラス名)]`。クラスは名前ごとに
1つなので、等しさも同一性も値の等しさ。`harness/ast.rb` は `x.class` を `nil.%conv("%class", x)` に読む（`valueClass?`）。 -/

def classVal (n : String) : Value := .obj "Class" [("@name", .str n)]

def classValOf? : Value → Option String
  | .obj "Class" [("@name", .str n)] => some n
  | _ => none

/-- Class のメソッド（本体が `"".%rx("名前", self, …)` で呼ぶ）。`===` はヒープを見るので `nilConvO` の `%class_case`。 -/
def classSend (n : String) : String → List Value → Except Error Value
  | "name", [] | "to_s", [] | "inspect", [] => .ok (.str n)
  | "==", [x] | "eql?", [x] => .ok (.bool (decide (classVal n = x)))
  | g, args => .error (.outOfModel s!"Class#{g} with {args.length} argument(s) is not in the semantics")

/-- Encoding のメソッド（`Encoding` の本体が `"".%rx("名前", self, …)` で呼ぶ）。 -/
def encSend (g : String) (e : Value) (args : List Value) : Except Error Value :=
  match classValOf? e with
  | some n => classSend n g args
  | none =>
  match encodingOf? e, g, args with
  | some n, "name", [] | some n, "to_s", [] => .ok (.str n)
  | some n, "inspect", [] => .ok (.str (encodingInspect n))
  | some _, "==", [x] | some _, "eql?", [x] => .ok (.bool (decide (e = x)))
  | some _, "ascii_compatible?", [] => .ok (.bool true)
  | some _, "dummy?", [] => .ok (.bool false)
  | _, _, _ => .error (.outOfModel s!"Encoding#{g} with {args.length} argument(s) is not in the semantics")

/-- Regexp・MatchData・Encoding の `inspect`（ほかの値オブジェクトは none）。 -/
def reObjInspect? (v : Value) : Option String :=
  match regexpOf? v with
  | some (src, o) => some (regexpInspect src o)
  | none =>
    match encodingOf? v with
    | some n => some (encodingInspect n)
    | none =>
      match timeOf? v with
      | some _ => timeInspect? v
      | none =>
        match classValOf? v with
        | some n => some n
        | none => (mdOf? v).bind (fun (re, s, caps) => mdInspect? (reNamesOf re) s caps)

/-- `Regexp.escape`（CRuby の `rb_reg_quote`）: 記号の前に `\`、空白は `\ `、`\t \n \r \f \v` は `\t` などに。 -/
def reQuote : List Char → List Char
  | [] => []
  | c :: r =>
    let e : List Char :=
      if "[]{}()|-*.\\?+^$#".toList.contains c then ['\\', c]
      else if c == ' ' then ['\\', ' ']
      else if c == '\t' then ['\\', 't'] else if c == '\n' then ['\\', 'n'] else if c == '\r' then ['\\', 'r']
      else if c.toNat == 12 then ['\\', 'f'] else if c.toNat == 11 then ['\\', 'v']
      else [c]
    e ++ reQuote r

/-- 正規表現の引数の決まり: Regexp ならそのまま、String なら `Regexp.escape` した中身の Regexp（`match` などは String を
正規表現に直す。CRuby の `get_pat`）。 -/
def rePatOf? (v : Value) : Option Value :=
  match v with
  | .str t => if isAscii t then some (regexpVal (String.ofList (reQuote t.toList)) 0) else none
  | v => (regexpOf? v).map (fun _ => v)

/-- 位置 pos から探して MatchData か nil。負の pos は末尾から数え、先頭より前なら nil。末尾より後ろの pos は、clamp なら
末尾から探し（`Regexp#match(s, pos)`・`String#match`。CRuby の `rb_str_offset`）、そうでなければ nil（`match?`・`index`）。 -/
def reMatchV (re : Value) (s : String) (pos : Int) (clamp : Bool := false) : Except Error Value :=
  match reProgOf? re with
  | none => .error (.outOfModel "a regular expression that is not in the semantics")
  | some p =>
    if !isAscii s then .error (.outOfModel "matching a string with a non-ASCII character")
    else
      let pos := if pos < 0 then pos + s.length else pos
      if pos < 0 then .ok .nil
      else match p.exec s.toList (if clamp then min pos.toNat s.length else pos.toNat) with
        | none => .error (.outOfModel "a regular expression match that the semantics does not decide")
        | some none => .ok .nil
        | some (some caps) => .ok (mdVal re s caps)

/-- 組 g の始まりと終わり。 -/
def capAt (caps : ReCaps) (g : Nat) : Option (Nat × Nat) := (caps[g]?).getD none

/-- `MatchData` の組の番号の決まり（`begin(n)` など）: 0 以上で組の数より小さくなければ IndexError。 -/
def mdIdx (caps : ReCaps) (n : Int) : Except Error Nat :=
  if 0 ≤ n ∧ n < caps.length then .ok n.toNat else .error (.exc "IndexError" s!"index {n} out of matches")

/-- `m[i]`（CRuby の `rb_reg_nth_match`）: 負の i は組の数を足し、0 以下になれば nil（`m[-size]` は全体ではなく nil）。 -/
def mdNth (s : String) (caps : ReCaps) (i : Int) : Value :=
  let j := if i < 0 then i + caps.length else i
  if (if i < 0 then 0 < j else 0 ≤ j) ∧ j < caps.length then mdGroup s caps j.toNat else .nil

/-- 組を名前（String・Symbol）で指すメソッドの引数を番号にする（CRuby の `namev_to_backref_number`）。ない名前は IndexError。
ほかの引数はそのまま。 -/
def mdNameArgs (names : List String) (g : String) (args : List Value) : Except Error (List Value) :=
  if !["[]", "begin", "end", "match", "match_length", "offset", "byteoffset", "bytebegin", "byteend"].contains g then .ok args else
  let byName (nm : String) : Except Error (List Value) :=
    match reNameIdx names nm with
    | some g => .ok [.int g]
    | none => .error (.exc "IndexError" ("undefined group name reference: " ++ nm))
  match args with
  | [.str nm] => byName nm
  | [.sym nm] => byName nm
  | args => .ok args

/-- 引数を省いた印（`values_at` の本体の既定値。Ruby のプログラムからは作れない）。 -/
def reNoArg : Value := .obj "%none" []

/-- Regexp のメソッド（`Regexp` の本体が `"".%rx("名前", self, …)` で呼ぶ）。 -/
def rxSend (g : String) (re : Value) (args : List Value) : Except Error Value :=
  match regexpOf? re, g, args with
  | some (src, _), "source", [] => .ok (.str src)
  | some (src, o), "to_s", [] => .ok (.str (regexpToS src o))
  | some (src, o), "inspect", [] => .ok (.str (regexpInspect src o))
  | some (_, o), "options", [] => .ok (.int o)
  | some (_, o), "casefold?", [] => .ok (.bool (reOptHas o 1))
  | some _, "fixed_encoding?", [] => .ok (.bool false)
  -- 固定のエンコーディングを持たない（`fixed_encoding?` が偽の）正規表現の中身は ASCII なので US-ASCII（`rb_reg_initialize`）
  | some (src, _), "encoding", [] =>
    if isAscii src then .ok (encodingVal "US-ASCII") else .error (.outOfModel "Regexp#encoding of a non-ASCII source")
  | some _, "==", [x] | some _, "eql?", [x] => .ok (.bool (decide (re = x)))
  -- 引数を省いた印（`reNoArgE`）
  | _, "%none", [] => .ok reNoArg
  | none, _, _ => encSend g re args
  | _, _, _ => .error (.outOfModel s!"Regexp#{g} with {args.length} argument(s) is not in the semantics")

/-- MatchData のメソッドのうち、配列を返さないもの（`MatchData` の本体が `"".%md("名前", self, …)` で呼ぶ）。 -/
def mdSend (g : String) (md : Value) (args : List Value) : Except Error Value :=
  match mdOf? md with
  | none => .error (.outOfModel s!"MatchData#{g} of a value that is not a MatchData")
  | some (re, s, caps) =>
    let (b, e) := capWhole caps
    let cs := s.toList
    match mdNameArgs (reNamesOf re) g args with
    | .error err => .error err
    | .ok args =>
    match g, args with
    | "[]", [.int i] =>
      .ok (mdNth s caps i)
    | "to_s", [] => .ok (mdGroup s caps 0)
    | "pre_match", [] => .ok (.str (String.ofList (cs.take b)))
    | "post_match", [] => .ok (.str (String.ofList (cs.drop e)))
    | "string", [] => .ok (.str s)
    | "regexp", [] => .ok re
    | "size", [] | "length", [] => .ok (.int caps.length)
    -- 対象の文字列は ASCII だけなので、バイトの位置は文字の位置と同じ（`byteoffset` と同じ）
    | "begin", [.int n] | "bytebegin", [.int n] => (mdIdx caps n).map (fun g => match capAt caps g with
        | some (b, _) => .int b
        | none => .nil)
    | "end", [.int n] | "byteend", [.int n] => (mdIdx caps n).map (fun g => match capAt caps g with
        | some (_, e) => .int e
        | none => .nil)
    | "match", [.int n] => (mdIdx caps n).map (mdGroup s caps)
    | "match_length", [.int n] => (mdIdx caps n).map (fun g => match capAt caps g with
        | some (b, e) => .int (e - b : Nat)
        | none => .nil)
    | "inspect", [] => match mdInspect? (reNamesOf re) s caps with
      | some t => .ok (.str t)
      | none => .error (.outOfModel "MatchData#inspect")
    | "==", [x] | "eql?", [x] => .ok (.bool (decide (md = x)))
    | _, _ => .error (.outOfModel s!"MatchData#{g} with {args.length} argument(s) is not in the semantics")

/-- MatchData のメソッドのうち、配列を返すものの要素（`"".%md_arr("名前", self, …)`）。 -/
def mdArrElems (g : String) (md : Value) (args : List Value) : Except Error (List Value) :=
  match mdOf? md with
  | none => .error (.outOfModel s!"MatchData#{g} of a value that is not a MatchData")
  | some (re, s, caps) =>
    match mdNameArgs (reNamesOf re) g args with
    | .error err => .error err
    | .ok args =>
    match g, args with
    | "captures", [] | "deconstruct", [] => .ok ((List.range (caps.length - 1)).map (fun g => mdGroup s caps (g + 1)))
    | "to_a", [] => .ok ((List.range caps.length).map (mdGroup s caps))
    | "offset", [.int n] | "byteoffset", [.int n] => (mdIdx caps n).map (fun g => match capAt caps g with
        | some (b, e) => [.int b, .int e]
        | none => [.nil, .nil])
    | "names", [] => .ok ((reNamesOf re).map .str)
    | "values_at", vs =>
      (vs.filter (· != reNoArg)).mapM (fun v => match v with
        | .int i => .ok (mdNth s caps i)
        | _ => .error (.outOfModel "MatchData#values_at with an argument that is not an Integer"))
    | _, _ => .error (.outOfModel s!"MatchData#{g} with {args.length} argument(s) is not in the semantics")


/-- 正規表現の対象外の理由。 -/
def reOom (f : String) (n : Nat) : Error := .outOfModel s!"String#{f} with a regular expression and {n} argument(s) is not in the semantics"

/-- String の値を返す、正規表現を使う String のメソッド（`match`・`match?`・`=~` の中身 `%tilde`・`sub`・`gsub`・`index`・
`start_with?`）と、Regexp・MatchData のメソッドが使う内部のメソッド（`%re_match` など）。 -/
def reStrSend (s : String) (f : String) (vs : List Value) : Except Error Value :=
  let reOr (v : Value) (k : Value → Except Error Value) : Except Error Value :=
    match rePatOf? v with
    | some re => k re
    | none => .error (reOom f vs.length)
  match f, vs with
  -- 正規表現のリテラル（`/中身/オプション` を読んだ形 `"中身".%regexp(オプション)`）。読めない書き方は意味論の対象外
  | "%regexp", [.int o] => match reCompile s o with
    | some _ => .ok (regexpVal s o)
    | none => .error (.outOfModel s!"the regular expression /{s}/ is not in the semantics")
  -- `s.match(re)`・`s.match(re, pos)`（`$~` を書く形 `%match_md` も同じ）、`re.match(s)` の中身 `%re_match`
  | "match", [v] | "%match_md", [v] => reOr v (fun re => reMatchV re s 0)
  | "match", [v, .int p] | "%match_md", [v, .int p] => reOr v (fun re => reMatchV re s p true)
  | "%re_match", [re, .int p] => reMatchV re s p true
  | "match?", [v] => reOr v (fun re => (reMatchV re s 0).map (fun r => .bool r.truthy))
  | "match?", [v, .int p] | "%re_match_p", [v, .int p] => reOr v (fun re => (reMatchV re s p).map (fun r => .bool r.truthy))
  -- `s =~ x`: x が Regexp なら照合（MatchData か nil。位置は `=~` を読んだ形が取り出す）、String なら TypeError
  | "%tilde", [.str _] => .error (.exc "TypeError" "wrong argument type String (expected Regexp)")
  | "%tilde", [v] => match regexpOf? v with
    | some _ => reMatchV v s 0
    | none => .error (reOom f 1)
  | "index", [re] => (reMatchV re s 0).map (fun r => match mdOf? r with
      | some (_, _, caps) => .int (capWhole caps).1
      | none => .nil)
  | "index", [re, .int p] => (reMatchV re s p).map (fun r => match mdOf? r with
      | some (_, _, caps) => .int (capWhole caps).1
      | none => .nil)
  -- `start_with?(re)`: 先頭から当たるか（CRuby の `rb_reg_start_with_p`）
  | "start_with?", [re] => match reProgOf? re with
    | some p =>
      if !isAscii s then .error (reOom f 1)
      else match reMatchAt p.node p.ng ⟨s.toList, p.icase, p.multi⟩ 0 with
        | .ok _ _ => .ok (.bool true)
        | .fail => .ok (.bool false)
        | .stuck => .error (reOom f 1)
    | none => .error (reOom f 1)
  | "sub", [re, .str t] | "gsub", [re, .str t] =>
    match reProgOf? re with
    | some p =>
      if !isAscii s || !isAscii t then .error (reOom f 2)
      else match reSubAll p (f = "gsub") s.toList t.toList with
        | some (.ok r) => .ok (.str (String.ofList r))
        | some (.error (c, m)) => .error (.exc c m)
        | none => .error (reOom f 2)
    | none => .error (reOom f 2)
  -- `s[re]`・`s[re, n]`・`s[re, 名前]`・`slice`: 当たったところ（組 n）か nil（CRuby の `rb_str_subpat`）
  | "[]", [re] | "slice", [re] => (reMatchV re s 0).map (fun r => match mdOf? r with
      | some (_, _, caps) => mdGroup s caps 0
      | none => .nil)
  | "[]", [re, k] | "slice", [re, k] =>
    match reMatchV re s 0 with
    | .ok r => match mdOf? r, k with
      | some (_, _, caps), .int i => .ok (mdNth s caps i)
      | some (_, _, caps), k => (mdNameArgs (reNamesOf re) "[]" [k]).bind (fun ks => match ks with
        | [.int i] => .ok (mdNth s caps i)
        | _ => .error (reOom f 2))
      | none, _ => .ok .nil
    | .error e => .error e
  -- `rindex(re)`・`rindex(re, pos)`: pos（既定は長さ。負なら末尾から、長さより後ろなら長さ）から左へ、当たる始まり
  | "rindex", [re] | "rindex", [re, .int _] =>
    match reProgOf? re with
    | some p =>
      if !isAscii s then .error (reOom f vs.length)
      else
        let pos : Int := match vs with
          | [_, .int q] => if q < 0 then q + s.length else q
          | _ => s.length
        if pos < 0 then .ok .nil
        else match p.execBack s.toList pos.toNat with
          | some (some caps) => .ok (.int (capWhole caps).1)
          | some none => .ok .nil
          | none => .error (reOom f vs.length)
    | none => .error (reOom f vs.length)
  -- `$~` を読むスコープの `sub`・`gsub`（`!` つきも）・`scan` が `$~` に残す MatchData（docs/decisions/2026-12-13-regexp-lookaround.md）。
  -- `sub` は当たったところ、`gsub`・`scan` は最後に当たったところ、当たらなければ nil。パターンが String のもの（CRuby の
  -- MatchData の `inspect` が、`regexp` を一度呼んだかで変わる）、置き換えが String でないもの（Hash など）、置き換えが例外に
  -- なるもの（`\k<…>`。CRuby は当たったところを `$~` に入れてから例外にする）は意味論の対象外
  | "%sub_md", [re, .str _] | "%gsub_md", [re, .str _] | "%scan_md", [re] =>
    let all := f != "%sub_md"
    match (reProgOf? re).map (re, ·) with
    | some (re, p) =>
      let ok := match vs with
        | [_, .str t] => isAscii t && (match reSubAll p all s.toList t.toList with
          | some (.ok _) => true
          | _ => false)
        | _ => true
      if !isAscii s || !ok then .error (reOom f vs.length)
      else match reHits p all s.toList with
        | some hits => .ok (match hits.getLast? with
          | some caps => mdVal re s caps
          | none => .nil)
        | none => .error (reOom f vs.length)
    | none => .error (reOom f vs.length)
  -- `$~` を読むスコープの `index(re)`・`index(re, pos)`・`rindex(re)`・`rindex(re, pos)` が `$~` に残す MatchData
  -- （docs/decisions/2026-12-14-regexp-inline-options.md）。当たらないときと、pos が範囲の外のときは nil。パターンが Regexp でないものは
  -- 意味論の対象外
  | "%index_md", [re] | "%index_md", [re, .int _] =>
    if (regexpOf? re).isNone then .error (reOom f vs.length)
    else reMatchV re s (match vs with
      | [_, .int q] => q
      | _ => 0)
  | "%rindex_md", [re] | "%rindex_md", [re, .int _] =>
    match reProgOf? re with
    | some p =>
      if !isAscii s then .error (reOom f vs.length)
      else
        let pos : Int := match vs with
          | [_, .int q] => if q < 0 then q + s.length else q
          | _ => s.length
        if pos < 0 then .ok .nil
        else match p.execBack s.toList pos.toNat with
          | some (some caps) => .ok (mdVal re s caps)
          | some none => .ok .nil
          | none => .error (reOom f vs.length)
    | none => .error (reOom f vs.length)
  -- Regexp・MatchData の本体が呼ぶ内部のメソッド（受け手の文字列は使わない）
  | "%rx", .str g :: re :: args => rxSend g re args
  | "%md", .str g :: md :: args => mdSend g md args
  | _, _ => .error (reOom f vs.length)

/-- 正規表現を引数にとる String のメソッドで、ほかの引数のとき（String など）は今までどおりのもの。 -/
def rePatNames : List String := ["match?", "sub", "gsub", "index", "start_with?", "[]", "slice", "rindex"]

/-- Symbol で `reStrSend` に渡す名前。 -/
def reSymNames : List String := ["%tilde", "match", "match?", "%match_md", "[]", "slice"]

/-- いつも `reStrSend` に渡す名前。 -/
def reStrNames : List String := ["%regexp", "match", "%match_md", "%re_match", "%re_match_p", "%tilde", "%rx", "%md",
  "%sub_md", "%gsub_md", "%scan_md", "%index_md", "%rindex_md"]

/-- `reStrSend`（と Regexp・MatchData の内部のメソッド）に渡すか: `reStrNames` か、`rePatNames` で最初の引数が Regexp。 -/
def reRoute (f : String) (vs : List Value) : Bool :=
  reStrNames.contains f || (rePatNames.contains f && (match vs with
    | v :: _ => (regexpOf? v).isSome
    | [] => false))

-- 正規表現でない引数の呼び出しを simp が今までどおりに開けるように、名前の表と Regexp でない値を開く
attribute [simp] reRoute reStrNames rePatNames reSymNames

@[simp] theorem regexpOf?_int (n : Int) : regexpOf? (.int n) = none := rfl
@[simp] theorem regexpOf?_bool (b : Bool) : regexpOf? (.bool b) = none := rfl
@[simp] theorem regexpOf?_nil : regexpOf? .nil = none := rfl
@[simp] theorem regexpOf?_str (t : String) : regexpOf? (.str t) = none := rfl
@[simp] theorem regexpOf?_ref (c : String) (a : Nat) : regexpOf? (.ref c a) = none := rfl
@[simp] theorem regexpOf?_float (x : Float.Model) : regexpOf? (.float x) = none := rfl
@[simp] theorem regexpOf?_range (a b : Int) (e : Bool) : regexpOf? (.range a b e) = none := rfl
@[simp] theorem regexpOf?_sym (t : String) : regexpOf? (.sym t) = none := rfl

/-! ## 例外のオブジェクト（docs/decisions/2026-12-13-exception-methods.md） -/

/-- `C.new(m)`・`e.exception(m)` のメッセージ（CRuby の `message` は `to_s`）。nil はクラス名、String はそのまま、
Integer・Symbol は `to_s`。ほかの値（オブジェクトや Float）は意味論の対象外（none）。 -/
def excMsg? (c : String) : Value → Option String
  | .nil => some c
  | .str m => some m
  | .int n => some (toString n)
  | .sym s => some s
  | _ => none

/-- `Exception#inspect`（CRuby 4.0.4 の `exc_inspect`）: メッセージが空ならクラス名、改行を含めば `#<C:"a\nb">`
（メッセージの inspect。印字できない文字を含むものは none）、ほかは `#<C: m>`。 -/
def excInspect? (c m : String) : Option String :=
  if m.isEmpty then some c
  else if m.contains '\n' then (strInspect? m).map (fun t => "#<" ++ c ++ ":" ++ t ++ ">")
  else some ("#<" ++ c ++ ": " ++ m ++ ">")

/-- `Exception#detailed_message`（CRuby 4.0.4 の `rb_decorate_message`、highlight なし）: 空のメッセージは
`unhandled exception`。ほかは1行目の後ろに ` (C)` を足し、最初の改行より後ろが空でなければ改行とその残りを続ける。 -/
def excDetailed (c m : String) : String :=
  if m.isEmpty then "unhandled exception"
  else
    match m.splitOn "\n" with
    | [] => m ++ " (" ++ c ++ ")"
    | l :: rest =>
      let r := "\n".intercalate rest
      l ++ " (" ++ c ++ ")" ++ (if r.isEmpty then "" else "\n" ++ r)

/-- CRuby の error_highlight・did_you_mean が `detailed_message` に行を足しうるクラス（NameError・TypeError・ArgumentError・
KeyError とその下）。足すかは `raise` したかと、した場所で決まる。 -/
def excDecorated (c : String) : Bool :=
  (excChain 5 c).any (fun d => d == "NameError" || d == "TypeError" || d == "ArgumentError" || d == "KeyError")

/-! ### `cause` と `$!`（docs/decisions/2026-12-22-exception-cause.md）

`cause` は `raise` したときの `$!`（いま扱っている例外）で決まる。`harness/ast.rb` は、`cause` などを使うプログラムでだけ `$!` を隠れた
グローバル変数に持ち、例外を捕まえたところで、例外の値の3つ目（`StopIteration` の `result` を置くところ）に印 `excMark` をつける。
印のない例外の `cause`・`backtrace` は意味論の対象外なので、印をつけ忘れても誤った値にはならない。 -/

/-- 例外の値の3つ目に置く印: `cause`、`raise` したか、もとの3つ目の値（`result`）。Ruby のプログラムからは作れない。 -/
def excMark (cause : Value) (raised : Bool) (r : Value) : Value :=
  .obj "%exc" [("@cause", cause), ("@raised", .bool raised), ("@result", r)]

/-- 印の中身。印でなければ none。 -/
def excMark? : Value → Option (Value × Bool × Value)
  | .obj c [(_, cause), (_, .bool raised), (_, r)] => if c = "%exc" then some (cause, raised, r) else none
  | _ => none

/-- 印を外した、もとの3つ目の値。 -/
def excResult (r : Value) : Value :=
  match excMark? r with
  | some (_, _, q) => q
  | none => r

/-- `cause:` に渡した値。例外か nil でなければ TypeError。 -/
def excCauseOk : Value → Bool
  | .exc _ _ _ | .nil => true
  | _ => false

/-- `harness/ast.rb` が `nil.%exc("名前", ...)` に読む内部のメソッド。`g` はいまの `$!`。

- `new(C, m)`: `C.new(m)`。まだ `raise` していない印をつける
- `catch(e, g)`: 捕まえた例外 e に、まだなければ `cause` を g にした印をつける
- `raise(e, g, bt)`: `raise e` の前の検査。まだ `raise` していない e を、`$!` があるとき（bt なら `backtrace` を読むプログラムなのでいつも）に
  `raise` すると、CRuby では同じオブジェクトを指すほかの変数からも `cause` が変わって見えるが、意味論は例外のオブジェクトの同一性を
  持たないので対象外。`raise` した e も、`cause` が nil で `$!` があれば同じ（`$!` そのものの `raise` は、ast.rb がこの検査を通さない）
- `raise_cause(C, m, x)`・`raise_cause(nil, v, x)`: `raise C, m, cause: x`・`raise v, cause: x`（v は String だけ。例外なら上と同じ理由で対象外）
- `again(g)`: 引数のない `raise`
- `result(v)`: `loop` の値（StopIteration の `result`）から印を外す -/
def excOp : String → List Value → Except Error Value
  | "new", [.str c, w] =>
    match excMsg? c w with
    | some m => .ok (.exc c m (excMark .nil false .nil))
    | none => .error (.outOfModel s!"{c}.new with a message other than nil, a String, an Integer or a Symbol")
  | "catch", [.exc c m r, g] =>
    match excMark? r with
    | some (_, true, _) => .ok (.exc c m r)
    | _ => .ok (.exc c m (excMark g true (excResult r)))
  | "raise", [.exc c m r, g, .bool bt] =>
    match excMark? r with
    | some (cause, true, _) =>
      if decide (cause = .nil) && decide (g ≠ .nil) then
        .error (.outOfModel "raise of a caught exception without a cause while $! is set (its cause changes for every reference to it)")
      else .ok (.exc c m r)
    | _ =>
      if bt || decide (g ≠ .nil) then
        .error (.outOfModel "raise of an exception object made earlier (its cause and backtrace change for every reference to it)")
      else .ok (.exc c m r)
  | "raise", [v, _, _] => .ok v
  | "raise_cause", [.str c, w, x] =>
    match excMsg? c w with
    | some m =>
      if excCauseOk x then .error (.exc c m (excMark x true .nil)) else .error (.exc "TypeError" "exception object expected")
    | none => .error (.outOfModel "raise with a message other than nil, a String, an Integer or a Symbol")
  | "raise_cause", [.nil, .str m, x] =>
    if excCauseOk x then .error (.exc "RuntimeError" m (excMark x true .nil)) else .error (.exc "TypeError" "exception object expected")
  | "raise_cause", [.nil, .exc _ _ _, _] =>
    .error (.outOfModel "raise of an exception object with cause: (the cause changes for every reference to it)")
  | "raise_cause", [.nil, .ref "String" _, _] => .error (.outOfModel "raise of a mutable String with cause:")
  | "raise_cause", [.nil, _, _] => .error (.exc "TypeError" "exception class/object expected")
  | "again", [.exc c m r] => .error (.exc c m r)
  | "again", [.nil] => .error (.exc "RuntimeError" "")
  | "result", [v] => .ok (excResult v)
  | f, _ => .error (.outOfModel s!"internal exception operation {f}")

/-- 例外のオブジェクトの `cause`・`backtrace`・`backtrace_locations`。`raise` した例外の backtrace はファイル名・行番号・呼び出しの
並びで決まるので対象外。 -/
def excInfo (c f : String) (r : Value) : Except Error Value :=
  match excMark? r with
  | none => .error (.outOfModel s!"{c}#{f} of an exception whose raise was not tracked")
  | some (cause, raised, _) =>
    if f = "cause" then .ok cause
    else if raised then .error (.outOfModel s!"{c}#{f} of a raised exception (file names and line numbers)")
    else .ok .nil

/-- 例外のオブジェクトへの、引数のない呼び出しの残り（`message`・`to_s` は `evalSend`、`result` は `evalSendMore`）:
`inspect`・`detailed_message`・`exception`（自分を返す）と `excInfo`。 -/
def excSend0 (c m : String) (r : Value) (f : String) : Except Error Value :=
  if f = "inspect" then
    match excInspect? c m with
    | some t => .ok (.str t)
    | none => .error (.outOfModel "Exception#inspect of a multi-line message with a character that is not printable ASCII")
  else if f = "detailed_message" then
    if excDecorated c then .error (.outOfModel s!"{c}#detailed_message (error_highlight and did_you_mean add lines to raised ones)")
    else .ok (.str (excDetailed c m))
  else if f = "exception" then .ok (.exc c m r)
  else if f = "cause" ∨ f = "backtrace" ∨ f = "backtrace_locations" then excInfo c f r
  else .error (.outOfModel s!"{c}#{f} with 0 argument(s) is not in the semantics")

/-- 例外のオブジェクトへの、引数が1つの呼び出し: `exception(m)` は、メッセージを m にした写し（CRuby の `exc_exception` は
`clone` するので、StopIteration の `result` も写す）。引数が自分と同じオブジェクトなら自分を返すが、意味論は例外のオブジェクトの
同一性を持たないので、例外のオブジェクトを渡すのは意味論の対象外。 -/
def excSend1 (c : String) (r : Value) (f : String) (w : Value) : Except Error Value :=
  if f = "exception" then
    match w with
    | .exc _ _ _ => .error (.outOfModel "Exception#exception with an exception object (self only for the same object)")
    | _ =>
      match excMsg? c w with
      | some m' => .ok (.exc c m' r)
      | none => .error (.outOfModel "Exception#exception with a message other than nil, a String, an Integer or a Symbol")
  else .error (.outOfModel s!"{c}#{f} with 1 argument(s) is not in the semantics")

/-! ### Rational・Complex の表示（docs/decisions/2026-12-15-rational-complex.md）

Rational は値オブジェクト `.obj "Rational" [("@d", .int 分母), ("@n", .int 分子)]`（既約で分母は正）、Complex は
`.obj "Complex" [("@im", 虚部), ("@re", 実部)]`（部分は Integer か Rational）。表示は CRuby の `nurat_inspect`・`f_format` と同じ。 -/

/-- Rational の `to_s`（`1/3`）。 -/
def ratToS (n d : Int) : String := toString n ++ "/" ++ toString d

/-- Complex の部分の符号と、絶対値の表示（`insp` なら `inspect`、そうでなければ `to_s`）。 -/
def cpxPartAbsS? (insp : Bool) : Value → Option (Bool × String)
  | .int n => some (n < 0, toString n.natAbs)
  | .float x => some (floatSignBit x ∧ ¬ x.isNaN, floatToS x.abs)
  | v => (ratParts? v).map (fun (n, d) =>
      let t := ratToS (Int.ofNat n.natAbs) d
      (n < 0, if insp then "(" ++ t ++ ")" else t))

/-- Complex の部分の表示。 -/
def cpxPartS? (insp : Bool) (v : Value) : Option String :=
  match ratParts? v with
  | some (n, d) => some (if insp then "(" ++ ratToS n d ++ ")" else ratToS n d)
  | none => (cpxPartAbsS? insp v).map (fun (neg, t) => if neg then "-" ++ t else t)

/-- CRuby の `f_format`: 実部、虚部の符号、虚部の絶対値、（最後が数字でなければ）`*`、`i`。 -/
def cpxFormat? (insp : Bool) : Value → Option String
  | .obj "Complex" fs => do
    let re ← fs.lookup "@re"
    let im ← fs.lookup "@im"
    let rs ← cpxPartS? insp re
    let (neg, t) ← cpxPartAbsS? insp im
    let star := if (t.toList.getLast?.map Char.isDigit).getD false then "" else "*"
    pure (rs ++ (if neg then "-" else "+") ++ t ++ star ++ "i")
  | _ => none

/-- Rational・Complex の `inspect`（`(1/3)`・`(1+2i)`）。ほかの値は none。 -/
def numObjInspect? (v : Value) : Option String :=
  match ratParts? v with
  | some (n, d) => some ("(" ++ ratToS n d ++ ")")
  | none => (cpxFormat? true v).map (fun t => "(" ++ t ++ ")")

/-- Rational・Complex の `to_s`（`1/3`・`1+2i`）。ほかの値は none。 -/
def numObjToS? (v : Value) : Option String :=
  match ratParts? v with
  | some (n, d) => some (ratToS n d)
  | none => cpxFormat? false v

/-- Hash の中に置いた値の `inspect`。Integer・true・false・nil・String（ASCII）・Float・Range だけ。
オブジェクト（配列・Hash・値オブジェクトなど）を値に持つ Hash は意味論の対象外（none）。 -/
def valInspect? : Value → Option String
  | .int n => some (toString n)
  | .bool true => some "true"
  | .bool false => some "false"
  | .nil => some "nil"
  | .str s => strInspect? s
  | .float f => some (floatToS f)
  | .range a b x => some (toString a ++ (if x then "..." else "..") ++ toString b)
  | .frange a b x => do pure ((← a.inspect?) ++ (if x then "..." else "..") ++ (← b.inspect?))
  | .sym s => symInspect? s
  -- docs/decisions/2026-12-13-regexp.md: Regexp・MatchData
  | .obj c fs => if c = "Rational" ∨ c = "Complex" then numObjInspect? (.obj c fs) else reObjInspect? (.obj c fs)
  -- docs/decisions/2026-12-13-exception-methods.md
  | .exc c m _ => excInspect? c m
  | _ => none

/-! ## よく使う組み込みメソッド（docs/decisions/2026-12-01-common-builtins.md） -/

/-- `Integer#chr` で、inspect が CRuby と Spinel で同じになる文字（印字できる ASCII と、名前のある制御文字 `\a \b \t \n \v \f \r \e`）。
CRuby の `n.chr` は US-ASCII の文字列で、名前のない制御文字の inspect は `"\x00"`、Spinel は `"\u0000"` になる（2026-12-01 に確認）。 -/
def chrShown (n : Nat) : Bool :=
  (32 ≤ n && n < 127) || n = 7 || n = 8 || n = 9 || n = 10 || n = 11 || n = 12 || n = 13 || n = 27

/-- `Integer#chr`（引数なし）。0〜127 は1文字の文字列（名前のない制御文字は意味論の対象外）、128〜255 は ASCII-8BIT の文字列に
なるので意味論の対象外、ほかは RangeError（CRuby と Spinel で同じ）。 -/
def intChr (n : Int) : Except Error Value :=
  if 0 ≤ n ∧ n < 128 then
    if chrShown n.toNat then .ok (.str (String.singleton (Char.ofNat n.toNat)))
    else .error (.outOfModel "Integer#chr of a control character without a name (its inspect differs between CRuby and Spinel)")
  else if 0 ≤ n ∧ n < 256 then .error (.outOfModel "Integer#chr above 127 (an ASCII-8BIT string)")
  else .error (.exc "RangeError" s!"{n} out of char range")

/-- `String#include?(t)`: `t` が `s` のどこかに続けて現れるか（空の `t` は真）。 -/
def charsHas (t : List Char) : List Char → Bool
  | [] => t.isEmpty
  | c :: cs => t.isPrefixOf (c :: cs) || charsHas t cs

/-- `String#split`（引数なし・`" "`）: 空白（`isRubySpace`）の並びで分け、空の部分は作らない（awk の分け方）。
`cur` は読みかけの部分（逆順）。 -/
def splitWs (cur : List Char) : List Char → List (List Char)
  | [] => if cur.isEmpty then [] else [cur.reverse]
  | c :: cs =>
    if isRubySpace c then (if cur.isEmpty then splitWs [] cs else cur.reverse :: splitWs [] cs)
    else splitWs (c :: cur) cs

/-- 空でない区切り `sep` で分ける（末尾の空の部分は残したまま）。`skip` は読み飛ばし中の区切りの残りの文字数、`cur` は読みかけの部分（逆順）。 -/
def splitSep (sep : List Char) (skip : Nat) (cur : List Char) : List Char → List (List Char)
  | [] => [cur.reverse]
  | c :: cs =>
    match skip with
    | k + 1 => splitSep sep k cur cs
    | 0 => if sep.isPrefixOf (c :: cs) then cur.reverse :: splitSep sep (sep.length - 1) [] cs
           else splitSep sep 0 (c :: cur) cs

/-- `String#split(sep)` の部分（Ruby の既定の limit 0 なので、末尾の空の部分を除く）。
`sep` が `" "` なら空白で分け、`""` なら1文字ずつにする。 -/
def strSplit (s : String) (sep : Option String) : List String :=
  let cs := s.toList
  let parts : List (List Char) :=
    match sep with
    | none => splitWs [] cs
    | some t =>
      if t = " " then splitWs [] cs
      else if t.toList.isEmpty then cs.map (fun c => [c])
      else ((splitSep t.toList 0 [] cs).reverse.dropWhile List.isEmpty).reverse
  parts.map String.ofList

/-- `String#chars`。 -/
def strChars (s : String) : List String := s.toList.map String.singleton

/-- `Array#join(sep)`: 要素の `to_s` を `sep` でつなぐ。オブジェクト（入れ子の配列・Hash など）の要素は意味論の対象外。 -/
def arrJoin (xs : List Value) (sep : String) : Except Error Value :=
  if xs.any Value.isObj then .error (.outOfModel "Array#join of an array with an object element")
  else .ok (.str (sep.intercalate (xs.map Value.toS)))

/-- 文字列の配列の `min`（空なら nil）。CRuby の `ary_min_opt_string` と同じく、前のものより真に小さいときだけ入れ替える。 -/
def strsMin : List String → Value
  | [] => .nil
  | s :: ss => .str (ss.foldl (fun m t => if strBefore t m then t else m) s)

/-- 文字列の配列の `max`（空なら nil）。 -/
def strsMax : List String → Value
  | [] => .nil
  | s :: ss => .str (ss.foldl (fun m t => if strBefore m t then t else m) s)

/-- 小さい順の文字列の並びに入れる。 -/
def strInsert (x : String) : List String → List String
  | [] => [x]
  | y :: ys => if strBefore y x then y :: strInsert x ys else x :: y :: ys

/-- 文字列を辞書順に並べる（挿入ソート）。同じ文字列は値として区別できないので、CRuby の並べ方（安定でない）との違いは結果に現れない。 -/
def strSort : List String → List String
  | [] => []
  | x :: xs => strInsert x (strSort xs)

/-! ## String#succ と String の Range（docs/decisions/2026-12-06-string-range.md）

CRuby 4.0.4 の string.c の `str_succ`・`rb_str_upto_each`・`rb_str_upto_endless_each`・`rb_str_include_range_p` と、range.c の
`range_min`・`range_max`・`range_include_internal`・`r_cover_p` を、ASCII の文字列（意味論の文字列）に写した。 -/

/-- ASCII の英数字か。 -/
def isAlnumA (c : Char) : Bool := c.isDigit || c.isLower || c.isUpper

/-- 英数字1文字の次（CRuby の `enc_succ_alnum_char` を ASCII に写した）: 次の文字、桁あふれしたか、桁あふれしたときに左に足す文字。 -/
def alnumSucc (c : Char) : Char × Bool × Char :=
  if c = '9' then ('0', true, '1')
  else if c = 'z' then ('a', true, 'a')
  else if c = 'Z' then ('A', true, 'A')
  else (Char.ofNat (c.toNat + 1), false, c)

/-- 桁あふれを左に運ぶのをやめるか（`str_succ`: 英数字でない文字をはさんで、最後に桁あふれした英数字 `la` と種類（英字か数字か）が
違う英数字 `s` に出会ったら止まる。`"a-9".succ` は `"a-10"`、`"1.9".succ` は `"2.0"`）。 -/
def succBreak (la s : Char) : Bool := if la.isDigit then s.isLower || s.isUpper else s.isDigit

/-- `str_succ` の、右から英数字を進める繰り返し。`rpre` はまだ見ていない左側を逆順にしたもの、`suf` は見終えた右側。
`la` は最後に桁あふれした英数字、`pn` は右隣が英数字でなかったか、`cy` は左に足す文字とその位置。英数字が1つもなければ none。 -/
def succAlnum : List Char → List Char → Option Char → Bool → Option (Char × Nat) → Option (List Char)
  | [], suf, _, _, cy => cy.map fun (k, p) => suf.take p ++ k :: suf.drop p
  | s :: r, suf, la, pn, cy =>
    if pn && (la.map (succBreak · s)).getD false then
      cy.map fun (k, p) => (r.reverse ++ s :: suf).take p ++ k :: (r.reverse ++ s :: suf).drop p
    else if isAlnumA s then
      match alnumSucc s with
      | (s', false, _) => some (r.reverse ++ s' :: suf)
      | (s', true, k) => succAlnum r (s' :: suf) (some s') false (some (k, r.length))
    else succAlnum r (s :: suf) la true cy

/-- `String#succ`（`next` も同じ。CRuby の `str_succ`）: 右端の英数字を進め、桁あふれは左の英数字に運ぶ（一番左まであふれたら
その左に文字を足す）。英数字がなければ一番右の文字を1つ進める（`"**".succ` は `"*+"`）。空の文字列は空の文字列。
一番右が DEL（0x7f）で英数字のない文字列は、CRuby が UTF-8 の次の文字を作るので意味論の対象外（none）。
ASCII でない文字を含む文字列も、CRuby が UTF-8 のバイト列で桁を運ぶので意味論の対象外（docs/decisions/2026-12-17-utf8-strings.md）。 -/
def strSucc (s : String) : Option String :=
  if !isAscii s then none else
  let cs := s.toList
  match succAlnum cs.reverse [] none false none with
  | some r => some (String.ofList r)
  | none =>
    match cs.getLast? with
    | none => some ""
    | some c => if c.toNat < 0x7f then some (String.ofList (cs.dropLast ++ [Char.ofNat (c.toNat + 1)])) else none

/-- 空でなく、数字だけの文字の並びか（`rb_str_upto_each` の「両端が数字だけ」）。 -/
def allDigits (cs : List Char) : Bool := !cs.isEmpty && cs.all Char.isDigit

/-- 数字だけの文字の並びの値（10進）。 -/
def digitsVal (cs : List Char) : Int := cs.foldl (fun n c => n * 10 + (c.toNat - '0'.toNat)) 0

/-- 0 以上の `n` を、少なくとも `w` 桁になるように左を 0 で埋めた10進表記（`sprintf("%.*ld", w, n)`）。 -/
def padNum (w : Nat) (n : Int) : String :=
  let s := toString n
  String.ofList (List.replicate (w - s.length) '0') ++ s

/-- String の Range の要素を順に作る状態（`rb_str_upto_each`・`rb_str_upto_endless_each` の繰り返しの変数）。 -/
inductive StrWalk where
  /-- 両端が1文字: 文字の番号 `c` から `e` まで（`x` なら `e` の手前まで）。作るときに空でないことを確かめてある -/
  | chr (c e : Nat) (x : Bool)
  /-- 両端（終わりのない Range は始まり）が数字だけ: `b` から1ずつ（終わり `e` があればそこまで）、`w` 桁に 0 で埋めて渡す -/
  | num (b : Int) (e : Option Int) (w : Nat) (x : Bool)
  /-- ほか: `cur` から `succ` で進む。終わりがあれば、終わり `e` とその `succ` の `ae` -/
  | succ (cur : String) (e : Option (String × String)) (x : Bool)
  /-- 終わった -/
  | stop
  deriving Repr, Inhabited

/-- 文字列の `succ` が意味論の対象外のとき。 -/
def strSuccErr : Error := .outOfModel "String#succ of a non-ASCII string or a string without letters or digits that ends with DEL"

/-- 次に渡す文字列と、そのあとの状態（終わっていれば none）。 -/
def StrWalk.step : StrWalk → Except Error (Option (String × StrWalk))
  | .chr c e x => .ok (some (String.singleton (Char.ofNat c), if (!x && c == e) || (x && c + 1 == e) then .stop else .chr (c + 1) e x))
  | .num b none w x => .ok (some (padNum w b, .num (b + 1) none w x))
  | .num b (some e) w x =>
    .ok (if b ≤ e ∧ ¬(x = true ∧ b = e) then some (padNum w b, .num (b + 1) (some e) w x) else none)
  | .succ cur none x =>
    match strSucc cur with
    | some n => .ok (some (cur, if n.isEmpty then .stop else .succ n none x))
    | none => .error strSuccErr
  | .succ cur (some (e, ae)) x =>
    if cur = ae then .ok none
    else if x || cur != e then
      match strSucc cur with
      | some n => .ok (some (cur, if (x && n == e) || n.length > e.length || n.length == 0 then .stop else .succ n (some (e, ae)) x))
      | none => .error strSuccErr
    else .ok (some (cur, .stop))
  | .stop => .ok none

/-- `b` から（終わり `e` があればそこまで。`x` なら端を含まない）の繰り返しの最初の状態（`rb_str_upto_each`・
`rb_str_upto_endless_each`）。両端が1文字なら文字の番号で、両端が数字だけなら数で、ほかは `succ` で進む（終わりより大きい始まり・
端を含まずに同じ両端は空）。 -/
def strWalkInit (b : String) (e : Option String) (x : Bool) : Except Error StrWalk :=
  match e with
  | some e =>
    match b.toList, e.toList with
    | [c], [d] =>
      -- CRuby が文字の番号で進むのは両端が1バイト（ASCII）のときだけ（docs/decisions/2026-12-17-utf8-strings.md）
      if c.toNat < 128 ∧ d.toNat < 128 then .ok (if d.toNat < c.toNat || (x && c == d) then .stop else .chr c.toNat d.toNat x)
      else .error strSuccErr
    | bs, es =>
      if allDigits bs && allDigits es then .ok (.num (digitsVal bs) (some (digitsVal es)) bs.length x)
      else
        let n := charsCmp bs es
        if 0 < n || (x && n == 0) then .ok .stop
        else match strSucc e with
          | some ae => .ok (.succ b (some (e, ae)) x)
          | none => .error strSuccErr
  | none => if allDigits b.toList then .ok (.num (digitsVal b.toList) none b.length x) else .ok (.succ b none x)

/-- 意味論の外で String の Range を最後まで数えるときの上限（`count`・`include?`・端を含まない `max`）。これを越える Range は意味論の対象外。 -/
def strWalkCap : Nat := 1000000

/-- 状態 `w` から最後まで渡す文字列（`n` 個を越えたら意味論の対象外）。 -/
def StrWalk.toList : StrWalk → Nat → Except Error (List String)
  | _, 0 => .error (.outOfModel "a String Range with too many elements to count outside a block")
  | w, n + 1 => do
    match ← w.step with
    | none => pure []
    | some (s, w') => pure (s :: (← w'.toList n))

/-- 状態 `w` から渡す文字列のどれかが `t` か（`rb_str_include_range_p` の `include_range_i`。見つけたら止まる）。 -/
def StrWalk.has (t : String) : StrWalk → Nat → Except Error Bool
  | _, 0 => .error (.outOfModel "a String Range with too many elements to count outside a block")
  | w, n + 1 => do
    match ← w.step with
    | none => pure false
    | some (s, w') => if s = t then pure true else w'.has t n

/-- String の Range の `include?`・`member?`（CRuby 4.0.4 の `range_include_internal` → `rb_str_include_range_p`）: 端のない
Range は TypeError。String でない値は false。両端が1文字なら1文字の値を文字の番号で比べ、ほかは要素を順に作って探す。 -/
def srangeInclude (lo hi : RangeEnd) (x : Bool) (v : Value) : Except Error Bool :=
  match lo, hi with
  | .str b, .str e =>
    match v with
    | .str t =>
      match b.toList, e.toList with
      | [c], [d] =>
        match t.toList with
        | [u] => .ok (decide (c.toNat ≤ u.toNat) && (decide (u.toNat < d.toNat) || (!x && u == d)))
        | _ => .ok false
      | _, _ => do (← strWalkInit b (some e) x).has t strWalkCap
    | .obj _ _ | .ref _ _ => .error (.outOfModel "String Range#include? with an object")
    | _ => .ok false
  | _, _ => .error (.exc "TypeError" "cannot determine inclusion in beginless/endless ranges")

/-- Range の端どうしの `eql?`。 -/
def rangeEndEql : RangeEnd → RangeEnd → Bool
  | .int a, .int b => decide (a = b)
  | .float a, .float b => ordEq (cmpFloat a b)
  | .nil, .nil => true
  | .str a, .str b => decide (a = b)
  | _, _ => false

/-- String の Range のブロックなしの組み込みのメソッド（`evalSend` が呼ぶ）。Enumerable の本体に渡すもの（`to_a`・`first`・
`last`・`map` など）は `frangeFallback` で先に分ける。 -/
def srangeSend (lo hi : RangeEnd) (x : Bool) (f : String) (vs : List Value) : Except Error Value :=
  match f, vs with
  | "begin", [] => .ok lo.toValue
  | "end", [] => .ok hi.toValue
  | "exclude_end?", [] => .ok (.bool x)
  | "to_s", [] => .ok (.str (Value.frange lo hi x).toS)
  | "inspect", [] =>
    match lo.inspect?, hi.inspect? with
    | some a, some b => .ok (.str (a ++ (if x then "..." else "..") ++ b))
    | _, _ => .error (.outOfModel "inspect of a String Range with a character that is not printable")
  | "cover?", [v] | "===", [v] => (srangeCover lo hi x v).map .bool
  | "eql?", [.frange c d y] => .ok (.bool (rangeEndEql lo c && rangeEndEql hi d && x == y))
  | "eql?", [.range ..] => .ok (.bool false)
  | "include?", [v] | "member?", [v] => (srangeInclude lo hi x v).map .bool
  -- `range_min`: 始まりのない Range は RangeError。ほかは `lo <=> hi` が正か、端を含まずに 0 なら nil、そうでなければ始まり
  | "min", [] =>
    match lo, hi with
    | .nil, _ => .error (.exc "RangeError" "cannot get the minimum of beginless range")
    | .str a, .str b =>
      let c := charsCmp a.toList b.toList
      .ok (if 0 < c || (c == 0 && x) then .nil else .str a)
    | _, _ => .ok lo.toValue
  -- `range_max`: 終わりのない Range は RangeError。端を含まなければ Enumerable#max（要素を順に作って最大のもの。始まりのない
  -- Range は RangeError）。含めば `lo <=> hi` が正なら nil、そうでなければ終わり
  | "max", [] =>
    match lo, hi with
    | _, .nil => .error (.exc "RangeError" "cannot get the maximum of endless range")
    | .nil, _ =>
      if x then .error (.exc "RangeError" "cannot get the maximum of beginless range with custom comparison method")
      else .ok hi.toValue
    | .str a, .str b =>
      if x then do pure (strsMax (← (← strWalkInit a (some b) x).toList strWalkCap))
      else .ok (if 0 < charsCmp a.toList b.toList then .nil else .str b)
    | _, _ => .error (.outOfModel "Range#max on a String Range")
  -- `sum` は Enumerable#sum（0 に String を足して TypeError か、始まりのない Range は TypeError）。`frangeSumE` と同じ例外にする
  | "sum", [] => .error (frangeIterErr lo "sum")
  -- `range_size`: 始まりが String なら nil、始まりのない Range は TypeError
  | "size", [] => if lo = .nil then .error (.exc "TypeError" "can't iterate from NilClass") else .ok .nil
  -- `range_count`: 端のない Range は Infinity、ほかは Enumerable#count（要素の数）
  | "count", [] =>
    match lo, hi with
    | .str a, .str b => do pure (.int (← (← strWalkInit a (some b) x).toList strWalkCap).length)
    | _, _ => .ok (.float Float.Model.inf)
  -- `count(v)`: Enumerable#count（要素を順に作り `e == v` の数。要素は String なので、String でない値とは等しくない）。
  -- 端のない Range（CRuby は終わらないか TypeError）と、`v` がオブジェクト（書き換えできる String など）は意味論の対象外
  | "count", [v] =>
    match lo, hi with
    | .str a, .str b =>
      if v.isObj then .error (.outOfModel "String Range#count with an object")
      else do pure (.int ((← (← strWalkInit a (some b) x).toList strWalkCap).filter (fun t => Value.str t == v)).length)
    | _, _ => .error (.outOfModel "count(x) on an endless or beginless String Range")
  | _, _ => .error (.outOfModel s!"Range#{f} with {vs.length} argument(s) on a String Range is not in the semantics")

/-- Float の Range と端のない Range の組み込みのメソッド（ブロックなし。`evalSendMore` が呼ぶ）。String の Range を
`srangeSend` に渡す（定義の場所を `srangeSend` のあとに移した）。 -/
def frangeSend (mode : IntMode) (lo hi : RangeEnd) (x : Bool) (f : String) (vs : List Value) : Except Error Value :=
  -- String の Range は `srangeSend`
  if lo.isStr || hi.isStr then srangeSend lo hi x f vs else
  match f, vs with
  -- `eql?` は端どうしを `eql?` で比べる（`1` と `1.0` は違う。NaN はどれとも違う）
  | "eql?", [.frange c d y] => .ok (.bool (rangeEndEql lo c && rangeEndEql hi d && x == y))
  | "eql?", [.range ..] => .ok (.bool false)
  -- `cover?` に Range を渡すと、その範囲がまるごと入るか（`coverRangeR`）。受け手に端のない側があると、
  -- CRuby の `r_cover_range_p` は nil どうしを `<=>` で比べるので、意味論の対象外にした
  | "cover?", [.range c d y] => if lo = .nil ∨ hi = .nil then .error coverNilErr else .ok (.bool (coverRangeR lo hi x (.int c) (.int d) y))
  | "cover?", [.frange c d y] => if lo = .nil ∨ hi = .nil then .error coverNilErr else .ok (.bool (coverRangeR lo hi x c d y))
  | "include?", [v] | "member?", [v] | "cover?", [v] | "===", [v] => (frangeCover lo hi x v).map .bool
  -- 始まりのない Range の `first` は RangeError、終わりのない Range の `last` は RangeError（`begin`・`end` は nil）
  | "first", [] => if lo = .nil then .error (.exc "RangeError" "cannot get the first element of beginless range") else .ok lo.toValue
  | "begin", [] => .ok lo.toValue
  | "end", [] => .ok hi.toValue
  | "exclude_end?", [] => .ok (.bool x)
  | "min", [] => if lo = .nil then .error (.exc "RangeError" "cannot get the minimum of beginless range") else .ok (frangeMin lo hi x)
  | "max", [] => frangeMax lo hi x
  | "to_s", [] | "inspect", [] => .ok (.str (Value.frange lo hi x).toS)
  -- ブロックなしの `sum`・`count`・`size`
  | "sum", [] => frangeSumE mode lo hi x 0
  | "sum", [.int s] => frangeSumE mode lo hi x s
  | "count", [] => frangeCountE mode lo hi x
  | "size", [] => frangeSizeE mode lo hi x
  -- 終わりのない Range の `to_a`・`entries`（`range_to_a`）。ほかの Range は Enumerable の本体（`frangeFallback`）
  | "to_a", [] | "entries", [] => .error (.exc "RangeError" "cannot convert endless range to an array")
  | _, _ =>
    if rangeIterPlainNames.contains f then .error (frangeIterErr lo f)
    else .error (.outOfModel s!"Range#{f} with {vs.length} argument(s) on a Float Range is not in the semantics")
where
  coverNilErr : Error := .outOfModel "Range#cover?(Range) on a beginless or endless Range"

/-- 数どうしの `v <=> w`: `<`・`>`・`==` で決める（NaN との比較はどれも false なので nil）。 -/
def numCmp (mode : IntMode) (v w : Value) : Except Error Value := do
  let lt ← evalBinOp mode .lt v w
  let gt ← evalBinOp mode .gt v w
  let eq ← evalBinOp mode .eq v w
  if lt.truthy then pure (.int (-1)) else if gt.truthy then pure (.int 1) else if eq.truthy then pure (.int 0) else pure .nil

/-- 組み込みの値の `v <=> w`（docs/decisions/2026-12-02-module-comparable.md）。
- Integer・Float: 相手が数なら -1・0・1（NaN なら nil）。Integer は相手が数でなければ nil（spinelean の Ruby のクラスは `coerce` を定義できない）。
  Float の相手が数でないときは、無限大で相手の `infinite?` を呼ぶ場合があるので意味論の対象外
- String: 相手が String なら辞書順。相手がオブジェクトなら CRuby は相手の `<=>` を呼んで符号を反転するので意味論の対象外、ほかは nil
- Symbol: 相手が Symbol なら名前の辞書順、ほかは nil
- nil・true・false: 同じ値なら 0、ほかは nil（`Object#<=>`） -/
def spaceship (mode : IntMode) (v w : Value) : Except Error Value :=
  match v, w with
  | .int _, .int _ | .int _, .float _ | .float _, .int _ | .float _, .float _ => numCmp mode v w
  | .int n, w =>
    if isNumObj w then
      -- `n <=> r`（Rational の r）は `Rational(n, 1) <=> r`（docs/decisions/2026-12-23-cruby-mismatches.md）
      match ratParts? w with
      | some (rn, rd) =>
        if mode = .spinel ∧ (2 ^ 31 ≤ n.natAbs ∨ 2 ^ 31 ≤ rn.natAbs ∨ 2 ^ 31 ≤ rd.natAbs) then
          .error (.outOfModel "a Rational or Complex part this large in Spinel mode")
        else .ok (.int (if n * rd < rn then -1 else if n * rd = rn then 0 else 1))
      | none => .error (.outOfModel "Integer#<=> with a Complex argument")
    else .ok .nil
  | .float _, _ => .error (.outOfModel "Float#<=> with a non-numeric argument")
  | .str a, .str b => .ok (.int (charsCmp a.toList b.toList))
  | .str _, .obj _ _ | .str _, .ref _ _ => .error (.outOfModel "String#<=> with an object (CRuby calls the other's <=>)")
  | .str _, _ => .ok .nil
  | .sym a, .sym b => .ok (.int (charsCmp a.toList b.toList))
  | .sym _, _ => .ok .nil
  | .nil, .nil => .ok (.int 0)
  | .bool a, .bool b => .ok (if a = b then .int 0 else .nil)
  | .nil, _ | .bool _, _ => .ok .nil
  | v, _ => .error (.outOfModel s!"{v.className}#<=> is not in the semantics")

/-- 組み込みの値への `v.<=>(args)`。引数は1つ。 -/
def spaceshipL (mode : IntMode) (v : Value) : List Value → Except Error Value
  | [w] => spaceship mode v w
  | vs => .error (.exc "ArgumentError" s!"wrong number of arguments (given {vs.length}, expected 1)")

/-! ## 組み込みの値の、CRuby にないメソッドと `respond_to?`（docs/decisions/2026-12-24-out-of-model.md）

意味論が扱わない呼び出し `v.f(vs)` のうち、`f` を CRuby の `v` のクラスが持たないもの（`CoreMethodData.lean` の表にない名前）は
NoMethodError。表にあるもの・private のメソッド（`private method 'puts' called for nil`）・意味論の内部の名前（`%` を含む）と、
標準ライブラリが足しうる名前（`coreLibraryNames`）は、これまでどおり意味論の対象外。 -/

/-- `require` した標準ライブラリが組み込みのクラスに足しうるメソッドの名前（表は何も読み込まない CRuby のもの）。 -/
def coreLibraryNames : List String :=
  ["to_json", "to_yaml", "psych_to_yaml", "pretty_inspect", "pretty_print", "pretty_print_cycle", "pretty_print_inspect",
   "pretty_print_instance_variables", "to_d", "to_digits", "to_bn", "shellescape", "shellsplit", "shelljoin", "to_date",
   "to_datetime", "to_time", "nkf", "iseuc", "isjis", "issjis", "isutf8", "kconv", "tojis", "toeuc", "tosjis", "toutf8",
   "expand_tabs", "prime?", "prime_division", "abbrev", "sample", "expect"]

/-- 組み込みのクラス `c` の値が、CRuby で `f` を持たないと言い切れるか。表にないクラスは false。 -/
def coreLacks (c f : String) : Bool :=
  match coreClassPublic c with
  | some ns => !(f.contains '%' || ns.contains f || coreObjectPublic.contains f || coreObjectPrivate.contains f ||
      coreLibraryNames.contains f)
  | none => false

/-- CRuby にないメソッドの NoMethodError。 -/
def noMethodErr (v : Value) (f : String) : Error := .exc "NoMethodError" s!"undefined method '{f}' for {v.noMethodRecv}"

/-- 組み込みの値 `v` の、意味論のどの場合にもない呼び出し。 -/
def coreMissE (v : Value) (f : String) (vs : List Value) : Except Error Value :=
  let oom : Except Error Value := .error (.outOfModel s!"{v.className}#{f} with {vs.length} argument(s) is not in the semantics")
  let respond (g : String) : Except Error Value :=
    match coreClassPublic v.className with
    | some ns =>
      if ns.contains g || coreObjectPublic.contains g then .ok (.bool true)
      else if coreLacks v.className g || coreObjectPrivate.contains g then .ok (.bool false)
      else oom
    | none => oom
  match f, vs with
  | "respond_to?", [.sym g] | "respond_to?", [.str g] => respond g
  | _, _ => if coreLacks v.className f then .error (noMethodErr v f) else oom

/-- C の `long` に変換する引数（CRuby の `NUM2LONG`）: Float は 0 の方向に切り捨て、数でない組み込みの値は TypeError。
long に収まらない数と、`to_int` を定義しうるオブジェクトは意味論の対象外。 -/
def numToLongE : Value → Except Error Int
  | .int n => if inInt64 n then .ok n else .error (.outOfModel "an index that is not a long")
  | .float x =>
    match floatToIntWith .trunc x with
    | some n => if inInt64 n then .ok n else .error (.outOfModel "a Float index that is not a long")
    | none => .error (.outOfModel "a Float index that is infinite or NaN")
  | .nil => .error (.exc "TypeError" "no implicit conversion from nil to integer")
  | .bool b => .error (.exc "TypeError" s!"no implicit conversion of {b} into Integer")
  | v =>
    if !v.isObj || (match v with | .ref c _ => ["Array", "Hash", "String", "Proc"].contains c | _ => false) then
      .error (.exc "TypeError" s!"no implicit conversion of {v.className} into Integer")
    else .error (.outOfModel s!"an index that is an instance of {v.className}")

/-- Integer に暗黙に変換する引数（CRuby の `rb_to_integer`。`n << w` など）: Float は 0 の方向に切り捨て、数でない組み込みの値は
TypeError。`to_int` を定義しうるオブジェクトは意味論の対象外。 -/
def numToIntE : Value → Except Error Int
  | .nil => .error (.exc "TypeError" "no implicit conversion of nil into Integer")
  | .float x =>
    match floatToIntWith .trunc x with
    | some n => .ok n
    | none => .error (.outOfModel "converting an infinite or NaN Float into an Integer")
  | .int n => .ok n
  -- Spinel は Range を受け取ってしまう
  | .range .. | .frange .. => .error (.outOfModel "converting a Range into an Integer (Spinel accepts it)")
  | v => numToLongE v

/-- String に暗黙に変換する引数（CRuby の `StringValue`）: String でない組み込みの値は TypeError。`to_str` を定義しうるオブジェクトと、
バイト列の String の参照は意味論の対象外。 -/
def strArgE : Value → Except Error String
  | .str t => .ok t
  | .nil => .error (.exc "TypeError" "no implicit conversion of nil into String")
  | .bool b => .error (.exc "TypeError" s!"no implicit conversion of {b} into String")
  | v =>
    if !v.isObj || (match v with | .ref c _ => ["Array", "Hash", "Proc"].contains c | _ => false) then
      .error (.exc "TypeError" s!"no implicit conversion of {v.className} into String")
    else .error (.outOfModel s!"a String argument that is an instance of {v.className}")

/-- 添字の引数が Range なら、その端（省いた端は none）と、端を含まないか。端は `NUM2LONG` で変換する。Range でなければ none。 -/
def idxRange? : Value → Option (Except Error (Option Int × Option Int × Bool))
  | .range a b x => some (.ok (some a, some b, x))
  | .frange lo hi x => some do
    let a ← endE lo
    let b ← endE hi
    pure (a, b, x)
  | _ => none
where
  endE : RangeEnd → Except Error (Option Int)
    | .int n => .ok (some n)
    | .float x => (numToLongE (.float x)).map some
    | .nil => .ok none
    | .str _ => .error (.exc "TypeError" "no implicit conversion of String into Integer")
/-- 単項の演算子のメソッド（docs/decisions/2026-12-07-unary-plus.md。`evalSendMore` の残りが呼ぶ）。
`+x` は Integer・Float・String の `+@` で、値をそのまま返す（String#+@ は凍結した文字列なら複製を返し、そうでなければ自分を返す。
`.str` の値は書き換えられないので、どちらでも同じに見える。文字列のリテラルに直接書いた `+"..."` は `harness/ast.rb` が
`String.new` と同じ形に読み、書き換えできる String を作る。docs/decisions/2026-12-07-mutable-string.md）。`~n` は Integer#~（ビットの反転 `-n - 1`。固定長の範囲の値の反転は範囲に収まる）。
ほかの組は意味論の対象外。`evalSend` の場合の並びに足すと、文字列の場合分けが長くなって既存の証明の展開が重くなるので分けた。 -/
def evalUnary : Value → String → List Value → Except Error Value
  | .int n, "+@", [] => .ok (.int n)
  | .float f, "+@", [] => .ok (.float f)
  | .str s, "+@", [] => .ok (.str s)
  | .int n, "~", [] => .ok (.int (-n - 1))
  -- String#size は length と同じ
  | .str s, "size", [] => .ok (.int s.length)
  | v, f, vs => coreMissE v f vs

/-! ## Integer の問い合わせと割り算の仲間（docs/decisions/2026-12-11-int-queries.md）

CRuby 4.0.4 の numeric.c（`int_pos_p`・`int_neg_p`・`num_nonzero_p`・`int_int_p`・`num_finite_p`・`num_infinite_p`・
`rb_int_succ`・`rb_int_pred`・`rb_int_idiv`・`rb_int_modulo`・`int_remainder`）と numeric.rb の `Integer#ceildiv`
（`-div(0 - other)`）を写した。Spinel モードでは、結果が int64 に収まらなければ RangeError（途中の値は見ない）。
割り算の仲間の引数が Float のものは意味論の対象外、数でない値は `/`・`%` と同じ TypeError。 -/

/-- 割り算の仲間の引数が Integer でないとき: Float は意味論の対象外、ほかは `n / w` と同じ（TypeError）。 -/
def intDivArgErr (mode : IntMode) (f : String) (n : Int) (w : Value) : Except Error Value :=
  match w with
  | .float _ => .error (.outOfModel s!"Integer#{f} with a Float argument is not in the semantics")
  | .obj c _ => .error (.outOfModel s!"Integer#{f} with a {c} argument is not in the semantics")
  | w => evalBinOp mode .div (.int n) w

/-- `n << k`（`>>` は k の符号を変えて渡す）。右へずらすのはあふれない。Spinel モードでは結果が int64 に収まらなければ
RangeError（0 でない n を 64 桁以上ずらすと必ずあふれるので、大きな数を作らずに決める）。CRuby モードは多倍長のまま
（CRuby は幅が大きすぎると NoMemoryError になるが、意味論はメモリの上限を持たない）。 -/
def intShiftE (mode : IntMode) (op : String) (n k : Int) : Except Error Value :=
  if k ≤ 0 then .ok (.int (intShift n k))
  else if mode = .spinel ∧ inInt64 n ∧ n ≠ 0 ∧ 64 ≤ k then .error (.exc "RangeError" s!"integer overflow in {op}")
  else mode.checkArgs op [n] (intShift n k)

/-! Integer#[] の2引数と Range（docs/decisions/2026-12-12-hash-bang-dig.md）。CRuby 4.0.4 の numeric.c の `int_aref2`・`int_aref1`。 -/

/-- `n[b, l]`（`int_aref2`）: `(n >> b) & ((1 << l) - 1)`。`l` が負なら `1 << l` は 0 で、`n >> b` そのもの。 -/
def intAref2 (n b l : Int) : Int := intAnd (intShift n (-b)) (intShift 1 l - 1)

/-- `n[b..e]`・`n[b...e]`（`int_aref1` の両端が Integer の枝）: `b < e` なら `b` から幅 `e - b`（端を含めば ＋1）を取り出し、
`b = e` なら端を含めば `b` 桁目の1つ（含まなければ 0）、`b > e` なら `n >> b`。 -/
def intArefRange (n b e : Int) (x : Bool) : Int :=
  if b < e then intAref2 n b (if x then e - b else e - b + 1)
  else if b = e then (if x then 0 else intBit n b)
  else intShift n (-b)

/-- Integer#[] の結果。Spinel モードで int64 に収まらなければ意味論の対象外（Spinel は C の整数のまま計算して桁を落とす）。 -/
def intArefE (mode : IntMode) (r : Int) : Except Error Value :=
  if mode = .spinel ∧ inInt64 r = false then .error (.outOfModel "Integer#[] whose result does not fit in int64 (Spinel mode)")
  else .ok (.int r)

/-! ## Integer の残りのメソッド（docs/decisions/2026-12-13-int-more.md）

CRuby 4.0.4 の numeric.c・complex.c・rational.c・compar.c（Comparable#between?・clamp）を写した。結果が配列になるもの
（`digits`・`divmod`・`coerce`・`gcdlcm`）と `gcd`・`lcm` は、本体を意味論の式で書いた `intArrMethods`
（docs/decisions/2026-12-13-int-arrays.md）。Rational・Complex を返すものはまだ足していない。 -/

/-- Comparable の比べ方（compar.c の `cmpint`）: `x <=> w` の符号。比べられない（NaN）なら ArgumentError。
相手が数でないものは意味論の対象外（CRuby は相手の `coerce` を呼ぶことがある）。 -/
def numCmpE (mode : IntMode) (x w : Value) : Except Error Int :=
  match x, w with
  | .int _, .int _ | .int _, .float _ | .float _, .int _ | .float _, .float _ =>
    match spaceship mode x w with
    | .ok (.int c) => .ok c
    | .ok _ => .error (.exc "ArgumentError" s!"comparison of {x.className} with {w.toS} failed")
    | .error e => .error e
  | _, _ => .error (.outOfModel s!"{x.className}#between? or clamp with a non-numeric argument")

/-- 数 `x`（Integer か Float）の `x.between?(lo, hi)`（`cmp_between`）: `x < lo` なら hi とは比べずに false。 -/
def numBetweenE (mode : IntMode) (x lo hi : Value) : Except Error Value := do
  let c ← numCmpE mode x lo
  if c < 0 then return .bool false
  let d ← numCmpE mode x hi
  return .bool (decide (d ≤ 0))

/-- 数 `x`（Integer か Float）の `x.clamp(lo, hi)`（`cmp_clamp`）: 両端が nil でなければ先に `lo <=> hi` を確かめる。
`x` が lo と等しければ x（`7.clamp(7.0, 9)` は 7、`2.0.clamp(2, 3)` は 2.0）。nil の端は比べない。 -/
def numClampE (mode : IntMode) (x lo hi : Value) : Except Error Value := do
  let given : Value → Bool := fun | .nil => false | _ => true
  if given lo && given hi then
    let c ← numCmpE mode lo hi
    if 0 < c then throw (.exc "ArgumentError" "min argument must be less than or equal to max argument")
  if given lo then
    let c ← numCmpE mode x lo
    if c = 0 then return x
    if c < 0 then return lo
  if given hi then
    let c ← numCmpE mode x hi
    if 0 < c then return hi
  return x

/-- `x.clamp(range)`（`cmp_clamp` の引数が1つのとき。docs/decisions/2026-12-14-comparable-rest.md）: Range の両端（端がなければ nil）。
終わりのある `...` の Range は ArgumentError「cannot clamp with an exclusive range」（`1...` は終わりがないので使える）。
Range でない引数（CRuby は `rb_range_values` が `begin`・`end` を探してから TypeError）は意味論の対象外。 -/
def clampRangeE (cls : String) : Value → Except Error (Value × Value)
  | .range a b x => if x then .error (.exc "ArgumentError" "cannot clamp with an exclusive range") else .ok (.int a, .int b)
  | .frange a b x =>
    if x && !b.isNil then .error (.exc "ArgumentError" "cannot clamp with an exclusive range") else .ok (a.toValue, b.toValue)
  | _ => .error (.outOfModel s!"{cls}#clamp with one argument that is not a Range")

/-- Rational の値オブジェクト（`Rational#initialize` が作る形と同じ。分子・分母は約分してある）。 -/
def ratObj (n : Int) (d : Int) : Value := .obj "Rational" [("@d", .int d), ("@n", .int n)]

/-- 分数 `n / d` を Rational に（Spinel モードでは int64 に入る範囲だけ）。 -/
def ratResultE (mode : IntMode) (n d : Int) : Except Error Value :=
  match mode with
  | .cruby => .ok (ratObj n d)
  | .spinel =>
    if 2 ^ 63 ≤ d.natAbs ∨ 2 ^ 63 ≤ n.natAbs then .error (.outOfModel "a Rational this large in Spinel mode (int64 numerator and denominator)")
    else .ok (ratObj n d)

/-- `n ** e`・`n.pow(e)`（`rb_int_pow`）。負の e なら Rational `1 / n^|e|`（n が 0 なら ZeroDivisionError、1・-1 なら Integer）。
Spinel モードは結果が int64 に収まらなければ RangeError（2 以上の |n| を 64 乗以上すれば必ずあふれるので、大きな数を作らずに決める）。
CRuby モードで結果が 2^20 ビットを超えそうなものは意味論の対象外（大きすぎる数を計算しない）。 -/
def intPowE (mode : IntMode) (n e : Int) : Except Error Value :=
  if e < 0 ∧ n ≠ 1 ∧ n ≠ -1 then
    if n = 0 then .error (.exc "ZeroDivisionError" "divided by 0")
    else if 2 ^ 20 < intBitLength n * (-e).toNat then .error (.outOfModel "Integer#** whose result is too large")
    else
      -- `1 / n^|e|`。分母を正にする
      let d := n ^ (-e).toNat
      ratResultE mode (if d < 0 then -1 else 1) d.natAbs
  else if n = 0 ∨ n = 1 then .ok (.int (n ^ e.toNat))
  else if n = -1 then .ok (.int (if e % 2 = 0 then 1 else -1))
  else if mode = .spinel ∧ inInt64 n ∧ inInt64 e ∧ 64 ≤ e then .error (.exc "RangeError" "integer overflow in **")
  else if 2 ^ 20 < intBitLength n * e.toNat then .error (.outOfModel "Integer#** whose result is too large")
  else mode.checkArgs "**" [n, e] (n ^ e.toNat)

/-- `b ^ e mod m`（m は 1 以上）を2乗を重ねて計算する。`fuel` は e の桁を1つずつ落とす回数の上限。 -/
def natPowModAux : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, acc => acc
  | fuel + 1, b, e, m, acc =>
    if e = 0 then acc
    else natPowModAux fuel (b * b % m) (e / 2) m (if e % 2 = 1 then acc * b % m else acc)

/-- `n.pow(e, m)`（`rb_int_powm`）: e が負なら RangeError、m が 0 なら ZeroDivisionError。結果は `n ** e % m`（m の符号）。
Integer でない引数は TypeError。 -/
def intPowModE (n : Int) (e m : Value) : Except Error Value :=
  match e, m with
  | .int e, .int m =>
    if e < 0 then .error (.exc "RangeError" "Integer#pow() 1st argument cannot be negative when 2nd argument specified")
    else if m = 0 then .error (.exc "ZeroDivisionError" "divided by 0")
    else
      let k := m.natAbs
      let r : Int := natPowModAux (e.toNat + 1) (n % (k : Int)).toNat e.toNat k (1 % k)
      .ok (.int (if m < 0 ∧ r ≠ 0 then r + m else r))
  | .int _, _ =>
    .error (.exc "TypeError" "Integer#pow() 2nd argument not allowed unless all arguments are integers")
  | _, _ => .error (.exc "TypeError" "Integer#pow() 2nd argument not allowed unless a 1st argument is integer")

/-- `n.fdiv(w)`（`rb_int_fdiv_double`）: 両方を Float にして割る。CRuby は先に最大公約数で割るが、|n|・|w| が 2^53 以下なら
Float にするときに丸めないので結果は同じ。それより大きいものは意味論の対象外。 -/
def intFdivE (n : Int) (w : Value) : Except Error Value :=
  if 2 ^ 53 < n.natAbs then .error (.outOfModel "Integer#fdiv of an Integer larger than 2**53")
  else match w with
    | .int m =>
      if 2 ^ 53 < m.natAbs then .error (.outOfModel "Integer#fdiv by an Integer larger than 2**53")
      else .ok (.float (intToFloat n / intToFloat m))
    | .float y => .ok (.float (intToFloat n / y))
    | w => .error (.outOfModel s!"Integer#fdiv with a {w.className} argument")

/-- 0 以上の m の、b 進数の桁（下の桁から）。0 は `[0]`。`fuel` は桁の数の上限（m + 1 で足りる）。 -/
def natDigitsLE (b : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | fuel + 1, m => if m < b then [m] else (m % b) :: natDigitsLE b fuel (m / b)

/-- 桁の文字（`0`〜`9`、`a`〜`z`）。 -/
def digitCharLower (d : Nat) : Char := if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

/-- `n.to_s(b)`（`rb_int2str`）: b が 2 から 36 でなければ ArgumentError。 -/
def intToSBase (n b : Int) : Except Error Value :=
  if b < 2 ∨ 36 < b then .error (.exc "ArgumentError" s!"invalid radix {b}")
  else
    let ds := (natDigitsLE b.toNat (n.natAbs + 1) n.natAbs).reverse.map digitCharLower
    .ok (.str (String.ofList (if n < 0 then '-' :: ds else ds)))

/-- `Math::PI`（Integer#angle の負の数の値）。 -/
def floatPi : Float.Model := Float.Model.ofBits 0x400921FB54442D18

/-- 倍精度が無限大か。 -/
def isInfF (f : Float.Model) : Bool :=
  match f.unpack with
  | .infinity _ => true
  | _ => false

/-- CRuby の `flodivmod`（numeric.c）の商（Integer にする前の倍精度）。右辺が 0 なら `none`（ZeroDivisionError）。
余りは `floatMod` と同じ値で、符号を合わせるとき（`modNeedsAdjust`）に商から 1 を引く。 -/
def floDivmodQ (cruby : Bool) (x y : Float.Model) : Option Float.Model :=
  if y.isNaN then some y
  else if isZero y then none
  else
    let m := if isZero x || (isInfF y && !isInfF x) then x else cFmod x y
    let d := if isInfF x && !isInfF y then x else cRound ((x - m) / y)
    some (if modNeedsAdjust cruby m y then d - floatOne else d)

/-- `n.div(r)`（Rational の r）: `(n / r).floor`。0 で割ると ZeroDivisionError。 -/
def intDivRatE (mode : IntMode) (n : Int) (rn rd : Int) : Except Error Value :=
  if rn = 0 then .error (.exc "ZeroDivisionError" "divided by 0")
  else mode.checkArgs "div" [n, rd, rn] ((n * rd).fdiv rn)

/-- `n.divmod(w)` の商（`intArrMethods` の `divmod` が `%divmod_q` の名前で呼ぶ。余りは `modulo`）。Integer の w は `div`、
Float の w は `flodivmod` の商を Integer にしたもの（NaN・無限大は FloatDomainError。`div` とは値が違うことがある:
`1.divmod(0.1)` は `[9, 0.09999999999999995]` だが `1.div(0.1)` は 10）。ほかの w は `/` と同じ TypeError。 -/
def intDivmodQE (mode : IntMode) (n : Int) (w : Value) : Except Error Value :=
  match w with
  | .int b => intBinOp mode .div n b
  | .float y =>
    match floDivmodQ (decide (mode = .cruby)) (intToFloat n) y with
    | none => .error (.exc "ZeroDivisionError" "divided by 0")
    | some d => floatToInt mode .trunc d
  | w =>
    match ratParts? w with
    | some (rn, rd) => intDivRatE mode n rn rd
    | none => if isNumObj w then .error (.outOfModel "Integer#divmod with a Complex argument") else evalBinOp mode .div (.int n) w

/-- `x.divmod(w)` の商（Float の受け手。`floatArrMethods` の `divmod` が `%divmod_q` の名前で呼ぶ。余りは `%divmod_r`）。
CRuby の `flo_divmod` と同じく、Integer の w は倍精度にしてから `flodivmod` の商を Integer にする（NaN・無限大は FloatDomainError）。
ほかの w は `/` と同じ TypeError。Spinel も `divmod` には CRuby の `flodivmod` をそのまま写した `sp_flo_divmod` を使うので、
符号の合わせ方は Spinel モードでも CRuby のもの（Spinel の `Float#%` とは違う。`(-3.6e-240).divmod(6.8e-236)` の余りは
`-3.6e-240` だが、Spinel の `-3.6e-240 % 6.8e-236` は `6.8e-236` に近い値）。 -/
def floatDivmodQE (mode : IntMode) (x : Float.Model) (w : Value) : Except Error Value :=
  let q (y : Float.Model) : Except Error Value :=
    match floDivmodQ true x y with
    | none => .error (.exc "ZeroDivisionError" "divided by 0")
    | some d => floatToInt mode .trunc d
  match w with
  | .int b => q (intToFloat b)
  | .float y => q y
  | w => (floatArgE "Float" w).bind q

/-- `x.divmod(w)` の余り（`floatArrMethods` の `divmod` が商の後に `%divmod_r` の名前で呼ぶ）。CRuby の `flodivmod` の余りで、
モードによらず CRuby の符号の合わせ方（`floatMod true`）。0 の w と数でない w は商が先に例外にする。 -/
def floatDivmodRE (mode : IntMode) (x : Float.Model) (w : Value) : Except Error Value :=
  let r (y : Float.Model) : Except Error Value :=
    match floatMod true x y with
    | none => .error (.exc "ZeroDivisionError" "divided by 0")
    | some m => .ok (.float m)
  match w with
  | .int b => r (intToFloat b)
  | .float y => r y
  | w => (floatArgE "Float" w).bind r

/-! ## Float の累乗（docs/decisions/2026-12-15-float-pow.md）

CRuby 4.0.4 の numeric.c の `rb_float_pow`・`fix_pow` と、Spinel の `sp_float_pow` を写した。どちらも C の `pow` を呼ぶので、
値は `floatPowC`（`FloatPowOps.lean`。正しく丸めた値。境目に近い値は意味論の対象外）。 -/

/-- `pow(x, y)` の値。丸めの境目に近くて `pow` の値が決まらなければ意味論の対象外。 -/
def floatPowVal (x y : Float.Model) : Except Error Value :=
  match floatPowC x y with
  | some r => .ok (.float r)
  | none => .error (.outOfModel "Float ** whose exact value is too close to a rounding boundary (C pow may round it either way)")

/-- 負の底で Complex になる指数（NaN と、整数でない有限の値。無限大は整数として扱う: `round(inf) == inf`）。 -/
def floatPowFrac (y : Float.Model) : Bool := y.isNaN || (y.isFinite && !floatIsInt y)

/-- `x ** y`（y は Float。`x` は Float か、Integer を変換した値）。CRuby は負の x と整数でない y を Complex にする
（意味論の対象外）。Spinel（3e1072e301 の `sp_float_pow`）は負の x で y が整数でない（`y != round(y)`。NaN を含み、無限大は含まない）と
`Math::DomainError` にするが、静的な型によっては C の `pow` の NaN になるので、これも意味論の対象外。
ほかは CRuby・Spinel とも C の `pow` の値（2026.10.25 の Spinel は int64 に入らない y を整数でないとみなしていた）。
`mode` は使わないが、呼び出し側の形をそろえるために残す。 -/
def floatPowFloatE (_mode : IntMode) (x y : Float.Model) : Except Error Value :=
  if Float.Model.lt x posZero ∧ floatPowFrac y then
    .error (.outOfModel "Float ** with a negative base and an exponent that is not an integer (a Complex in CRuby)")
  else floatPowVal x y

/-- `x ** w`（`rb_float_pow`）。Integer の w は double に変換する（`2` だけ CRuby は `x * x`）。2^53 以上の Integer は対象外。 -/
def floatPowE (mode : IntMode) (x : Float.Model) (w : Value) : Except Error Value :=
  match w with
  | .int n =>
    if mode = .cruby ∧ n = 2 then .ok (.float (x * x))
    else if n.natAbs < 2 ^ 53 then floatPowVal x (intToFloat n)
    else .error (.outOfModel "Float ** with an Integer exponent of 2**53 or more")
  | .float y => floatPowFloatE mode x y
  -- Rational の指数は `x ** r.to_f`（`rb_num_coerce_bin`。docs/decisions/2026-12-20-semantics-fixes-0-2-0.md）
  | .obj "Rational" fs =>
    match fs.lookup "@n", fs.lookup "@d" with
    | some (.int n), some (.int d) =>
      if 2 ^ 53 < n.natAbs ∨ 2 ^ 53 < d.natAbs then .error (.outOfModel "Rational#to_f of a numerator or denominator larger than 2**53")
      else floatPowFloatE mode x (intToFloat n / intToFloat d)
    | _, _ => .error (.outOfModel "Float ** with a malformed Rational")
  | .obj "Complex" _ => .error (.outOfModel "** with a Complex exponent")
  | w => evalBinOp mode .div (.float x) w

/-- `n ** y`・`n.pow(y)`（y は Float。CRuby の `fix_pow`）。CRuby は y が 0 なら 1.0、n が 0 なら y < 0 で無限大・ほかは 0.0
（y が NaN でも）、n が 1 なら 1.0。Spinel（`sp_int_pow_float`）は n が 0 で y が NaN なら 0.0、ほかは `pow((double)n, y)`。
CRuby の Bignum の n は意味論の対象外。 -/
def intPowFloatE (mode : IntMode) (n : Int) (y : Float.Model) : Except Error Value :=
  match mode with
  | .cruby =>
    if !isFixnum n then .error (.outOfModel "Bignum ** Float")
    else if isZero y then .ok (.float one)
    else if n = 0 then .ok (.float (if Float.Model.lt y posZero then Float.Model.inf else posZero))
    else if n = 1 then .ok (.float one)
    else floatPowFloatE mode (intToFloat n) y
  | .spinel => if n = 0 ∧ y.isNaN then .ok (.float posZero) else floatPowFloatE mode (intToFloat n) y

/-! ### Integer・Float のメソッドに Rational・Complex を渡したとき（docs/decisions/2026-12-20-semantics-fixes-0-2-0.md）

CRuby は Integer・Float の `**`・`fdiv`・`div` に Rational・Complex を渡すと、相手の `coerce` で揃えてから計算する
（`rb_num_coerce_bin`。`case` の数のパターンの `===` は `num_equal` で `相手 == 自分`）。二項演算子と違って `binopD` を通らないので、
値オブジェクトの中身を読んで同じ値をここで計算する。Rational を返す場合（`2 ** 2r` など）と Complex の指数は意味論の対象外。 -/

/-- `x == Rational(n, d)`（x は Integer か Float。ほかの値は false）。 -/
def numEqRatE (mode : IntMode) (x : Value) (n d : Int) : Except Error Value :=
  match x with
  | .int k => .ok (.bool (decide (d = 1 ∧ n = k)))
  | .float f => (ratToFloatE n d).bind fun r => evalBinOp mode .eq (.float f) (.float r)
  -- String・Symbol のパターン（`when "a"`）の `===` は、数でない相手なら false
  | _ => .ok (.bool false)

/-- `x === w`（x は Integer か Float、w は Rational か Complex の値オブジェクト）。CRuby は `w == x`。
Rational・Complex でなければ `none`。 -/
def numObjEq? (mode : IntMode) (x w : Value) : Option (Except Error Value) :=
  match w with
  | .obj "Rational" _ =>
    match ratParts? w with
    | some (n, d) => some (numEqRatE mode x n d)
    | none => some (.error (.outOfModel "Rational#== with a malformed Rational"))
  | .obj "Complex" fs =>
    match fs.lookup "@im", fs.lookup "@re" with
    | some (.int 0), some re =>
      match ratParts? re with
      | some (n, d) => some (numEqRatE mode x n d)
      | none => some (evalBinOp mode .eq x re)
    | some (.int _), some _ => some (.ok (.bool false))
    | _, _ => some (.error (.outOfModel "Complex#== with a part that is not an Integer"))
  | _ => none

/-- `n.fdiv(r)`（Rational の r。`Rational(n, 1).fdiv(r)`）: r が 0 なら `n.to_f / 0.0`、ほかは `(n / r).to_f`。 -/
def intFdivRatE (n : Int) (rn rd : Int) : Except Error Value :=
  if rn = 0 then
    if 2 ^ 53 < n.natAbs then .error (.outOfModel "Integer#fdiv of an Integer larger than 2**53")
    else .ok (.float (intToFloat n / intToFloat 0))
  else
    let p := n * rd
    let g := (Int.gcd p rn : Int)
    let s : Int := if rn < 0 then -1 else 1
    (ratToFloatE (s * p / g) (s * rn / g)).map .float

/-- `x ** r`（x は 0・1 でない Integer か Float、r は Rational。CRuby は分母が 1 でない r なら `x.to_f ** r.to_f`）。
分母が 1 の r と、Integer の 0・1 の累乗は Rational を返すので意味論の対象外。 -/
def numPowRatE (mode : IntMode) (x : Value) (rn rd : Int) : Except Error Value :=
  match x with
  | .float f => (ratToFloatE rn rd).bind (floatPowFloatE mode f)
  | .int n =>
    if rd = 1 ∨ n = 0 ∨ n = 1 then .error (.outOfModel "Integer ** Rational that returns a Rational")
    else if 2 ^ 53 < n.natAbs then .error (.outOfModel "Integer ** Rational of an Integer larger than 2**53")
    else (ratToFloatE rn rd).bind (floatPowFloatE mode (intToFloat n))
  | _ => .error (.outOfModel "** with a Rational exponent")

/-- Integer・Float の `**`・`pow`・`fdiv`・`div` の、Rational・Complex の引数（それ以外は `none`）。 -/
def numObjArgE? (mode : IntMode) (x : Value) (f : String) (w : Value) : Option (Except Error Value) :=
  match w with
  | .obj "Rational" _ | .obj "Complex" _ =>
    match ratParts? w, f, x with
      | some (rn, rd), "**", _ | some (rn, rd), "pow", _ => some (numPowRatE mode x rn rd)
      | some (rn, rd), "fdiv", .int n => some (intFdivRatE n rn rd)
      | some (rn, rd), "div", .int n => some (intDivRatE mode n rn rd)
      | none, "**", _ | none, "pow", _ => some (.error (.outOfModel "** with a Complex exponent"))
      | _, _, _ => none
  | _ => none

/-- Integer の値の、`evalSend` の場合の並びにないメソッド。ほかは `evalUnary`。 -/
def intSendMore (mode : IntMode) (n : Int) : String → List Value → Except Error Value
  -- Spinel は Rational を int64 の組、Complex の部分を double で持つ（docs/decisions/2026-12-15-rational-complex.md）。
  -- Spinel モードでは、計算の途中で int64 をあふれるか double で正確でなくなるかもしれない値を意味論の対象外にする:
  -- `n.%spinel_small(b)` は |n| < 2^b、`n.%spinel_pow_small(k, b)` は |n|^k < 2^b でなければ対象外（CRuby モードでは nil）
  | "%spinel_small", [.int b] =>
    match mode with
    | .cruby => .ok .nil
    | .spinel => if n.natAbs < 2 ^ b.toNat then .ok .nil else .error (.outOfModel "a Rational or Complex part this large in Spinel mode")
  | "%spinel_pow_small", [.int k, .int b] =>
    match mode with
    | .cruby => .ok .nil
    | .spinel =>
      if k ≤ 64 ∧ n.natAbs ^ k.toNat < 2 ^ b.toNat then .ok .nil
      else .error (.outOfModel "a Rational power this large in Spinel mode")
  -- Spinel モードか（`Complex#**` の手順を分ける。docs/decisions/2026-12-22-complex-pow-arg.md）
  | "%spinel", [] => .ok (.bool (decide (mode = .spinel)))
  | "positive?", [] => .ok (.bool (decide (0 < n)))
  | "negative?", [] => .ok (.bool (decide (n < 0)))
  | "nonzero?", [] => .ok (if n = 0 then .nil else .int n)
  | "integer?", [] => .ok (.bool true)
  | "finite?", [] => .ok (.bool true)
  | "infinite?", [] => .ok .nil
  | "succ", [] => mode.checkArgs "+" [n] (n + 1)
  | "pred", [] => mode.checkArgs "-" [n] (n - 1)
  | "div", [.int b] => intBinOp mode .div n b
  | "modulo", [w] => if isNumObj w then intModObjE mode n w else evalBinOp mode .mod (.int n) w
  | "remainder", [.int b] => if b = 0 then .error (.exc "ZeroDivisionError" "divided by 0") else mode.checkArgs "%" [n, b] (n.tmod b)
  | "ceildiv", [.int b] => if b = 0 then .error (.exc "ZeroDivisionError" "divided by 0") else mode.checkArgs "/" [n, b] (-((-n).fdiv b))
  -- ビット演算（docs/decisions/2026-12-11-int-bits.md、`IntBitOps.lean`）
  | "&", [.int b] => .ok (.int (intAnd n b))
  | "|", [.int b] => .ok (.int (intOr n b))
  | "^", [.int b] => .ok (.int (intXor n b))
  | "<<", [.int k] => intShiftE mode "<<" n k
  | ">>", [.int k] => intShiftE mode ">>" n (-k)
  | "[]", [.int i] => .ok (.int (intBit n i))
  | "[]", [.int b, .int l] => intArefE mode (intAref2 n b l)
  | "[]", [.range b e x] => intArefE mode (intArefRange n b e x)
  | "[]", [.frange (.int b) .nil _] => intArefE mode (intShift n (-b))
  | "[]", [.frange .nil (.int e) x] =>
    if e < 0 then .ok (.int 0)
    else if intAnd n (intShift 1 (if x then e else e + 1) - 1) = 0 then .ok (.int 0)
    else .error (.exc "ArgumentError" "The beginless range for Integer#[] results in infinity")
  | "bit_length", [] => .ok (.int (intBitLength n))
  | "allbits?", [.int b] => .ok (.bool (intAnd n b == b))
  | "anybits?", [.int b] => .ok (.bool (intAnd n b != 0))
  | "nobits?", [.int b] => .ok (.bool (intAnd n b == 0))
  -- docs/decisions/2026-12-13-int-more.md
  | "magnitude", [] => mode.checkArgs "abs" [n] (n.natAbs : Int)
  | "next", [] => mode.checkArgs "+" [n] (n + 1)
  | "ord", [] | "to_i", [] | "to_int", [] | "numerator", [] | "real", [] | "conj", [] | "conjugate", [] => .ok (.int n)
  | "denominator", [] => .ok (.int 1)
  | "imag", [] | "imaginary", [] => .ok (.int 0)
  | "real?", [] => .ok (.bool true)
  | "angle", [] | "arg", [] | "phase", [] => .ok (if n < 0 then .float floatPi else .int 0)
  | "abs2", [] => mode.checkArgs "*" [n] (n * n)
  -- CRuby の Fixnum（-2^62 以上 2^62 未満）は 8、Bignum は |n| を表すのに要るバイトの数
  | "size", [] => .ok (.int (if -2 ^ 62 ≤ n ∧ n < 2 ^ 62 then 8 else ((intBitLength n.natAbs + 7) / 8 : Nat)))
  | "eql?", [w] => .ok (.bool (match w with | .int m => decide (n = m) | _ => false))
  | "between?", [lo, hi] => numBetweenE mode (.int n) lo hi
  | "clamp", [lo, hi] => numClampE mode (.int n) lo hi
  | "clamp", [r] => do let (lo, hi) ← clampRangeE "Integer" r; numClampE mode (.int n) lo hi
  | "**", [.int e] | "pow", [.int e] => intPowE mode n e
  -- docs/decisions/2026-12-15-float-pow.md
  | "**", [.float y] | "pow", [.float y] => intPowFloatE mode n y
  | "pow", [e, m] => intPowModE n e m
  | "fdiv", [w] => (numObjArgE? mode (.int n) "fdiv" w).getD (intFdivE n w)
  | "to_s", [.int b] => intToSBase n b
  | "%divmod_q", [w] => intDivmodQE mode n w
  | f, [w] =>
    match numObjArgE? mode (.int n) f w with
    | some r => r
    | none =>
      if f = "div" ∨ f = "remainder" ∨ f = "ceildiv" ∨ f = "**" ∨ f = "pow" then intDivArgErr mode f n w
      else if f = "&" ∨ f = "|" ∨ f = "^" then .error (coerceErr w "Integer")
      else if f = "<<" ∨ f = ">>" then (numToIntE w).bind fun k => intShiftE mode f n (if f = "<<" then k else -k)
      else evalUnary (.int n) f [w]
  | f, vs => evalUnary (.int n) f vs

/-! ## Float の問い合わせと割り算の仲間（docs/decisions/2026-12-11-float-queries.md）

CRuby 4.0.4 の numeric.c（`flo_abs`・`flo_zero_p`・`flo_positive_p`・`flo_negative_p`・`flo_is_finite_p`・`flo_is_infinite_p`・
`flo_is_nan_p`・`flo_next_float`・`flo_prev_float`・`flo_quo`・`flo_mod`）と、Float が Numeric から受け継ぐもの
（`num_nonzero_p`・`num_int_p`・`num_abs2`・`num_div`・`num_remainder`）を写した。Integer にするもの（`div`・`to_int`）は
`floor`・`to_i` と同じく、NaN と無限大は FloatDomainError、Spinel モードで int64 に収まらなければ RangeError。 -/

/-- `x.div(w)`（`num_div`）: w が 0（`0`・`0.0`・`-0.0`）なら ZeroDivisionError、そうでなければ `(x / w).floor`。
数でない w は `/` と同じ TypeError。 -/
def floatDivE (mode : IntMode) (x : Float.Model) (w : Value) : Except Error Value :=
  match w.toFloat? with
  | some b => if isZero b then .error (.exc "ZeroDivisionError" "divided by 0") else floatToInt mode .floor (x / b)
  | none => (floatArgE "Float" w).bind fun b =>
    if isZero b then .error (.exc "ZeroDivisionError" "divided by 0") else floatToInt mode .floor (x / b)

/-- `x.remainder(w)`。CRuby は `num_remainder`: `z = x % w` が 0 でなく、x と w の符号が逆なら `z - w`（w が無限大の Float なら x）。
符号は `x < 0`・`w > 0` などの比較で決める（`-0.0` と NaN はどちらでもない）。`z - w` は丸めるので、w が x よりずっと大きいと
`(-4.5).remainder(4.0e25)` が `0.0` になる。Spinel は C の `fmod(x, w)`（`sp_fremainder`。w が 0 なら ZeroDivisionError）で、
こちらは `-4.5`（ドキュメントの `x - w * (x / w).truncate` と同じ）。数でない w はどちらも `%` と同じ TypeError。 -/
def floatRemainderNumE (mode : IntMode) (x : Float.Model) (w : Value) : Except Error Value :=
  match mode, w.toFloat? with
  | .spinel, some y =>
    if y.isNaN then .ok (.float y)
    else if isZero y then .error (.exc "ZeroDivisionError" "divided by 0")
    else .ok (.float (cFmod x y))
  | _, _ =>
  match evalBinOp mode .mod (.float x) w, w.toFloat? with
  | .ok (.float z), some y =>
    if isZero z then .ok (.float z)
    else if (Float.Model.lt x posZero && Float.Model.lt posZero y) || (Float.Model.lt posZero x && Float.Model.lt y posZero) then
      (match w with
       | .float _ => if y.isInf then .ok (.float x) else .ok (.float (z - y))
       | _ => .ok (.float (z - y)))
    else .ok (.float z)
  | r, _ => r

/-- `x.remainder(w)`。Rational の w は `floatArgE` で Float にしてから計算する（`num_remainder` の `z - w` も Float の引き算になる）。 -/
def floatRemainderE (mode : IntMode) (x : Float.Model) (w : Value) : Except Error Value :=
  if isNumObj w then (floatArgE "Float" w).bind fun y => floatRemainderNumE mode x (.float y)
  else floatRemainderNumE mode x w

/-! ## Float の残りのメソッド（docs/decisions/2026-12-13-float-more.md）

CRuby 4.0.4 の numeric.c（`flo_eql`・`flo_truncate`・`flo_ndigits`）・complex.c（`float_arg`）・rational.c（`rb_float_numerator`・
`rb_float_denominator`）・compar.c（Comparable#between?・clamp）を写した。結果が配列になるもの（`divmod`・`coerce`・`rect`・`polar`）は
`floatArrMethods`（docs/decisions/2026-12-13-float-arrays.md）。Rational・Complex を返すもの、`**` はまだ足していない。 -/

/-- `x.numerator`（`num = true`）・`x.denominator`。NaN と無限大は自分と 1。
Spinel（3e1072e301 の `sp_float_numerator`・`sp_float_denominator`）は、分子を int64 で返すので、分子が int64 の外
（`2^63` 以上か `-2^63` 未満）の `numerator` は `RangeError`（CRuby は多倍長の整数）。`denominator` は整数の Float なら分子によらず 1、
約分した分母が `2^63` 以上（`|x| < 2^-62` くらいの小さな値）なら `RangeError`（CRuby は多倍長の整数）。 -/
def floatRatPartE (mode : IntMode) (num : Bool) (x : Float.Model) : Except Error Value :=
  match floatRat x with
  | none => .ok (if num then .float x else .int 1)
  | some (n, d) =>
    let r : Value := .int (if num then n else d)
    match mode with
    | .cruby => .ok r
    | .spinel =>
      if (if num then n < -(2 ^ 63) ∨ 2 ^ 63 ≤ n else 2 ^ 63 ≤ d) then .error (.exc "RangeError" "Rational out of sp_int range")
      else .ok r

/-- 桁数 `nd` の `round`・`floor`・`ceil`・`truncate`。`truncate` は符号のビットが立っていれば `ceil`、そうでなければ `floor`
（`flo_truncate`。NaN はどちらでも同じ値）。 -/
def floatDigitsE (mode : IntMode) (f : String) (x : Float.Model) (nd : Int) : Except Error Value :=
  if f = "round" then floatRoundN mode x nd
  else if f = "floor" then floatFloorCeilN mode false x nd
  else if f = "ceil" then floatFloorCeilN mode true x nd
  else floatFloorCeilN mode (floatSignBit x) x nd

/-- 桁数を受け取る丸めのメソッド。 -/
def floatDigitsNames : List String := ["round", "floor", "ceil", "truncate"]

/-! ### Float の `to_r`・`rationalize` と、Complex の `abs`・`arg` の部品（docs/decisions/2026-12-16-complex-polar-float-rat.md）

`Float#to_r` は正確な分数、`rationalize`（引数なし）は `rb_flt_rationalize`、`%hypot`・`%atan2` は C の `hypot`・`atan2`
（`FloatRatOps.lean`。真の値が丸めの境目から 1/8 ULP（`atan2` は 1/16 ULP）より近いときは意味論の対象外）。
Spinel モードでは Rational が int64 の組なので、分子・分母が 2^63 以上になるものは意味論の対象外。 -/

/-- `x.to_r`。NaN と無限大は FloatDomainError。 -/
def floatToRatE (mode : IntMode) (x : Float.Model) : Except Error Value :=
  match floatRat x with
  | none => .error (.exc "FloatDomainError" (floatDomainMsg x))
  | some (n, d) => ratResultE mode n d

/-- `x.rationalize`（引数なし）。 -/
def floatRationalizeE (mode : IntMode) (x : Float.Model) : Except Error Value :=
  if x.isFinite then
    match FloatRat.rationalize x with
    | some (n, d) => ratResultE mode n d
    | none => .error (.outOfModel "Float#rationalize that does not finish")
  else .error (.exc "FloatDomainError" (floatDomainMsg x))

/-! #### `rationalize(eps)`（docs/decisions/2026-12-17-rationalize-eps.md）

CRuby 4.0.4 の `float_rationalize`・`rb_flt_rationalize_with_prec`・`nurat_rationalize`。eps は Integer・Float・Rational だけ
（ほかの値は `f_abs` が `abs` を呼ぶので意味論の対象外）。Integer の `rationalize(eps)` は eps を使わない（`integer_rationalize`）。 -/

/-- 分子・分母 `p / q`（`nurat_rationalize_internal` の結果）を約分し、`neg` なら符号を変えて Rational に。 -/
def ratSimplestE (mode : IntMode) (neg : Bool) (ends : FloatRat.RatEnds) : Except Error Value :=
  match FloatRat.simplestEnds ends with
  | .ok p q =>
    if 0 < q then
      let r := FloatRat.Q.mk' p q.toNat
      ratResultE mode (if neg then -r.n else r.n) r.d
    else .error (.outOfModel "rationalize(eps) whose continued fraction has a non-positive denominator")
  | .domain a => .error (.exc "FloatDomainError" (floatDomainMsg a))
  | .stuck => .error (.outOfModel "rationalize(eps) that does not finish (or meets a Bignum partial quotient)")

/-- Float `x`（0 以上か NaN）の区間の端 `x - |eps|`・`x + |eps|`（Float の演算。`rb_float_minus`・`rb_float_plus`）。
Integer の eps は Fixnum だけ（`(double)` で変換。0 なら端は x のまま）、Rational は `to_f`（`nurat_coerce`）。 -/
def floatEpsEnds? (x : Float.Model) : Value → Option FloatRat.RatEnds
  | .int e =>
    if e = 0 then some (.float x x)
    else if isFixnum e then
      let ef := intToFloat (e.natAbs : Int)
      some (.float (x - ef) (x + ef))
    else none
  | .float f => some (.float (x - f.abs) (x + f.abs))
  | v => (ratParts? v).map (fun (n, d) =>
      let ef := intFdivDouble (n.natAbs : Int) d.toNat
      .float (x - ef) (x + ef))

/-- `x.rationalize(eps)`（`float_rationalize`）: 負なら符号を外して求め、分子の符号を戻す。端が等しければ `to_r`。 -/
def floatRationalizeEpsE (mode : IntMode) (x : Float.Model) (e : Value) : Except Error Value :=
  let neg := Float.Model.lt x posZero
  let x' := if neg then -x else x
  match floatEpsEnds? x' e with
  | none => .error (.outOfModel "Float#rationalize with an argument other than an Integer (Fixnum), a Float or a Rational")
  | some ends =>
    if ends.same then
      match floatRat x' with
      | none => .error (.exc "FloatDomainError" (floatDomainMsg x'))
      | some (n, d) => ratResultE mode (if neg then -n else n) d
    else ratSimplestE mode neg ends

/-- Rational `r`（0 以上）の区間の端 `r - |eps|`・`r + |eps|`（`rb_rational_minus`・`rb_rational_plus`）: Integer・Rational の
eps なら正確な分数、Float なら `r.to_f`（`nurat_to_double`）との Float の演算。 -/
def ratEpsEnds? (r : FloatRat.Q) : Value → Option FloatRat.RatEnds
  | .int e =>
    let q := FloatRat.Q.ofInt (e.natAbs : Int)
    some (.exact (FloatRat.Q.sub r q) (FloatRat.Q.add r q))
  | .float f =>
    let x := intFdivDouble r.n r.d
    some (.float (x - f.abs) (x + f.abs))
  | v => (ratParts? v).map (fun (n, d) =>
      let q := FloatRat.Q.mk' (n.natAbs : Int) d.toNat
      .exact (FloatRat.Q.sub r q) (FloatRat.Q.add r q))

/-- `Rational(n, d).rationalize(eps)`（`nurat_rationalize`）: 端が等しければ自分（eps が 0）、負なら符号を外して求め、分子の符号を戻す。 -/
def ratRationalizeEpsE (mode : IntMode) (n d : Int) (e : Value) : Except Error Value :=
  let neg := n < 0
  match ratEpsEnds? (FloatRat.Q.mk' (n.natAbs : Int) d.toNat) e with
  | none => .error (.outOfModel "Rational#rationalize with an argument other than an Integer, a Float or a Rational")
  | some ends => if ends.same then .ok (ratObj n d) else ratSimplestE mode neg ends

/-- `hypot(x, y)`（Complex の部分は有限の Float）。 -/
def floatHypotE (x y : Float.Model) : Except Error Value :=
  match FloatRat.hypot x y with
  | some r => .ok (.float r)
  | none => .error (.outOfModel "Complex#abs whose exact value is too close to a rounding boundary (libm may round it either way)")

/-- `π / 2`。 -/
def floatHalfPi : Float.Model := Float.Model.ofBits 0x3FF921FB54442D18

/-- `atan2(y, x)`（有限の値）。 -/
def floatAtan2E (y x : Float.Model) : Except Error Value :=
  let neg := floatSignBit y
  let sgn (r : Float.Model) : Float.Model := if neg then -r else r
  if isZero y then .ok (.float (if floatSignBit x then sgn floatPi else y))
  else if isZero x then .ok (.float (sgn floatHalfPi))
  else
    match FloatRat.atan2Nz y x with
    | some r => .ok (.float r)
    | none => .error (.outOfModel "Complex#arg whose exact value is too close to a rounding boundary (libm may round it either way)")

/-- Float の値の、`evalSend` の場合の並びにないメソッド。ほかは `evalUnary`。 -/
def floatSendMore (mode : IntMode) (x : Float.Model) : String → List Value → Except Error Value
  | "abs", [] | "magnitude", [] => .ok (.float x.abs)
  | "zero?", [] => .ok (.bool (isZero x))
  | "positive?", [] => .ok (.bool (Float.Model.lt posZero x))
  | "negative?", [] => .ok (.bool (Float.Model.lt x posZero))
  | "nonzero?", [] => .ok (if isZero x then .nil else .float x)
  | "integer?", [] => .ok (.bool false)
  | "finite?", [] => .ok (.bool x.isFinite)
  | "infinite?", [] => .ok (if x.isInf then .int (if Float.Model.lt x posZero then -1 else 1) else .nil)
  | "nan?", [] => .ok (.bool x.isNaN)
  | "abs2", [] => .ok (.float (x * x))
  | "to_int", [] => floatToInt mode .trunc x
  | "next_float", [] => .ok (.float (floatNextUp x))
  | "prev_float", [] => .ok (.float (floatNextDown x))
  | "fdiv", [w] | "quo", [w] => evalBinOp mode .div (.float x) w
  | "modulo", [w] => evalBinOp mode .mod (.float x) w
  | "div", [w] => floatDivE mode x w
  | "remainder", [w] => floatRemainderE mode x w
  -- docs/decisions/2026-12-15-float-pow.md
  | "**", [w] => floatPowE mode x w
  -- docs/decisions/2026-12-13-float-arrays.md（`divmod` の商）
  | "%divmod_q", [w] => floatDivmodQE mode x w
  | "%divmod_r", [w] => floatDivmodRE mode x w
  -- docs/decisions/2026-12-13-float-more.md
  | "eql?", [w] => .ok (.bool (match w with | .float y => ordEq (cmpFloat x y) | _ => false))
  | "between?", [lo, hi] => numBetweenE mode (.float x) lo hi
  | "clamp", [lo, hi] => numClampE mode (.float x) lo hi
  | "clamp", [r] => do let (lo, hi) ← clampRangeE "Float" r; numClampE mode (.float x) lo hi
  | "real", [] | "conj", [] | "conjugate", [] => .ok (.float x)
  | "imag", [] | "imaginary", [] => .ok (.int 0)
  | "real?", [] => .ok (.bool true)
  | "angle", [] | "arg", [] | "phase", [] =>
    .ok (if x.isNaN then .float x else if floatSignBit x then .float floatPi else .int 0)
  | "numerator", [] => floatRatPartE mode true x
  | "denominator", [] => floatRatPartE mode false x
  -- docs/decisions/2026-12-16-complex-polar-float-rat.md
  | "to_r", [] => floatToRatE mode x
  | "%rationalize", [] => floatRationalizeE mode x
  | "%rationalize", [e] => floatRationalizeEpsE mode x e
  | "%hypot", [.float y] => floatHypotE x y
  | "%atan2", [.float w] => floatAtan2E x w
  | "truncate", [.int nd] => floatDigitsE mode "truncate" x nd
  -- 桁数の Float は `NUM2INT` で 0 の方向に切り捨てる（NaN・無限大は対象外）。ただし `round` が有理数の経路
  -- （`rb_flo_round_by_rational`）に入ると、CRuby は元の Float の桁数を読み直して TypeError（not an integer）にする
  | f, [.float d] =>
    if floatDigitsNames.contains f then
      match floatToIntWith .trunc d with
      | some nd =>
        if f = "round" ∧ mode = .cruby ∧ usesRationalRound x nd then .error (.exc "TypeError" "not an integer")
        else floatDigitsE mode f x nd
      | none => .error (.outOfModel s!"Float#{f} with a non-finite digits argument")
    else evalUnary (.float x) f [.float d]
  | f, vs => evalUnary (.float x) f vs

/-! ## String と Symbol の問い合わせと新しい String を返すメソッド（docs/decisions/2026-12-11-string-queries.md）

CRuby 4.0.4 の string.c を写した（部品は `StrQueryOps.lean`）。レシーバが ASCII でない文字を含むとき、文字の単位で CRuby と同じに
なるメソッド（`strUtf8Names`）のほかは意味論の対象外。String の引数は ASCII でなくてもよい
（docs/decisions/2026-12-17-utf8-strings.md・2026-12-17-utf8-args.md・2026-12-18-utf8-case-inspect.md）。String でない引数は、CRuby が TypeError にするものも含めて意味論の対象外にする
（書き換えできる String（`.ref`）の引数は `evalSend` まで読まれずに届くことがあるので、TypeError と決めつけない）。 -/

/-- String の `clamp` の端: 端がない（nil）なら `some none`、String なら `some (some 文字)`、ほかは none。 -/
def strClampEnd : Value → Option (Option (List Char))
  | .nil => some none
  | .str t => some (some t.toList)
  | _ => none

/-- 文字の並び `cs`（値は `s`）の `clamp`（`cmp_clamp`）。端 `a`・`b` は none なら比べない。 -/
def strClampE (cs : List Char) (s : String) (a b : Option (List Char)) : Except Error Value :=
  let mk (r : List Char) : Except Error Value := .ok (.str (String.ofList r))
  match a, b with
  | some a, some b =>
    if 0 < charsCmp a b then .error (.exc "ArgumentError" "min argument must be less than or equal to max argument")
    else if charsCmp cs a < 0 then mk a else if 0 < charsCmp cs b then mk b else .ok (.str s)
  | some a, none => if charsCmp cs a < 0 then mk a else .ok (.str s)
  | none, some b => if 0 < charsCmp cs b then mk b else .ok (.str s)
  | none, none => .ok (.str s)

/-- `strSendMore` が扱うメソッドの名前（ほかの名前は `strSendMore` を通さずに `evalUnary` へ）。 -/
def strQueryNames : List String :=
  ["strip", "lstrip", "rstrip", "chomp", "chop", "capitalize", "swapcase", "squeeze", "chr", "to_str", "intern",
   "bytesize", "ascii_only?", "getbyte", "slice", "ljust", "rjust", "center", "eql?", "===", "casecmp", "casecmp?",
   "start_with?", "end_with?", "delete_prefix", "delete_suffix", "index", "rindex", "between?", "clamp", "[]",
   -- docs/decisions/2026-12-12-string-edits.md
   "count", "delete", "tr", "tr_s", "sub", "gsub", "match?", "byteindex", "byterindex", "byteslice"]

/-- `symSendMore` が扱うメソッドの名前。 -/
def symQueryNames : List String :=
  ["upcase", "downcase", "succ", "next", "capitalize", "swapcase", "empty?", "name", "id2name", "===", "casecmp",
   "casecmp?", "between?", "clamp", "start_with?", "end_with?", "[]", "slice", "intern",
   -- docs/decisions/2026-12-15-string-unpack.md
   "encoding",
   -- docs/decisions/2026-12-15-ary-set-keys.md: Symbol・nil・true・false の `eql?` は同一性（`rb_obj_equal`）。どれも即値なので値の等しさ
   "eql?"]

/-- 引数がどれも String なら、その文字の並び（ASCII でない文字も含む。docs/decisions/2026-12-17-utf8-args.md）。 -/
def strArgChars? : List Value → Option (List (List Char))
  | [] => some []
  | .str t :: vs => (strArgChars? vs).map (t.toList :: ·)
  | _ :: _ => none

/-- `ljust`・`rjust`・`center` の引数（幅と、省略すれば `" "` の詰め物）。 -/
def strJustE (which : Nat) (cs : List Char) : List Value → Except Error Value
  | [.int w] => .ok (.str (String.ofList (charsJust which cs w [' '])))
  | [.int w, .str p] =>
    if p.isEmpty then .error (.exc "ArgumentError" "zero width padding")
    else .ok (.str (String.ofList (charsJust which cs w p.toList)))
  | vs => .error (.outOfModel s!"String#ljust/rjust/center with {vs.length} argument(s) of these classes is not in the semantics")

/-- 位置を返すメソッドの値（見つからなければ nil）。 -/
def optIdx : Option Nat → Value
  | some i => .int i
  | none => .nil

/-- 文字の集合の指定（`count`・`delete`・`squeeze`・`strip` などの引数）を読んで `k` に渡す。`\` の書き方は意味論の対象外、
誤った範囲（`"c-a"`）は ArgumentError。 -/
def withSels (ts : List (List Char)) (k : List (Bool × List Char) → Except Error Value) : Except Error Value :=
  if ts.any (·.contains '\\') then .error (.outOfModel "a character set with a backslash escape")
  else match parseSels ts with
    | .ok ss => k ss
    | .error m => .error (.exc "ArgumentError" m)

/-- `tr(src, repl)`・`tr_s(src, repl)` の値（`squeeze` なら `tr_s`）。repl が空なら `delete(src)` と同じ。 -/
def strTrE (squeeze : Bool) (cs src repl : List Char) : Except Error Value :=
  if src.contains '\\' ∨ repl.contains '\\' then .error (.outOfModel "String#tr with a backslash escape")
  else if repl = [] then withSels [src] (fun ss => .ok (.str (String.ofList (cs.filter (fun c => !selsMem ss c)))))
  else
    match parseSel src, trExpand repl with
    | .ok (neg, sx), .ok rx =>
      .ok (.str (String.ofList (if squeeze then charsTrSqueeze neg sx rx none cs else charsTr neg sx rx cs)))
    | .error m, _ | _, .error m => .error (.exc "ArgumentError" m)

/-- 文字列で探す位置（`byteindex`・`byterindex`。ASCII なので `index`・`rindex` と同じ）。 -/
def strFindE (rev : Bool) (cs : List Char) (t : String) (p : Int) : Except Error Value :=
  if !isAscii t then .error (.outOfModel "String#byteindex with a non-ASCII string")
  else .ok (optIdx (if rev then charsRindex cs t.toList p else charsIndex cs t.toList p))

/-- `strMiscSend` が扱うメソッドの名前（docs/decisions/2026-12-13-string-misc.md）。 -/
def strMiscNames : List String := ["dump", "dedup", "encode", "scrub", "valid_encoding?", "unpack1", "encoding", "%mut",
  -- docs/decisions/2026-12-22-unicode-normalize.md
  "unicode_normalize", "unicode_normalized?"]

/-- 意味論の文字列の UTF-8 のバイト（`unpack` が読む）。 -/
def strBytes (s : String) : List Nat := s.toUTF8.data.toList.map (·.toNat)

/-- `bytes`・`each_byte` が渡す値: UTF-8 のバイト（ASCII の文字列では文字の番号。`StrBlockLemmas.lean` の `strByteVals_ascii`）。 -/
def strByteVals (s : String) : List Value := (strBytes s).map (fun (b : Nat) => Value.int b)

/-- `unpack` の例外。 -/
def unpackErrE : UnpackErr → Error
  | .arg m => .exc "ArgumentError" m
  | .range m => .exc "RangeError" m
  | .oom m => .outOfModel m

/-- `unpack` が取り出した String に置ける文字: 印字できる ASCII と、名前のある制御文字 `\a \b \t \n \v \f \r \e`。
ASCII-8BIT の String の `inspect` は、名前のない制御文字を `"\x00"` と書き、UTF-8 の String は `"\u0000"` と書くので、
そのほかの文字を含むものは `.str` にできない（`chrShown` と同じ文字）。 -/
def unpackShown (b : Nat) : Bool := chrShown b

/-- `unpack` が取り出した値（docs/decisions/2026-12-15-string-unpack.md）。取り出した String は ASCII-8BIT か US-ASCII だが、
印字できる ASCII と名前のある制御文字だけの中身なら `encoding` のほかは UTF-8 の String と同じに振る舞う（2026-12-15 に
CRuby 4.0.4 で確かめた）ので `.str` にする。ほかのバイトを含む String と、2^63 以上の整数（Spinel モードの int64 に
収まらない）は意味論の対象外。 -/
def unpackVal : UnpackItem → Except Error Value
  | .int n => if n < 2 ^ 63 then .ok (.int n) else .error (.outOfModel "String#unpack of an integer of 2**63 or more")
  | .bin xs =>
    if xs.all unpackShown then .ok (.str (String.ofList (xs.map Char.ofNat)))
    else .error (.outOfModel "String#unpack of a binary string with a non-ASCII byte or a control character without a name")
  | .pad => .ok .nil

/-- `s.unpack(t)` の配列の要素。例外が起きたら例外（それより前の値は捨てる）。 -/
def strUnpackE (s t : String) : Except Error (List Value) :=
  match unpackRun (strBytes s) (strBytes t) with
  | (_, some e) => .error (unpackErrE e)
  | (xs, none) => xs.mapM unpackVal

/-- `s.unpack1(t)`: 最初に取り出した値（数の足りない整数の書式の nil は数えない）。値を取り出す前に例外が起きたら例外、
何も取り出さなければ nil（CRuby の `UNPACK_1` は最初の値で返るので、その後ろの書式は読まない）。 -/
def strUnpack1E (s t : String) : Except Error Value :=
  let (xs, e) := unpackRun (strBytes s) (strBytes t)
  match xs.find? (· != .pad), e with
  | some x, _ => unpackVal x
  | none, some e => .error (unpackErrE e)
  | none, none => .ok .nil

/-- ブロックつきの `s.unpack(t) { |v| ... }` がブロックに渡す値（数の足りない整数の書式の nil は渡さない）。
例外が起きる書式は、それより前の値を渡してから例外になるので意味論の対象外（`none`）。 -/
def strUnpackItems (s t : String) : Option (List Value) :=
  match unpackRun (strBytes s) (strBytes t) with
  | (xs, none) => match (xs.filter (· != .pad)).mapM unpackVal with
    | .ok vs => some vs
    | .error _ => none
  | (_, some _) => none

/-- `unicode_normalize`・`unicode_normalize!`・`unicode_normalized?` の引数（docs/decisions/2026-12-22-unicode-normalize.md）。
省けば NFC。`:nfc`・`:nfd`・`:nfkc`・`:nfkd` のほかの Symbol と String（`"nfc"` も）は ArgumentError。ただし ASCII だけの文字列は、
US-ASCII（`Integer#to_s` などの結果）なら CRuby は引数を調べずに自分を返し、意味論は US-ASCII と UTF-8 を区別しないので対象外。 -/
def normFormE (s : String) (vs : List Value) : Except Error NormForm :=
  let bad (n : String) : Except Error NormForm :=
    if isAscii s then .error (.outOfModel "String#unicode_normalize of an ASCII-only string with an invalid form (UTF-8 or US-ASCII)")
    else .error (.exc "ArgumentError" s!"Invalid normalization form {n}.")
  match vs with
  | [] => .ok .nfc
  | [.sym n] => match NormForm.ofName? n with
    | some f => .ok f
    | none => bad n
  | [.str n] => bad n
  | _ => .error (.outOfModel "String#unicode_normalize with an argument that is not a Symbol or a String")

/-- 文字の符号化にかかわる String のメソッド（docs/decisions/2026-12-13-string-misc.md）。意味論の文字列はいつも正しい UTF-8
（Lean の `String`）なので、`valid_encoding?` は真、`scrub` は直すところがなく複製、`encode`（引数なしか `"UTF-8"`。
`Encoding.default_internal` は nil）は複製。`dedup` は凍結した同じ中身（意味論の `.str` は書き換えられない）。
`dump` は `strDump`。ほかの引数は意味論の対象外。 -/
def strMiscSend (s : String) (f : String) (vs : List Value) : Except Error Value :=
  match f, vs with
  | "dump", [] => .ok (.str (strDump s))
  | "dedup", [] => .ok (.str s)
  | "encode", [] | "encode", [.str "UTF-8"] => .ok (.str s)
  | "scrub", [] | "scrub", [.str _] => .ok (.str s)
  | "valid_encoding?", [] => .ok (.bool true)
  | "%mut", [] => .ok (.bool false)
  | "unpack1", [.str t] => strUnpack1E s t
  -- docs/decisions/2026-12-19-byte-strings.md: ASCII でない文字を含む文字列は UTF-8。ASCII だけの文字列は、CRuby ではリテラルなら
  -- UTF-8、`Integer#to_s` などが作れば US-ASCII で、意味論は区別しないので対象外
  | "encoding", [] =>
    if isAscii s then .error (.outOfModel "String#encoding of an ASCII-only string (UTF-8 or US-ASCII)")
    else .ok (encodingVal "UTF-8")
  | "unicode_normalize", vs => (normFormE s vs).map fun n => .str (if isAscii s then s else strNormalize n s)
  | "unicode_normalized?", vs => (normFormE s vs).map fun n => .bool (isAscii s || strNormalize n s == s)
  | f, vs => .error (.outOfModel s!"String#{f} with {vs.length} argument(s) of these classes is not in the semantics")

/-- `strSendMore` のうち、ASCII でない文字を含むレシーバ（UTF-8）でも CRuby と同じ結果になるもの
（文字を単位にするものと、バイトを UTF-8 で数えるもの。docs/decisions/2026-12-17-utf8-strings.md。harness/utf8_check.rb が確かめる）。
ほかのメソッドは、レシーバが ASCII でなければ意味論の対象外。 -/
def strUtf8Names : List String :=
  ["strip", "lstrip", "rstrip", "chomp", "chop", "chr", "to_str", "intern", "bytesize", "ascii_only?", "getbyte",
   "slice", "[]", "ljust", "rjust", "center", "eql?", "===",
   -- docs/decisions/2026-12-17-utf8-args.md: 文字の並びで探す・比べる・置き換えるもの。`casecmp` は CRuby でも ASCII の英字だけを
   -- 大文字・小文字の区別なしに比べる
   "start_with?", "end_with?", "delete_prefix", "delete_suffix", "index", "rindex", "between?", "clamp", "casecmp",
   "count", "delete", "squeeze", "tr", "tr_s", "sub", "gsub", "match?",
   -- docs/decisions/2026-12-18-utf8-case-inspect.md: Unicode の大文字・小文字（`UnicodeCaseOps.lean`）
   "capitalize", "swapcase", "casecmp?"]

/-- Range の引数（`idxRange?` の結果）が指す、長さ `n` の文字列の中の位置と長さ。始まりが文字列の外なら none（CRuby の
`rb_range_beg_len` の `err = 0`）。 -/
def strRangeSpan (n : Nat) (r : Option Int × Option Int × Bool) : Option (Int × Int) :=
  match rangeBegLen n r.1 r.2.1 r.2.2 with
  | .ok p => some p
  | .error _ => none

/-- String の `[]`・`slice`・`byteslice` の、Range の引数と Integer でない引数（CRuby 4.0.4 の `rb_str_aref`）。
ほかの呼び出しは `evalUnary`。 -/
def strIdxE (s : String) (f : String) (ws : List Value) : Except Error Value :=
  let cs := s.toList
  let part (i l : Int) : Value := match charsSlice2 cs i l with
    | some r => .str (String.ofList r)
    | none => .nil
  if f = "[]" ∨ f = "slice" ∨ f = "byteslice" then
    match ws with
    | [w] =>
      match idxRange? w with
      | some r => r.map fun r => match strRangeSpan cs.length r with
        | some (b, l) => part b l
        | none => .nil
      | none => match w with
        | .ref "String" _ => evalUnary (.str s) f ws
        | _ => (numToLongE w).map (strIndex s)
    | [i, l] => do pure (part (← numToLongE i) (← numToLongE l))
    | _ => evalUnary (.str s) f ws
  else evalUnary (.str s) f ws

/-- String の値の、`evalSend` の場合の並びにないメソッド。ほかは `evalUnary`。 -/
def strSendMore (s : String) (f : String) (vs : List Value) : Except Error Value :=
  if !isAscii s && !strUtf8Names.contains f then
    .error (.outOfModel s!"String#{f} of a string with a non-ASCII character")
  else
  let cs := s.toList
  let mk (r : List Char) : Except Error Value := .ok (.str (String.ofList r))
  match f, vs with
  | "strip", [] => mk (charsRstrip (charsLstrip cs))
  | "lstrip", [] => mk (charsLstrip cs)
  | "rstrip", [] => mk (charsRstrip cs)
  | "chomp", [] => mk (charsChomp cs)
  | "chop", [] => mk (charsChop cs)
  | "capitalize", [] => if isAscii s then mk (charsCapitalize cs) else mk (ucCapitalize cs)
  | "swapcase", [] => if isAscii s then mk (cs.map swapCaseChar) else mk (cs.flatMap ucSwap)
  | "squeeze", [] => mk (charsSqueeze cs)
  | "chr", [] => mk (cs.take 1)
  | "to_str", [] => .ok (.str s)
  | "intern", [] => .ok (.sym s)
  | "bytesize", [] => .ok (.int s.utf8ByteSize)
  | "ascii_only?", [] => .ok (.bool (isAscii s))
  | "getbyte", [.int i] =>
    let bs := strBytes s
    let j : Int := if i < 0 then i + bs.length else i
    .ok (if 0 ≤ j ∧ j < bs.length then .int (bs.getD j.toNat 0) else .nil)
  | "slice", [.int i] => .ok (strIndex s i)
  -- docs/decisions/2026-12-12-string-edits.md: `s[i, len]`・`slice(i, len)`・`byteslice` と `byteindex`・`byterindex`
  | "byteslice", [.int i] => .ok (strIndex s i)
  | "[]", [.int i, .int l] | "slice", [.int i, .int l] | "byteslice", [.int i, .int l] =>
    .ok (match charsSlice2 cs i l with
      | some r => .str (String.ofList r)
      | none => .nil)
  | "byteindex", [.str t] => strFindE false cs t 0
  | "byteindex", [.str t, .int p] => strFindE false cs t p
  | "byterindex", [.str t] => strFindE true cs t cs.length
  | "byterindex", [.str t, .int p] => strFindE true cs t p
  | "ljust", ws => strJustE 0 cs ws
  | "rjust", ws => strJustE 1 cs ws
  | "center", ws => strJustE 2 cs ws
  | "eql?", [.str t] | "===", [.str t] => .ok (.bool (s == t))
  | "eql?", [w] | "===", [w] =>
    match w with
    | .ref "String" _ => .error (.outOfModel s!"String#{f} with a {w.className}")
    -- ほかの値は `to_str` を持たないので false（ユーザーのクラスにも定義させない）
    | _ => .ok (.bool false)
  | "casecmp", [w] =>
    match w with
    | .str t => .ok (.int (charsCmp (cs.map Char.toLower) (t.toList.map Char.toLower)))
    | .int _ | .float _ | .nil | .bool _ | .sym _ => .ok .nil
    | _ => .error (.outOfModel s!"String#casecmp with a {w.className}")
  | "casecmp?", [w] =>
    match w with
    -- `casecmp?` は Unicode の大文字・小文字の畳み込み（`downcase(:fold)`）で比べる
    | .str t => if isAscii s && isAscii t then .ok (.bool (cs.map Char.toLower == t.toList.map Char.toLower))
      else .ok (.bool (ucCasecmpP cs t.toList))
    | .int _ | .float _ | .nil | .bool _ | .sym _ => .ok .nil
    | _ => .error (.outOfModel s!"String#casecmp? with a {w.className}")
  | "index", [.str t, .int p] | "rindex", [.str t, .int p] =>
    if f = "index" then .ok (optIdx (charsIndex cs t.toList p)) else .ok (optIdx (charsRindex cs t.toList p))
  -- `clamp(range)`: String の Range（端が ASCII の String か nil）だけ（`clampRangeE`）
  | "clamp", [r] =>
    match clampRangeE "String" r with
    | .error e => .error e
    | .ok (lo, hi) =>
      match strClampEnd lo, strClampEnd hi with
      | some a, some b => strClampE cs s a b
      | _, _ => .error (.outOfModel "String#clamp with a Range whose ends are not Strings")
  | f, ws =>
    match strArgChars? ws with
    | none => strIdxE s f ws
    | some ts =>
      match f, ts with
      | "start_with?", ts => .ok (.bool (ts.any (·.isPrefixOf cs)))
      | "end_with?", ts => .ok (.bool (ts.any (·.isSuffixOf cs)))
      | "delete_prefix", [t] => mk (if t.isPrefixOf cs then cs.drop t.length else cs)
      | "delete_suffix", [t] => mk (if t.isSuffixOf cs then cs.take (cs.length - t.length) else cs)
      | "chomp", [t] => mk (charsChompArg cs t)
      | "[]", [t] | "slice", [t] => .ok (if charsHas t cs then .str (String.ofList t) else .nil)
      | "index", [t] => .ok (optIdx (charsIndex cs t 0))
      | "rindex", [t] => .ok (optIdx (charsRindex cs t cs.length))
      | "between?", [a, b] => .ok (.bool (decide (0 ≤ charsCmp cs a ∧ charsCmp cs b ≤ 0)))
      -- docs/decisions/2026-12-12-string-edits.md: 文字の集合を引数にとるもの（集合を並べると共通部分）
      | "count", t :: ts => withSels (t :: ts) (fun ss => .ok (.int (cs.filter (selsMem ss)).length))
      -- 空の String の `delete`・`tr`・`tr_s` は引数を読まずに `""`（誤った範囲でも ArgumentError にならない）
      | "delete", t :: ts =>
        if cs = [] then mk [] else withSels (t :: ts) (fun ss => mk (cs.filter (fun c => !selsMem ss c)))
      | "squeeze", t :: ts => withSels (t :: ts) (fun ss => mk (charsSqueezeIf (selsMem ss) cs))
      | "strip", t :: ts => withSels (t :: ts) (fun ss =>
          mk (((cs.dropWhile (selsMem ss)).reverse.dropWhile (selsMem ss)).reverse))
      | "lstrip", t :: ts => withSels (t :: ts) (fun ss => mk (cs.dropWhile (selsMem ss)))
      | "rstrip", t :: ts => withSels (t :: ts) (fun ss => mk ((cs.reverse.dropWhile (selsMem ss)).reverse))
      | "tr", [a, b] => if cs = [] then mk [] else strTrE false cs a b
      | "tr_s", [a, b] => if cs = [] then mk [] else strTrE true cs a b
      -- 文字列の t を探す（正規表現にしない）。置き換えの `\` は後方参照などの書き方なので意味論の対象外
      | "sub", [t, r] =>
        if r.contains '\\' then .error (.outOfModel "String#sub with a backslash in the replacement")
        else match charsIndex cs t 0 with
          | some i => mk (charsSubAt t r cs i)
          | none => .ok (.str s)
      | "gsub", [t, r] =>
        if r.contains '\\' then .error (.outOfModel "String#gsub with a backslash in the replacement")
        else mk (charsGsub t r cs)
      -- `match?` は String の引数を正規表現にするので、正規表現で特別な文字を含まないものだけ
      | "match?", [t] =>
        if t.any isRegexMeta then .error (.outOfModel "String#match? with a pattern that has a regexp metacharacter")
        else .ok (.bool (charsHas t cs))
      | "clamp", [a, b] =>
        if 0 < charsCmp a b then .error (.exc "ArgumentError" "min argument must be less than or equal to max argument")
        else if charsCmp cs a < 0 then mk a else if 0 < charsCmp cs b then mk b else .ok (.str s)
      | _, _ => evalUnary (.str s) f ws

/-- Symbol の値の、`evalSend` の場合の並びにないメソッド。名前の文字列で `String` の同じメソッドを呼ぶ
（大文字・小文字と `succ` は結果を Symbol に戻す）。引数の Symbol は名前の文字列にして比べる。 -/
def symSendMore (s : String) (f : String) (vs : List Value) : Except Error Value :=
  let symOf (r : Except Error Value) : Except Error Value :=
    match r with
    | .ok (.str t) => .ok (.sym t)
    | r => r
  match f, vs with
  | "upcase", [] | "downcase", [] | "succ", [] | "next", [] =>
    if isAscii s then symOf (evalSend' f)
    else if f = "upcase" then .ok (.sym (String.ofList (s.toList.flatMap ucUpper)))
    else if f = "downcase" then .ok (.sym (String.ofList (s.toList.flatMap ucLower)))
    else .error (.outOfModel s!"Symbol#{f} of a non-ASCII name")
  | "capitalize", [] | "swapcase", [] => symOf (strSendMore s f [])
  | "empty?", [] => .ok (.bool s.isEmpty)
  | "name", [] | "id2name", [] => .ok (.str s)
  -- `Symbol#intern` は自分（`to_sym` と同じ）
  | "intern", [] => .ok (.sym s)
  -- docs/decisions/2026-12-15-string-unpack.md: ASCII だけの名前の Symbol は US-ASCII、ほかは UTF-8（CRuby の `sym_encoding`）
  | "encoding", [] => .ok (encodingVal (if isAscii s then "US-ASCII" else "UTF-8"))
  | "===", [w] | "eql?", [w] => .ok (.bool (w == .sym s))
  | "casecmp", [.sym t] | "casecmp?", [.sym t] => strSendMore s f [.str t]
  | "casecmp", [_] | "casecmp?", [_] => .ok .nil
  | "between?", [.sym a, .sym b] => strSendMore s f [.str a, .str b]
  | "clamp", [.sym a, .sym b] => symOf (strSendMore s f [.str a, .str b])
  | "start_with?", ws | "end_with?", ws => strSendMore s f ws
  | "[]", ws | "slice", ws => strSendMore s "slice" ws
  | f, ws => evalUnary (.sym s) f ws
where
  /-- `upcase`・`downcase`・`succ` は `evalSend` の String の場合と同じ計算（`evalSend` はこの後に定義するので写した）。 -/
  evalSend' (f : String) : Except Error Value :=
    if f = "upcase" then .ok (.str (String.ofList (s.toList.map Char.toUpper)))
    else if f = "downcase" then .ok (.str (String.ofList (s.toList.map Char.toLower)))
    else match strSucc s with
      | some t => .ok (.str t)
      | none => .error strSuccErr

/-- `String#to_f`（`rb_str_to_dbl` の `badcheck` でない形）: 読めるところまで読み、読めなければ 0.0。C の文字列として読むので、
NUL があればそこで終わる。 -/
def strToF (s : String) : Except Error Value :=
  match cstrToDbl isRubySpace false (s.toList.takeWhile (· ≠ '\x00')) with
  | .ok x => .ok (.float x)
  | _ => .error (.outOfModel "String#to_f of a hexadecimal string with more than 53 significant bits")

/-- 数を返す String のメソッド（docs/decisions/2026-12-12-string-edits.md）。Spinel は int64 なので、収まらない値は Spinel モードで
意味論の対象外。 -/
def strNumNames : List String := ["hex", "oct", "to_i", "sum", "to_f", "to_r", "to_c"]


/-- Spinel モードの `String#to_c` で CRuby と同じ値になる文字列か（docs/decisions/2026-12-20-stringio-utf8.md）: 数字・符号・`i`・空白の
並びの後ろが、終わりか、CRuby・Spinel のどちらの読み方でも数を続けない文字（`_ . / e E I j J @` でない）。CRuby の `parse_comp` も
Spinel の `sp_str_to_c` も前から読んでその文字の手前で止まるので、並びだけの文字列と同じ値になる（並びだけの文字列は CRuby と
Spinel で同じに読む）。 -/
def strToCSpinelOk (cs : List Char) : Bool :=
  let pre := cs.takeWhile (fun c => compDigit c || c = '+' || c = '-' || c = 'i' || ratSpace c)
  match cs.drop pre.length with
  | [] => true
  | c :: _ => !(['_', '.', '/', 'e', 'E', 'I', 'j', 'J', '@'].contains c)

/-- `hex`・`oct`・`to_i(base)`・`sum`（bignum.c の `rb_int_parse_cstr`、string.c の `rb_str_sum`）。 -/
def strNumSend (mode : IntMode) (s : String) (f : String) (vs : List Value) : Except Error Value :=
  if !isAscii s then .error (.outOfModel s!"String#{f} of a string with a non-ASCII character")
  else
  let cs := s.toList
  let fit (n : Int) : Except Error Value :=
    match mode with
    | .cruby => .ok (.int n)
    | .spinel => if inInt64 n then .ok (.int n) else .error (.outOfModel s!"String#{f} beyond int64 in Spinel")
  let total : Nat := (cs.map Char.toNat).sum
  -- `sum(bits)`: bits が 0 以下なら和、そうでなければ 2^bits で割った余り（和は 2^64 より小さいので bits が 64 以上なら和）
  let sumBits (b : Int) : Int := if b ≤ 0 ∨ (64 ≤ b ∧ total < 2 ^ 64) then total else total % 2 ^ b.toNat
  match f, vs with
  | "hex", [] => fit (parseInum isRubySpace 16 cs)
  | "oct", [] => fit (parseInum isRubySpace (-8) cs)
  | "to_i", [.int b] =>
    if b = 0 ∨ (2 ≤ b ∧ b ≤ 36) then fit (parseInum isRubySpace b cs)
    else .error (.exc "ArgumentError" s!"invalid radix {b}")
  | "sum", [] => fit (sumBits 16)
  | "sum", [.int b] => fit (sumBits b)
  -- docs/decisions/2026-12-14-kernel-conversions-more.md
  | "to_f", [] => strToF s
  -- docs/decisions/2026-12-16-struct-string-more.md: `to_r`（`parse_rat`。`StrToROps.lean`）。Spinel の Rational は int64 の組
  | "to_r", [] => match strToRat cs with
    | .ok n d => match mode with
      | .cruby => .ok (ratObj n d)
      | .spinel => if n.natAbs < 2 ^ 31 ∧ d < 2 ^ 31 then .ok (ratObj n d)
        else .error (.outOfModel "String#to_r of a Rational that does not fit Spinel's int64 pair")
    | .zeroDiv => .error (.exc "ZeroDivisionError" "divided by 0")
    | .oom => .error (.outOfModel "String#to_r with an exponent that is too large")
  -- docs/decisions/2026-12-16-string-to-c-sub-block.md: `to_c`（`parse_comp`。`StrToCOps.lean`）。Spinel（固定版）の `to_c` は
  -- `I`・`j`・`_`・小数・分数の読み方が CRuby と違うので、Spinel モードでは数字・符号・`i`・空白だけの文字列で、部分が int64 に
  -- 入るものに限る
  | "to_c", [] =>
    let part : CompNum → Value
      | .int n => .int n
      | .flt x => .float x
      | .rat n d => ratObj n d
    match strToComp cs with
    | .ok re im =>
      let v : Value := .obj "Complex" [("@im", part im), ("@re", part re)]
      match mode, re, im with
      | .cruby, _, _ => .ok v
      | .spinel, .int a, .int b =>
        if strToCSpinelOk cs ∧ inInt64 a ∧ inInt64 b then .ok v
        else .error (.outOfModel "String#to_c in Spinel mode of a string whose leading digits, signs, i and spaces go on with one of _ . / e E I j J @")
      | .spinel, _, _ => .error (.outOfModel "String#to_c in Spinel mode of a string whose leading digits, signs, i and spaces go on with one of _ . / e E I j J @")
    | .zeroDiv => .error (.exc "ZeroDivisionError" "divided by 0")
    | .oom => .error (.outOfModel "String#to_c of a polar form")
  | f, vs => evalUnary (.str s) f vs

/-- nil・true・false のメソッドの続き（docs/decisions/2026-12-12-hash-methods.md）: `&`・`|`・`^`・`===` と nil の `to_i`・`to_f`。 -/
def nilBoolQueryNames : List String := ["&", "|", "^", "===", "eql?", "to_i", "to_f"]

/-- nil の `&`・`|`・`^`・`===`・`eql?`・`to_i`・`to_f`（`NilClass` の nil_and・nil_or・nil_xor と、`Kernel#===` は `rb_equal`）。 -/
def nilSendMore (f : String) (vs : List Value) : Except Error Value :=
  match f, vs with
  | "&", [_] => .ok (.bool false)
  | "|", [x] => .ok (.bool x.truthy)
  | "^", [x] => .ok (.bool x.truthy)
  | "===", [x] | "eql?", [x] => .ok (.bool (decide (x = .nil)))
  | "to_i", [] => .ok (.int 0)
  | "to_f", [] => .ok (.float posZero)
  | f, vs => evalUnary .nil f vs

/-- true・false の `&`・`|`・`^`・`===`・`eql?`（`TrueClass`・`FalseClass` の true_and ほか。`===` は同じ真偽値か）。 -/
def boolSendMore (b : Bool) (f : String) (vs : List Value) : Except Error Value :=
  match f, vs with
  | "&", [x] => .ok (.bool (b && x.truthy))
  | "|", [x] => .ok (.bool (b || x.truthy))
  | "^", [x] => .ok (.bool (b != x.truthy))
  | "===", [x] | "eql?", [x] => .ok (.bool (decide (x = .bool b)))
  | f, vs => evalUnary (.bool b) f vs

/-! ### Integer の Range の問い合わせの続き（docs/decisions/2026-12-12-range-methods.md） -/

/-- `(a..b).eql?(v)`（CRuby 4.0.4 の `range_eql`）: v が Range で、両端が `eql?` で等しく、端を含むかが同じ。Integer の端と
Float・nil の端は `eql?` で等しくならないので、Float の Range・端のない Range（`frange`）とは等しくない。 -/
def rangeEql (a b : Int) (x : Bool) : Value → Bool
  | .range c d y => a == c && b == d && x == y
  | _ => false

/-- `(a..b).count(v)`（Enumerable#count に値を渡す形。`count_i` は要素ごとに `要素 == v`）: Integer の v は範囲に入れば 1。
Integer と `==` で等しくならない値（String・Symbol・nil・true・false・Range）は 0。Float の v と、`==` を定義しうるオブジェクトは
意味論の対象外。 -/
def rangeCountArg (a b : Int) (x : Bool) : Value → Except Error Value
  | .int n => .ok (.int (if decide (a ≤ n) && (if x then decide (n < b) else decide (n ≤ b)) then 1 else 0))
  | .float _ => .error (.outOfModel "Range#count with a Float")
  | v => if v.isObj then .error (.outOfModel "Range#count with an object") else .ok (.int 0)

/-- 端 `s`・`e` の範囲が空か（CRuby の `empty_region_p` を Integer の端で写したもの）。 -/
def emptyRegion (s e : Int) (excl : Bool) : Bool := decide (e < s) || (excl && decide (s = e))

/-- `(a..b).overlap?(c..d)`（CRuby 4.0.4 の `range_overlap`）を Integer の端で写したもの: 自分の始まりから相手の終わりまでと、
相手の始まりから自分の終わりまでのどちらかが空なら false。始まりが同じなら true。どちらかの範囲が空なら false。 -/
def rangeOverlapInt (a b : Int) (x : Bool) (c d : Int) (y : Bool) : Bool :=
  if emptyRegion a d y || emptyRegion c b x then false
  else if a = c then true
  else !(emptyRegion a b x || emptyRegion c d y)

/-- `(a..b).overlap?(v)`: v が Integer の Range なら `rangeOverlapInt`。Range でなければ TypeError（メッセージは CRuby のもの）。
Float の端・端のない Range（`frange`）とオブジェクトは意味論の対象外。 -/
def rangeOverlap (a b : Int) (x : Bool) : Value → Except Error Value
  | .range c d y => .ok (.bool (rangeOverlapInt a b x c d y))
  | .frange _ _ _ => .error (.outOfModel "Range#overlap? with a Range whose ends are not Integers")
  | v => if v.isObj then .error (.outOfModel "Range#overlap? with an object")
    else .error (.exc "TypeError" s!"wrong argument type {v.className} (expected Range)")

/-! ## Math の sqrt・exp・log・log2（docs/decisions/2026-12-15-math-functions.md）

`harness/ast.rb` は `Math.sqrt(x)` などを `nil.%math("sqrt", x)` に読む。値は `MathOps`（C の関数を正しく丸めた値。
`exp`・`log`・`log2` は丸めの境目に近ければ意味論の対象外）。 -/

/-- Math の関数の引数。Float はそのまま、Integer は Float にする（2^53 を超える Integer は CRuby が別の経路を通るので対象外）。
nil・true・false・String は TypeError（`can't convert C into Float`）。 -/
def mathArg : Value → Except Error Float.Model
  | .float x => .ok x
  | .int n =>
    if -(2 ^ 53 : Int) ≤ n ∧ n ≤ 2 ^ 53 then .ok (intToFloat n)
    else .error (.outOfModel "Math function of an Integer beyond 2**53")
  | .nil => .error (.exc "TypeError" "can't convert nil into Float")
  | .bool true => .error (.exc "TypeError" "can't convert true into Float")
  | .bool false => .error (.exc "TypeError" "can't convert false into Float")
  | .str _ => .error (.exc "TypeError" "can't convert String into Float")
  | v => .error (.outOfModel s!"Math function of {v.className}")

/-! ### Math の sin・cos・frexp・ldexp と引数2つの log（docs/decisions/2026-12-15-math-module.md。数値の計算は MathTrigOps.lean） -/

/-- 丸めが決まらなかった結果は意味論の対象外。 -/
def mathRes (f : String) : Option Float.Model → Except Error Value
  | some r => .ok (.float r)
  | none => .error (.outOfModel s!"Math.{f} whose exact value is too close to a rounding boundary (libm may round it either way)")

/-- `Math.atan`・`asin`・`acos`（docs/decisions/2026-12-21-math-tan-atan-asin-acos.md）。NaN は NaN、±0 は atan・asin で ±0・acos で π/2、
atan の ±∞ は ±π/2。asin・acos は `|x| > 1`（±∞ を含む）が定義域の外、`|x| = 1` は ±π/2・0.0・π。ほかは `MathInvTrigOps.lean` と
`FloatRat.atan2Nz`（`atan(x) = atan2(x, 1)`）の、余白（atan は 1/16 ULP、asin・acos は 1/8 ULP）つきで正しく丸めた値。 -/
def mathInvTrig (f : String) (x : Float.Model) : Except Error Value :=
  let dom : Error := .exc "Math::DomainError" s!"Numerical argument is out of domain - {f}"
  let sgn (r : Float.Model) : Float.Model := if floatSignBit x then -r else r
  match x.unpack with
  | .notANumber => .ok (.float Float.Model.nan)
  | .infinity _ => if f = "atan" then .ok (.float (sgn floatHalfPi)) else .error dom
  | .zero _ => .ok (.float (if f = "acos" then floatHalfPi else x))
  | .finite _ m e _ =>
    if f = "atan" then mathRes f (FloatRat.atan2Nz x (Float.Model.ofNat 1))
    else match absCmpOne m e with
      | .gt => .error dom
      | .eq => .ok (.float (if f = "asin" then sgn floatHalfPi else if floatSignBit x then floatPi else posZero))
      | .lt => mathRes f (if f = "asin" then MathInv.asinLt x else MathInv.acosLt x)

/-- 双曲線関数・`cbrt`・`log10`・`log1p`・`expm1`・`erf`・`erfc`・`gamma`・`lgamma`（docs/decisions/2026-12-22-math-libm-rest.md。計算は
`MathLibmOps.lean`）。glibc の計算の結果が真の値を正しく丸めた値と同じになる引数だけ値を決める。`Math.lgamma(x)` は
`[nil.%math("lgamma", x), nil.%math("%lgamma_sign", x)]`（`frexp` と同じ読み方）。 -/
def mathLibmE (f : String) (x : Float.Model) : Except Error Value :=
  let unknown : Error := .outOfModel s!"Math.{f} whose value depends on how libm rounds"
  if f = "%lgamma_sign" then
    match Libm.lgammaSign x with
    | some s => .ok (.int s)
    | none => .error unknown
  else if Libm.names.contains f then
    match Libm.call f x with
    | .val r => .ok (.float r)
    | .domain => .error (.exc "Math::DomainError" s!"Numerical argument is out of domain - {f}")
    | .unknown => .error unknown
  else .error (.outOfModel s!"Math.{f}")

/-- 引数1つの `Math.f(x)` のうち `MathOps` にないもの（x は Float にした値）。`frexp` は
`[nil.%math("frexp", x), nil.%math("%frexp_exp", x)]`（`harness/ast.rb` が読む形。x はローカル変数かリテラルなど）。 -/
def mathSend1 (f : String) (x : Float.Model) : Except Error Value :=
  if f = "sin" then mathRes f (MathFn.sinC x)
  else if f = "cos" then mathRes f (MathFn.cosC x)
  else if f = "frexp" then .ok (.float (MathFn.frexpMant x))
  else if f = "%frexp_exp" then .ok (.int (MathFn.frexpExpC x))
  else if f = "tan" then mathRes f (MathInv.tanC x)
  else if f = "atan" || f = "asin" || f = "acos" then mathInvTrig f x
  else mathLibmE f x

/-- `Math.ldexp` の指数（CRuby の `NUM2INT`。Float は 0 の方向に切り捨て）。 -/
def mathArgInt : Value → Except Error Int
  | .int n =>
    if n < -(2 ^ 31) ∧ isFixnum n then .error (.exc "RangeError" s!"integer {n} too small to convert to 'int'")
    else if 2 ^ 31 ≤ n ∧ isFixnum n then .error (.exc "RangeError" s!"integer {n} too big to convert to 'int'")
    else if isFixnum n then .ok n
    else .error (.outOfModel "Math.ldexp with an exponent outside the Fixnum range")
  | .float x =>
    match floatToIntWith .trunc x with
    | some n => if -(2 ^ 31) ≤ n ∧ n < 2 ^ 31 then .ok n else .error (.outOfModel "Math.ldexp with a Float exponent outside int")
    | none => .error (.outOfModel "Math.ldexp with an infinite or NaN exponent")
  | .nil => .error (.exc "TypeError" "no implicit conversion from nil to integer")
  | .bool b => .error (.exc "TypeError" s!"no implicit conversion of {b} into Integer")
  | v => if v.isObj then .error (.outOfModel "Math.ldexp with an object exponent")
    else .error (.exc "TypeError" s!"no implicit conversion of {v.className} into Integer")

/-- `Math.log(x, b)`（CRuby の `rb_math_log`。Fixnum と Float では `numbits` は 0）: b の定義域を確かめ（x は呼ぶ側が確かめる）、
x が 0 なら b が 0 で NaN・ほかは -Infinity、b が 0 なら -0.0、ほかは `log2(x) / log2(b) + 0.0 / log2(b)`。 -/
def mathLogBase (d b : Float.Model) : Except Error Value :=
  let dom : Error := .exc "Math::DomainError" "Numerical argument is out of domain - log"
  if ordLt (cmpFloat b posZero) then .error dom
  else if isZero d then .ok (.float (if isZero b then Float.Model.nan else -Float.Model.inf))
  else if isZero b then .ok (.float (-posZero))
  else match MathOps.log2 d, MathOps.log2 b with
    | .val ld, .val lb => .ok (.float (ld / lb + posZero / lb))
    | _, _ => .error (.outOfModel "Math.log whose exact value is too close to a rounding boundary (libm may round it either way)")

/-- `Math.hypot(x, y)`（C の `hypot`）。無限大があれば +Infinity、なければ NaN があれば NaN、有限なら `floatHypotE`
（真の値を正しく丸めた値。丸めの境目から 1/8 ULP より近ければ意味論の対象外。docs/decisions/2026-12-16-complex-polar-float-rat.md）。 -/
def mathHypotE (x y : Float.Model) : Except Error Value :=
  if x.isInf || y.isInf then .ok (.float Float.Model.inf)
  else if x.isNaN || y.isNaN then .ok (.float Float.Model.nan)
  else mathRes "hypot" (FloatRat.hypot x y)

/-- `π / 4` と `3π / 4`（CRuby の `math_atan2` が両方とも無限大のときに返す値。`3.0 * M_PI / 4.0` を double で計算したもの）。 -/
def floatQuarterPi : Float.Model := Float.Model.ofBits 0x3FE921FB54442D18
def floatThreeQuarterPi : Float.Model := Float.Model.ofBits 0x4002D97C7F3321D2

/-- `Math.atan2(y, x)`（CRuby 4.0.4 の `math_atan2`）: 両方 0 なら x の符号で y・π・-π、両方無限大なら ±π/4・±3π/4、
NaN があれば NaN、片方だけ無限大なら C の `atan2` の特別な値（x が無限大なら ±0 か ±π、y が無限大なら ±π/2）、
ほかは `FloatRat.atan2Nz`（真の値を正しく丸めた値。境目から 1/16 ULP より近ければ意味論の対象外）。 -/
def mathAtan2E (y x : Float.Model) : Except Error Value :=
  let sgn (r : Float.Model) : Float.Model := if floatSignBit y then -r else r
  if isZero x && isZero y then
    .ok (.float (if !floatSignBit x then y else if !floatSignBit y then floatPi else -floatPi))
  else if x.isNaN || y.isNaN then .ok (.float Float.Model.nan)
  else if x.isInf && y.isInf then .ok (.float (sgn (if floatSignBit x then floatThreeQuarterPi else floatQuarterPi)))
  else if x.isInf then .ok (.float (if floatSignBit x then sgn floatPi else sgn posZero))
  else if y.isInf then .ok (.float (sgn floatHalfPi))
  else if isZero y then .ok (.float (if floatSignBit x then sgn floatPi else y))
  else if isZero x then .ok (.float (sgn floatHalfPi))
  else mathRes "atan2" (FloatRat.atan2Nz y x)

/-- 引数2つの `Math.log(x, b)` と `Math.ldexp(x, n)`。`ldexp` は C の引数の評価の順（右から。`ldexp(Get_Double(x), NUM2INT(n))`、
CRuby 4.0.4 で実測）どおり、指数の変換の例外が先。 -/
def mathSend2 (f : String) (vs : List Value) : Except Error Value :=
  match f, vs with
  | "log", [x, b] => (mathArg x).bind fun d =>
    if ordLt (cmpFloat d posZero) then .error (.exc "Math::DomainError" "Numerical argument is out of domain - log")
    else (mathArg b).bind fun e => mathLogBase d e
  | "ldexp", [x, n] => (mathArgInt n).bind fun k => (mathArg x).bind fun d => .ok (.float (ldexpF d k))
  -- docs/decisions/2026-12-18-math-hypot-atan2.md: どちらも2つ目の引数を先に Float にする（CRuby 4.0.4 で実測）
  | "hypot", [x, y] => (mathArg y).bind fun dy => (mathArg x).bind fun dx => mathHypotE dx dy
  | "atan2", [y, x] => (mathArg x).bind fun dx => (mathArg y).bind fun dy => mathAtan2E dy dx
  | f, vs => .error (.outOfModel s!"Math.{f} with {vs.length} argument(s)")

/-- `Math.f(x)`。 -/
def mathSend (f : String) (v : Value) : Except Error Value :=
  match mathArg v with
  | .error e => .error e
  | .ok x =>
    let r : Option MathOps.Res :=
      if f = "sqrt" then some (MathOps.sqrt x) else if f = "exp" then some (MathOps.exp x)
      else if f = "log" then some (MathOps.log x) else if f = "log2" then some (MathOps.log2 x) else none
    match r with
    | some (.val y) => .ok (.float y)
    | some .domain => .error (.exc "Math::DomainError" s!"Numerical argument is out of domain - {f}")
    | some .unknown => .error (.outOfModel s!"Math.{f} whose exact value is too close to a rounding boundary (libm may round it either way)")
    | none => mathSend1 f x

/-! ### Time のメソッド（docs/decisions/2026-12-16-time-utc.md） -/

/-- `Time.at` の第3引数の単位（1 あたりのナノ秒）。 -/
def timeUnitNs? : String → Option Int
  | "millisecond" => some 1000000
  | "usec" => some 1000
  | "microsecond" => some 1000
  | "nsec" => some 1
  | "nanosecond" => some 1
  | _ => none

/-- `Time.at(sec)`・`Time.at(sec, sub)`・`Time.at(sec, sub, unit)`（Integer の引数だけ。ローカル時間）。 -/
def timeAtE : List Value → Except Error Value
  | [.int s] => .ok (timeVal (s * TimeOps.nsPerSec) false)
  | [.int s, .int sub] => .ok (timeVal (s * TimeOps.nsPerSec + sub * 1000) false)
  | [.int s, .int sub, .sym u] =>
    match timeUnitNs? u with
    | some k => .ok (timeVal (s * TimeOps.nsPerSec + sub * k) false)
    | none => .error (.outOfModel s!"Time.at with the unit {u}")
  | [t] =>
    match timeOf? t with
    | some (ns, u) => .ok (timeVal ns u)
    | none => .error (.outOfModel "Time.at with an argument that is not an Integer or a Time")
  | _ => .error (.outOfModel "Time.at with these arguments")

/-- `Time.utc(年, 月, 日, 時, 分, 秒)`・`Time.gm`（Integer の引数だけ。月・日・時・分・秒は範囲内だけ。後ろは省ける）。 -/
def timeUtcE (args : List Value) : Except Error Value :=
  let ints := args.filterMap (fun | .int n => some n | _ => none)
  if ints.length ≠ args.length ∨ args.isEmpty ∨ 6 < args.length then
    .error (.outOfModel "Time.utc with these arguments")
  else
    let y := ints.getD 0 0
    let m := ints.getD 1 1
    let d := ints.getD 2 1
    let h := ints.getD 3 0
    let mi := ints.getD 4 0
    let s := ints.getD 5 0
    if 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ 31 ∧ 0 ≤ h ∧ h ≤ 23 ∧ 0 ≤ mi ∧ mi ≤ 59 ∧ 0 ≤ s ∧ s ≤ 59 then
      .ok (timeVal (TimeOps.fromCivil y m d h mi s) true)
    else .error (.outOfModel "Time.utc with a field out of range")

/-- `Time#floor`・`ceil`・`round` の丸め（`n` 桁。ナノ秒単位）。 -/
def timeRoundNs (g : String) (ns : Int) (n : Nat) : Int :=
  let unit : Int := 10 ^ (9 - n)
  if g = "floor" then ns - ns % unit
  else if g = "ceil" then (if ns % unit = 0 then ns else ns - ns % unit + unit)
  else (ns + unit / 2) / unit * unit

/-- `Time#+`・`Time#-` に渡す Float の秒をナノ秒にしたもの。CRuby は Float の正確な値（Rational）を足し、Spinel は
ナノ秒に切り捨てて足す（lib/sp_time.c の `sp_time_shift_ns`）ので、正確な値がナノ秒の整数倍のときだけ両者が一致する。
そうでない値と NaN・無限大は `none`。 -/
def timeFloatNs? (f : Float.Model) : Option Int :=
  match floatRat f with
  | some (n, d) => if (n * TimeOps.nsPerSec) % (d : Int) = 0 then some (n * TimeOps.nsPerSec / (d : Int)) else none
  | none => none

/-- Time のメソッド。UTC でない値（`Time.at(n)` のまま）は、時刻帯に依らないメソッドだけ。 -/
def timeSend (mode : IntMode) (g : String) (t : Value) (args : List Value) : Except Error Value :=
  match timeOf? t with
  | none => .error (.outOfModel s!"Time#{g} of a value that is not a Time")
  | some (ns, utc) =>
    let p := TimeOps.parts ns
    let localErr : Except Error Value := .error (.outOfModel s!"Time#{g} in the local time zone")
    let needUtc (v : Value) : Except Error Value := if utc then .ok v else localErr
    let shown (f : TimeOps.Parts → String) : Except Error Value :=
      if !utc then localErr
      else if TimeOps.yearShown p then .ok (.str (f p))
      else .error (.outOfModel s!"Time#{g} of a year outside 0..9999")
    let wd (i : Int) : Except Error Value := needUtc (.bool (decide (p.wday = i)))
    -- Float にする（`to_f`・Time どうしの `-`）。`secs`・`nsec` は秒とナノ秒の部分（`-` は引いたそのまま。nsec は負にもなる）。
    -- CRuby（`rb_time_unmagnify_to_float`）: ナノ秒の合計が fixnum（±2^62）に収まり秒で割り切れれば秒を Float に、
    -- そうでなければナノ秒の合計を Float にしてから 1e9 で割る（大きいときは二重に丸まる）。
    -- Spinel（`sp_time_ns_to_f`）: 秒が ±4611686018 に収まれば合計を Float にして 1e9 で割る（割り切れても同じ）、
    -- 外なら秒の Float にナノ秒の部分を 1e9 で割ったものを足す
    let toFloat (secs nsec : Int) : Except Error Value :=
      let d := secs * TimeOps.nsPerSec + nsec
      match mode with
      | .cruby =>
        if d % TimeOps.nsPerSec = 0 ∧ -4611686018427387904 ≤ d ∧ d < 4611686018427387904 then
          .ok (.float (intToFloat (d / TimeOps.nsPerSec)))
        else .ok (.float (intToFloat d / intToFloat TimeOps.nsPerSec))
      | .spinel =>
        if -4611686018 < secs ∧ secs < 4611686018 then .ok (.float (intToFloat d / intToFloat TimeOps.nsPerSec))
        else .ok (.float (intToFloat secs + intToFloat nsec / intToFloat TimeOps.nsPerSec))
    match g, args with
    | "year", [] => needUtc (.int p.year)
    | "mon", [] | "month", [] => needUtc (.int p.mon)
    | "day", [] | "mday", [] => needUtc (.int p.day)
    | "hour", [] => needUtc (.int p.hour)
    | "min", [] => needUtc (.int p.min)
    | "sec", [] => needUtc (.int p.sec)
    | "wday", [] => needUtc (.int p.wday)
    | "yday", [] => needUtc (.int p.yday)
    | "sunday?", [] => wd 0
    | "monday?", [] => wd 1
    | "tuesday?", [] => wd 2
    | "wednesday?", [] => wd 3
    | "thursday?", [] => wd 4
    | "friday?", [] => wd 5
    | "saturday?", [] => wd 6
    | "to_i", [] | "tv_sec", [] => .ok (.int (ns / TimeOps.nsPerSec))
    | "usec", [] | "tv_usec", [] => .ok (.int (p.nsec / 1000))
    | "nsec", [] | "tv_nsec", [] => .ok (.int p.nsec)
    -- 秒の端数は Rational（docs/decisions/2026-12-20-array-keys.md。約分した分子・分母。`rb_time_subsec`・`time_to_r`）
    | "subsec", [] =>
      if p.nsec = 0 then .ok (.int 0)
      else let g : Int := Int.gcd p.nsec TimeOps.nsPerSec; .ok (ratObj (p.nsec / g) (TimeOps.nsPerSec / g))
    -- Spinel モードでは、Rational の分子・分母が 2^31 以上なら意味論の対象外（Rational を作るときの `%spinel_small` と同じ）
    | "to_r", [] =>
      let g : Int := Int.gcd ns TimeOps.nsPerSec
      if mode = .spinel ∧ 2 ^ 31 ≤ (ns / g).natAbs then .error (.outOfModel "a Rational or Complex part this large in Spinel mode")
      else .ok (ratObj (ns / g) (TimeOps.nsPerSec / g))
    | "to_f", [] => toFloat (ns / TimeOps.nsPerSec) p.nsec
    | "utc?", [] | "gmt?", [] => .ok (.bool utc)
    | "zone", [] => needUtc (.str "UTC")
    | "utc_offset", [] | "gmt_offset", [] | "gmtoff", [] => needUtc (.int 0)
    | "dst?", [] | "isdst", [] => needUtc (.bool false)
    -- `utc`・`gmtime` は受け手を書き換える。UTC の値ならそのまま、そうでなければ（`harness/ast.rb` が受け手が変数でないときは
    -- `%getutc` に読むので）受け手を書き換える呼び出しは対象外
    | "utc", [] | "gmtime", [] =>
      if utc then .ok t else .error (.outOfModel s!"Time#{g} that changes the receiver to UTC")
    | "getutc", [] | "getgm", [] | "%getutc", [] => .ok (timeVal ns true)
    | "to_s", [] => shown TimeOps.toS
    | "inspect", [] => shown TimeOps.inspectStr
    | "ctime", [] | "asctime", [] => shown TimeOps.ctimeStr
    | "iso8601", [] | "xmlschema", [] => shown (fun p => TimeOps.xmlschemaStr p 0)
    | "iso8601", [.int n] | "xmlschema", [.int n] =>
      if n < 0 ∨ 100 < n then .error (.outOfModel s!"Time#{g} with {n} digits") else shown (fun p => TimeOps.xmlschemaStr p n.toNat)
    | "floor", [.int n] | "ceil", [.int n] | "round", [.int n] =>
      if n < 0 then .error (.exc "ArgumentError" "negative ndigits given")
      else if 9 < n then .ok t
      else .ok (timeVal (timeRoundNs g ns n.toNat) utc)
    | "+", [.int k] => .ok (timeVal (ns + k * TimeOps.nsPerSec) utc)
    | "+", [.float f] =>
      match timeFloatNs? f with
      | some k => .ok (timeVal (ns + k) utc)
      | none => .error (.outOfModel "Time#+ with a Float that is not a whole number of nanoseconds")
    | "+", [w] =>
      match timeOf? w with
      | some _ => .error (.exc "TypeError" "time + time?")
      | none => .error (.outOfModel "Time#+ with an argument that is not an Integer")
    | "-", [w] =>
      match timeOf? w with
      | some (ns2, _) =>
        toFloat (ns / TimeOps.nsPerSec - ns2 / TimeOps.nsPerSec) (p.nsec - ns2 % TimeOps.nsPerSec)
      | none =>
        match w with
        | .int k => .ok (timeVal (ns - k * TimeOps.nsPerSec) utc)
        | .float f =>
          match timeFloatNs? f with
          | some k => .ok (timeVal (ns - k) utc)
          | none => .error (.outOfModel "Time#- with a Float that is not a whole number of nanoseconds")
        | _ => .error (.outOfModel "Time#- with an argument that is not an Integer or a Time")
    | "<=>", [w] =>
      match timeOf? w with
      | some (ns2, _) => .ok (.int (match compare ns ns2 with | .lt => -1 | .eq => 0 | .gt => 1))
      | none => .ok .nil
    | "eql?", [w] =>
      match timeOf? w with
      | some (ns2, _) => .ok (.bool (decide (ns = ns2)))
      | none => .ok (.bool false)
    | _, _ => .error (.outOfModel s!"Time#{g} with {args.length} argument(s) is not in the semantics")

/-- `double_as_int64`（CRuby 4.0.4 の range.c）: |d| のビット列を整数にし、d が負なら符号を変える（-0.0 は 0）。
Float の Range の `bsearch` が、Float の順と同じ順の整数で二分探索するのに使う。 -/
def floatAsInt64 (d : Float.Model) : Int :=
  let i : Int := (d.toBits &&& 0x7FFFFFFFFFFFFFFF).toNat
  if Float.Model.lt d posZero then -i else i

/-- `int64_as_double_to_num`（range.c）: `floatAsInt64` の逆。 -/
def int64AsFloat (i : Int) : Float.Model :=
  if i < 0 then -(Float.Model.ofBits (UInt64.ofNat (-i).toNat)) else Float.Model.ofBits (UInt64.ofNat i.toNat)

/-- Float の Range の `bsearch` の端（`rb_Float` してから `double_as_int64`。書かれていない端は、始まりなら -∞、終わりなら +∞）。 -/
def floatAsInt64E (v : Value) (low : Bool) : Except Error Value :=
  match v with
  | .float d => if d.isNaN then .error (.outOfModel "Range#bsearch with a NaN end") else .ok (.int (floatAsInt64 d))
  | .int n => .ok (.int (floatAsInt64 (intToFloat n)))
  | .nil =>
    let inf := Float.Model.ofBits posInfBits
    .ok (.int (floatAsInt64 (if low then -inf else inf)))
  | _ => .error (.outOfModel "Range#bsearch of a Float Range with an end that is not a number")

/-- `evalSend` の残り。StopIteration の `result` と、`next` が使う内部のメソッド。ほかは意味論の対象外。
`evalSend` の `match` に場合を足すと、その展開が重くなるので分けた。 -/
def evalSendMore (mode : IntMode) : Value → String → List Value → Except Error Value
  -- StopIteration#result（`next`・`peek` が最後まで回ったときの `each` の値。`raise StopIteration` なら nil）
  | .exc c m r, f, [] =>
    if f = "result" ∧ c = "StopIteration" then .ok (excResult r)
    -- 値を使う位置の `loop` が使う内部の名前（StopIteration を継承したユーザーのクラスの例外の `result` は nil）
    else if f = "%result" then .ok r
    else excSend0 c m r f
  -- docs/decisions/2026-12-18-catch-throw-method.md: catch の本体（`catchM`）が、捕まえた throw の印に自分のタグ w を渡す。
  -- タグが同じなら throw の値、違えばそのまま投げ直す（外側の catch へ）
  | .exc "%throw" t r, "%catch", [w] => if w = .sym t then .ok r else .error (.exc "%throw" t r)
  | .exc c _ r, f, [w] => excSend1 c r f w
  -- `C.new(m)`（`harness/ast.rb` が組み込みの例外クラスの new を `nil.%exc_new("C", m)` に読む。m を省けば nil）
  | .nil, "%exc_new", [.str c, w] =>
    match excMsg? c w with
    | some m => .ok (.exc c m .nil)
    | none => .error (.outOfModel s!"{c}.new with a message other than nil, a String, an Integer or a Symbol")
  | .nil, "%exc", .str op :: vs => excOp op vs
  -- docs/decisions/2026-12-18-catch-throw-method.md: `throw` の本体（`throwM`）。1つ目はタグを受け止める catch がいま動いているか。
  -- 動いていれば throw の印（Ruby の例外クラスではないので rescue では捕まらず、ensure は動く）、なければ UncaughtThrowError
  | .nil, "%throw_raise", [.bool b, .sym t, v] =>
    if b then .error (.exc "%throw" t v)
    else match symInspect? t with
      | some i => .error (.exc "UncaughtThrowError" s!"uncaught throw {i}")
      | none => .error (.outOfModel "uncaught throw of a Symbol that inspect quotes")
  | .nil, "%throw_raise", [_, _, _] => .error (.outOfModel "throw with a tag that is not a Symbol (catch compares tags by identity)")
  | .nil, "%math", [.str f, v] => mathSend f v
  | .nil, "%math", .str f :: vs => mathSend2 f vs
  -- docs/decisions/2026-12-16-time-utc.md: Time の作り方と、Time のメソッド（`timeMethods` の本体が `nil.%time("名前", self, …)` で呼ぶ）
  | .nil, "%time_at", vs => timeAtE vs
  -- docs/decisions/2026-12-17-rationalize-eps.md: `Rational#rationalize(eps)` の本体が `nil.%rat_rationalize(分子, 分母, eps)` で呼ぶ
  | .nil, "%rat_rationalize", [.int n, .int d, e] => ratRationalizeEpsE mode n d e
  | .nil, "%time_utc", vs => timeUtcE vs
  | .nil, "%time", .str g :: t :: args => timeSend mode g t args
  -- docs/decisions/2026-12-20-semantics-fixes-0-2-0.md: Float の Range の `bsearch`（`rangeBsearchE`）が使う
  | .nil, "%f_to_i64", [v, .bool low] => floatAsInt64E v low
  | .nil, "%i64_to_f", [.int i] => .ok (.float (int64AsFloat i))
  -- `"iteration reached an end".%stop_iteration(r)` は、`result` が r の StopIteration を起こす（Enumerator#next の内部）
  | .str m, "%stop_iteration", [r] => .error (.exc "StopIteration" m r)
  -- docs/decisions/2026-12-04-arith-seq.md: Range の端と、端を含まないか
  -- docs/decisions/2026-12-07-int-range-size.md: Integer の Range の `size`（`range_size` は `count` と同じ数）
  | .range a b x, "eql?", [v] => .ok (.bool (rangeEql a b x v))
  | .range a b x, "count", [v] => rangeCountArg a b x v
  | .range a b x, "overlap?", [v] => rangeOverlap a b x v
  | .range a b x, f, [] =>
    if f = "begin" then .ok (.int a) else if f = "end" then .ok (.int b) else if f = "exclude_end?" then .ok (.bool x)
    else if f = "size" then rangeCountE mode a b x
    else .error (.outOfModel s!"Range#{f} with 0 argument(s) is not in the semantics")
  -- Float の Range
  | .frange lo hi x, f, vs => frangeSend mode lo hi x f vs
  | .int n, f, vs => intSendMore mode n f vs
  | .float x, f, vs => floatSendMore mode x f vs
  -- docs/decisions/2026-12-11-string-queries.md（`strSendMore`・`symSendMore`）
  | .str s, f, vs =>
    -- docs/decisions/2026-12-13-regexp.md: 正規表現を使うもの
    if reRoute f vs then reStrSend s f vs
    else if strQueryNames.contains f then strSendMore s f vs
    else if strMiscNames.contains f then strMiscSend s f vs
    else if strNumNames.contains f then strNumSend mode s f vs else evalUnary (.str s) f vs
  | .sym s, f, vs =>
    -- Symbol の `=~`・`match`・`match?` は名前の文字列で（CRuby の `sym_match` などは `rb_sym2str` を渡す）
    -- `match?` は String の引数も正規表現にする（`Regexp.escape` した中身）
    if reSymNames.contains f && (reRoute f vs || (f = "match?" && (match vs with | [.str _] => true | _ => false)))
    then reStrSend s f vs
    else if symQueryNames.contains f then symSendMore s f vs else evalUnary (.sym s) f vs
  -- docs/decisions/2026-12-12-hash-methods.md（`nilSendMore`・`boolSendMore`）
  | .nil, f, vs =>
    -- `nil =~ x` は nil（`NilClass#=~`）
    if f = "%tilde" ∧ vs.length = 1 then .ok .nil
    else if nilBoolQueryNames.contains f then nilSendMore f vs
    -- `to_r`・`rationalize`（引数は使わない）・`to_c`（CRuby 4.0.4 の `nilclass_to_r`・`nilclass_rationalize`・`nilclass_to_c`）
    else if f = "to_r" ∧ vs = [] ∨ f = "rationalize" ∧ vs.length ≤ 1 then .ok (ratObj 0 1)
    else if f = "to_c" ∧ vs = [] then .ok (.obj "Complex" [("@im", .int 0), ("@re", .int 0)])
    else evalUnary .nil f vs
  | .bool b, f, vs => if nilBoolQueryNames.contains f && f != "to_i" && f != "to_f" then boolSendMore b f vs
    else evalUnary (.bool b) f vs
  | v, f, vs => evalUnary v f vs

/-- レシーバつきの組み込みメソッド（Float のものを足した）。これ以外の組（`nil.to_s`、`String#*`、`s[i, n]` など）は
Ruby では定義されていても意味論の対象外にする（推測で埋めない。docs/decisions/2026-11-30-string.md）。 -/
def evalSend (mode : IntMode) : Value → String → List Value → Except Error Value
  | .int n, "to_s", [] => .ok (.str (toString n))
  | .str s, "length", [] => .ok (.int s.length)
  | .str s, "[]", [.int i] => .ok (strIndex s i)
  | .str s, "to_i", [] => strToI mode s
  -- docs/decisions/2026-11-30-float.md 
  | .int n, "to_f", [] => .ok (.float (intToFloat n))
  | .float f, "to_f", [] => .ok (.float f)
  | .float f, "to_s", [] => .ok (.str (floatToS f))
  | .float f, "to_i", [] => floatToInt mode .trunc f
  | .float f, "floor", [] => floatToInt mode .floor f
  | .float f, "ceil", [] => floatToInt mode .ceil f
  | .float f, "round", [] => floatToInt mode .round f
  | .float f, "round", [.int nd] => floatRoundN mode f nd
  | .float f, "floor", [.int nd] => floatFloorCeilN mode false f nd
  | .float f, "ceil", [.int nd] => floatFloorCeilN mode true f nd
  -- docs/decisions/2026-12-01-block-return.md 
  | .int n, "floor", [] => .ok (.int n)
  | .int n, "ceil", [] => .ok (.int n)
  | .int n, "round", [] => .ok (.int n)
  | .int n, "truncate", [] => .ok (.int n)
  | .int n, "floor", [.int nd] => intRoundN mode .floor n nd
  | .int n, "ceil", [.int nd] => intRoundN mode .ceil n nd
  | .int n, "round", [.int nd] => intRoundN mode .round n nd
  | .int n, "truncate", [.int nd] => intRoundN mode .trunc n nd
  | .float f, "truncate", [] => floatToInt mode .trunc f
  -- docs/decisions/2026-12-01-range-until.md 
  | .range a b x, "include?", [v] => (rangeCover a b x v).map .bool
  | .range a b x, "member?", [v] => (rangeCover a b x v).map .bool
  -- 2026-12-05: `cover?` に Range を渡すと、その範囲がまるごと入るか（CRuby の `r_cover_range_p`。`include?`・`===` は要素として比べる）
  | .range a b x, "cover?", [v] => rangeCoverArg a b x v
  | .range a b x, "===", [v] => (rangeCover a b x v).map .bool
  | .range a _ _, "first", [] => .ok (.int a)
  | .range a b x, "sum", [] => rangeSumE mode a b x 0
  | .range a b x, "sum", [.int s] => rangeSumE mode a b x s
  | .range a b x, "count", [] => rangeCountE mode a b x
  | .range a b x, "min", [] => .ok (rangeMin a b x)
  | .range a b x, "max", [] => .ok (rangeMax a b x)
  -- docs/decisions/2026-12-01-show-collections.md: `inspect` と、nil・true・false・String・Range の `to_s`
  | .int n, "inspect", [] => .ok (.str (toString n))
  | .float f, "inspect", [] => .ok (.str (floatToS f))
  | .str s, "inspect", [] => match strInspect? s with
    | some t => .ok (.str t)
    | none => .error (.outOfModel "String#inspect of a string with a non-ASCII character")
  | .nil, "inspect", [] => .ok (.str "nil")
  | .bool b, "inspect", [] => .ok (.str (Value.bool b).toS)
  | .range a b x, "inspect", [] => .ok (.str (Value.range a b x).toS)
  | .nil, "to_s", [] => .ok (.str "")
  | .bool b, "to_s", [] => .ok (.str (Value.bool b).toS)
  | .str s, "to_s", [] => .ok (.str s)
  | .range a b x, "to_s", [] => .ok (.str (Value.range a b x).toS)
  -- docs/decisions/2026-12-01-common-builtins.md 
  | .int n, "even?", [] => .ok (.bool (n % 2 == 0))
  | .int n, "odd?", [] => .ok (.bool (n % 2 == 1))
  | .int n, "zero?", [] => .ok (.bool (n == 0))
  | .int n, "abs", [] => mode.checkArgs "abs" [n] (n.natAbs : Int)
  | .int n, "%chr", [] => intChr n
  | .str s, "ord", [] => match s.toList with
    | c :: _ => .ok (.int c.toNat)
    | [] => .error (.exc "ArgumentError" "empty string")
  | .str s, "empty?", [] => .ok (.bool s.toList.isEmpty)
  | .str s, "include?", [.str t] => .ok (.bool (charsHas t.toList s.toList))
  | .str s, "reverse", [] => .ok (.str (String.ofList s.toList.reverse))
  -- docs/decisions/2026-12-18-utf8-case-inspect.md: ASCII でない文字は Unicode の大文字・小文字（`UnicodeCaseOps.lean`）
  | .str s, "upcase", [] =>
    if isAscii s then .ok (.str (String.ofList (s.toList.map Char.toUpper)))
    else .ok (.str (String.ofList (s.toList.flatMap ucUpper)))
  | .str s, "downcase", [] =>
    if isAscii s then .ok (.str (String.ofList (s.toList.map Char.toLower)))
    else .ok (.str (String.ofList (s.toList.flatMap ucLower)))
  -- docs/decisions/2026-12-02-symbol-const-masgn.md 
  | .sym s, "to_s", [] => .ok (.str s)
  | .sym s, "to_sym", [] => .ok (.sym s)
  | .sym s, "inspect", [] => match symInspect? s with
    | some t => .ok (.str t)
    | none => .error (.outOfModel "Symbol#inspect of a name that needs quotes")
  | .sym s, "length", [] => .ok (.int s.length)
  | .sym s, "size", [] => .ok (.int s.length)
  | .str s, "to_sym", [] => .ok (.sym s)
  -- `String#succ`・`next`（`strSucc`）
  | .str s, "succ", [] | .str s, "next", [] => match strSucc s with
    | some t => .ok (.str t)
    | none => .error strSuccErr
  -- docs/decisions/2026-12-02-raise-rescue-defaults.md 
  | .exc _ m _, "message", [] => .ok (.str m)
  | .exc _ m _, "to_s", [] => .ok (.str m)
  -- `format(fmt, ...)`（`harness/ast.rb` が `fmt.%format(...)` に読む。`%` を含む名前は Ruby からは呼べない）
  | .str s, "%format", vs => formatE s vs
  | v, f, vs => evalSendMore mode v f vs

abbrev Env := List (String × Value)

/-- ローカル変数の参照。Prism が「ローカル変数」と判定した名前で、まだ代入されていなければ nil
（例: 実行されなかった if 分岐の中で代入された変数）。 -/
def Env.lookup (env : Env) (x : String) : Value :=
  match List.lookup x env with
  | some v => v
  | none => .nil

def Env.set (env : Env) (x : String) (v : Value) : Env := (x, v) :: env.filter (·.1 != x)

/-- インスタンス変数の表の更新（docs/decisions/2026-12-19-user-inspect.md）: もうある名前はその場所で値を替え、ない名前は
先頭に足す。表の並びは、いつも最初に代入した順の逆になる（CRuby の `inspect` は、インスタンス変数を最初に代入した順に出す）。 -/
def Env.put (env : Env) (x : String) (v : Value) : Env :=
  if env.any (·.1 == x) then env.map (fun p => if p.1 == x then (x, v) else p) else (x, v) :: env

@[simp] theorem Env.put_nil (x : String) (v : Value) : Env.put [] x v = [(x, v)] := rfl

/-- インスタンス変数への代入の表の更新。ユーザーが書ける名前（`%` を含まない）は `Env.put`（最初に代入した順を保つ）、
組み込みのクラスが内部に持つ `@%pos` などの名前は `Env.set`（並びは見えない）。`simp` はこの定義を展開する（名前が
決まっていれば、どちらになるかも `simp` が決める）。 -/
@[simp] def Env.ivarUpd (env : Env) (x : String) (v : Value) : Env :=
  if x.toList.contains '%' then Env.set env x v else Env.put env x v

abbrev Methods := List MethodDef

def Methods.find? (ms : Methods) (f : String) : Option MethodDef :=
  List.find? (fun (m : MethodDef) => m.name == f) ms

/-! ## 値オブジェクト（docs/decisions/2026-11-30-value-object.md）

クラス `C` のインスタンスメソッド `m` は、メソッド表に `C#m` という名前で入る（Ruby のメソッド名は `#` を含まない）。
レシーバは1つ目の引数として渡し、ローカル変数 `self` に入れる。initialize は作りかけのオブジェクトをローカル変数
`%ctor` に入れて呼び、本体の後に `%ctor` を返す（`C.new` の値）。`self` も `%ctor` も Ruby のローカル変数の名前にはならない。
initialize の中には `self` がないので、作りかけのオブジェクトは外に出ない（`self` もレシーバなしのインスタンスメソッドの呼び出しも意味論の対象外）。 -/

/-- インスタンスメソッドの中で、レシーバを入れておくローカル変数の名前。 -/
def selfKey : String := "self"

/-- initialize の中で、作りかけのオブジェクトを入れておくローカル変数の名前。 -/
def ctorKey : String := "%ctor"

/-- `attr_writer` のメソッドの引数の名前（Ruby のローカル変数の名前にならない）。 -/
def writerArg : String := "%v"

/-- クラス `c` のインスタンスメソッド `f` の、メソッド表での名前。 -/
def methodKey (c f : String) : String := c ++ "#" ++ f

/-- クラス `c` の initialize の、メソッド表での名前（`C.new` が呼ぶ）。 -/
def ctorName (c : String) : String := methodKey c "initialize"

/-! ## 組み込みのクラスを開いて足すメソッド（docs/decisions/2026-12-02-open-class-inherit.md）

`class Integer; def gcd(other) ... end; end` のように、組み込みのクラスを開いてメソッドを足す形。
足したメソッドは、ユーザー定義のクラスと同じくメソッド表に `Integer#gcd` の名前で入り、レシーバを1つ目の引数 `self` にして呼ぶ。
意味論が組み込みとして扱うメソッドの名前（`builtinMethodNames`）は足せない（足すと CRuby では足したほうが呼ばれるが、
意味論では組み込みのほうになって食い違うため。`ClassDef.ok` が断る）。 -/

/-- 開いてメソッドを足せる組み込みのクラス。 -/
def openableClasses : List String := ["Integer", "Float", "String"]

/-- 組み込みのクラス `c` のメソッドのうち、意味論が組み込みとして扱う名前（ブロックつきのものと、呼べない `initialize` を含む）。
この名前の呼び出しは組み込みのメソッド（`evalSend` など）になり、ほかの名前は開いたクラスに足したメソッドを探す。 -/
def builtinMethodNames : String → List String
  | "Integer" => ["initialize", "to_s", "to_f", "floor", "ceil", "round", "truncate", "inspect", "even?", "odd?", "zero?",
      "abs", "%chr", "succ", "pred", "+@", "~",
      -- docs/decisions/2026-12-11-int-queries.md（`intSendMore`）
      "positive?", "negative?", "nonzero?", "integer?", "finite?", "infinite?", "div", "modulo", "remainder", "ceildiv",
      -- docs/decisions/2026-12-11-int-bits.md
      "&", "|", "^", "<<", ">>", "[]", "bit_length", "allbits?", "anybits?", "nobits?",
      -- docs/decisions/2026-12-13-int-more.md
      "magnitude", "next", "ord", "to_i", "to_int", "numerator", "real", "conj", "conjugate", "denominator", "imag",
      "imaginary", "real?", "angle", "arg", "phase", "abs2", "size", "eql?", "between?", "clamp", "**", "pow", "fdiv",
      -- docs/decisions/2026-12-13-int-arrays.md（`divmod` の商。`%` を含む名前は Ruby では定義できない）
      "%divmod_q",
      -- docs/decisions/2026-12-15-rational-complex.md（Spinel モードの Rational・Complex の範囲の検査）
      "%spinel_small", "%spinel_pow_small", "%spinel"]
  | "Float" => ["initialize", "to_f", "to_s", "to_i", "floor", "ceil", "round", "truncate", "inspect", "+@",
      -- docs/decisions/2026-12-11-float-queries.md（`floatSendMore`）
      "abs", "magnitude", "zero?", "positive?", "negative?", "nonzero?", "integer?", "finite?", "infinite?", "nan?", "abs2",
      "to_int", "next_float", "prev_float", "fdiv", "quo", "modulo", "div", "remainder",
      -- docs/decisions/2026-12-13-float-more.md
      "eql?", "between?", "clamp", "real", "conj", "conjugate", "imag", "imaginary", "real?", "angle", "arg", "phase",
      "numerator", "denominator",
      -- docs/decisions/2026-12-16-complex-polar-float-rat.md（`%hypot`・`%atan2` は Complex の `abs`・`arg` の部品）
      "to_r", "%rationalize", "%hypot", "%atan2",
      -- docs/decisions/2026-12-13-float-arrays.md（`divmod` の商と余り。`%` を含む名前は Ruby では定義できない）
      "%divmod_q", "%divmod_r",
      -- docs/decisions/2026-12-15-float-pow.md
      "**"]
  | "String" => ["initialize", "length", "[]", "to_i", "inspect", "to_s", "ord", "empty?", "include?", "reverse", "upcase",
      "downcase", "to_sym", "split", "chars",
      -- docs/decisions/2026-12-19-byte-strings.md（`strAllocO`・`strOwnO`・`byteStrSendO`）
      "b", "force_encoding", "setbyte", "%utf8",
      -- docs/decisions/2026-12-16-struct-string-more.md、2026-12-16-string-to-c-sub-block.md
      "to_r", "to_c",
      -- `succ`・`next`（ブロックつきの `upto` は `stepMoreO`、ブロックなしの `upto` は `tableOnlyNames`）
      "succ", "next",
      -- `format(fmt, ...)` を読んだ形（`%` を含む名前は Ruby では定義できない）
      "%format",
      -- `result` を持つ StopIteration のオブジェクトを作る（Enumerator#next の内部）
      "%stop_iteration",
      -- docs/decisions/2026-12-13-regexp.md: 正規表現（`match`、`=~` を読んだ形 `%tilde`、Regexp・MatchData の本体が呼ぶもの）
      "%regexp", "match", "%match_md", "%re_match", "%re_match_p", "%tilde", "%rx", "%md", "%md_arr", "%re_alloc",
      -- docs/decisions/2026-12-13-regexp-lookaround.md: `$~` を読むスコープの `sub`・`gsub`・`scan` が `$~` に残すもの
      "%sub_md", "%gsub_md", "%scan_md", "%index_md", "%rindex_md",
      -- 単項の `+x`（`evalUnary`）
      "+@",
      -- 書き換えできる String（`strOwnNames`）と size（docs/decisions/2026-12-07-mutable-string.md）
      "dup", "%str_new", "<<", "concat", "prepend", "replace", "clear", "size",
      -- docs/decisions/2026-12-07-fresh-strings.md
      "insert", "upcase!", "downcase!",
      -- docs/decisions/2026-12-11-string-queries.md（`strSendMore`）
      "strip", "lstrip", "rstrip", "chomp", "chop", "capitalize", "swapcase", "squeeze", "chr", "to_str", "intern",
      "bytesize", "ascii_only?", "getbyte", "slice", "ljust", "rjust", "center", "eql?", "===", "casecmp", "casecmp?",
      "start_with?", "end_with?", "delete_prefix", "delete_suffix", "index", "rindex", "between?", "clamp",
      -- docs/decisions/2026-12-12-string-edits.md（`strSendMore`・`strNumSend`・`strAllocO`・`strOwnO`）
      "count", "delete", "tr", "tr_s", "sub", "gsub", "match?", "byteindex", "byterindex", "byteslice",
      "hex", "oct", "sum", "to_f", "bytes", "codepoints", "lines", "partition", "rpartition", "scan",
      "strip!", "lstrip!", "rstrip!", "chomp!", "chop!", "capitalize!", "swapcase!", "squeeze!", "delete_prefix!",
      "delete_suffix!", "delete!", "tr!", "tr_s!", "sub!", "gsub!", "reverse!", "succ!", "next!", "slice!",
      -- docs/decisions/2026-12-12-string-blocks.md（ブロックつきは `strValBlockO`・`strBlockO`。ブロックなしは意味論の対象外）
      "each_byte", "each_codepoint",
      -- docs/decisions/2026-12-13-string-misc.md（`strMiscSend`・`strOwnO`・`strNewElems`・`strBlockItems`）
      "dump", "dedup", "encode", "scrub", "valid_encoding?", "encoding", "[]=", "append_as_bytes", "encode!", "scrub!",
      "grapheme_clusters", "each_grapheme_cluster",
      -- docs/decisions/2026-12-15-string-unpack.md（`strAllocO`・`strMiscSend`・`strValBlockO`）
      "unpack", "unpack1",
      -- docs/decisions/2026-12-22-string-block-more.md（`strValBlockO`・`strMutBlkO` と、Enumerator の `%next_ok` が聞く `%mut`）
      "%gsub_blk", "%sub_blk", "%gsub_blk!", "%sub_blk!", "%scan_blk", "%scan_blks", "%mut",
      -- docs/decisions/2026-12-22-sort-enumerator-rest.md（`strMutRunO`）
      "%gsub_pack!",
      -- docs/decisions/2026-12-22-unicode-normalize.md（`strMiscSend`・`strOwnO`）
      "unicode_normalize", "unicode_normalize!", "unicode_normalized?"]
  | _ => []

/-- 組み込みのクラス `c` の値への呼び出し `v.f` が、組み込みのメソッドか（`false` なら開いたクラスに足したメソッドを探す）。 -/
def isBuiltinMethod (c f : String) : Bool := (builtinMethodNames c).contains f

/-- 本体を `builtinEnumTable` に置き、開いたクラスに定義させない、Integer・Float・String のメソッド。呼び出しは開いたクラスのメソッドと
同じ道（`primSendO` の `inv`）を通る。
- ブロックなしで呼ぶと Enumerator を返すもの（ブロックつきは `blockSendO`）
- 引数の `==` を呼ぶことがある `===`（`numCaseEqMethods`） -/
def tableOnlyNames : String → List String
  | "Integer" => ["times", "upto", "downto", "step", "==="]
  -- ブロックなしの `step` は ArithmeticSequence
  | "Float" => ["step", "==="]
  -- ブロックつきの `each_line` は `strValBlockO`・`strBlockO`（docs/decisions/2026-12-16-struct-regexp-string-rest.md）
  | "String" => ["each_char", "upto", "each_line"]
  | _ => []

/-- 組み込みのクラス `c` を開いて定義させない名前か。 -/
def isReservedOpen (c f : String) : Bool := isBuiltinMethod c f || (tableOnlyNames c).contains f

/-- `self`。ヒープに置くクラスの initialize の中では、ヒープに移した作りかけのオブジェクト（docs/decisions/2026-12-13-rubyos-rubyfs.md。
initialize から自分のメソッドを呼べる）。インスタンスメソッドの外と、値オブジェクトの initialize の中では意味論の対象外。 -/
def evalSelf (env : Env) : Except Error Value :=
  match List.lookup selfKey env with
  | some v => .ok v
  | none =>
    match List.lookup ctorKey env with
    | some (.ref c a) => .ok (.ref c a)
    | _ => .error (.outOfModel "self outside an instance method (or inside initialize)")

/-- いまのオブジェクトのインスタンス変数（initialize の中なら作りかけのもの）。 -/
def curFields (env : Env) : Option (List (String × Value)) :=
  match List.lookup ctorKey env with
  | some (.obj _ fs) => some fs
  | some _ => none
  | none =>
    match List.lookup selfKey env with
    | some (.obj _ fs) => some fs
    | _ => none

/-- インスタンス変数 `@x` を読む。代入されていなければ nil（Ruby と同じ）。 -/
def evalIvar (env : Env) (x : String) : Except Error Value :=
  match curFields env with
  | some fs => .ok (Env.lookup fs x)
  | none => .error (.outOfModel "instance variable outside an instance method")

/-- いまのオブジェクトがヒープにあれば、その番地（initialize の中なら作りかけのもの）。 -/
def curRef (env : Env) : Option Nat :=
  match List.lookup ctorKey env with
  | some (.ref _ a) => some a
  | some _ => none
  | none =>
    match List.lookup selfKey env with
    | some (.ref _ a) => some a
    | _ => none

theorem curRef_of_curFields {env : Env} {fs : List (String × Value)} (h : curFields env = some fs) : curRef env = none := by
  unfold curFields at h
  unfold curRef
  cases h1 : List.lookup ctorKey env with
  | none =>
    rw [h1] at h
    simp only at h ⊢
    cases h2 : List.lookup selfKey env with
    | none => rfl
    | some v => rw [h2] at h; cases v <;> simp_all
  | some v => rw [h1] at h; cases v <;> simp_all


/-- インスタンス変数 `@x` に代入する。initialize の中だけ（それ以外ではオブジェクトの変更になるので意味論の対象外）。 -/
def setIvar (env : Env) (x : String) (v : Value) : Except Error Env :=
  match List.lookup ctorKey env with
  | some (.obj c fs) => .ok (env.set ctorKey (.obj c (Env.ivarUpd fs x v)))
  | _ => .error (.outOfModel "instance variable assignment outside initialize")

/-- メソッド表にない `C#m`（ブロックつきの `C#m&`・`C#m&proc` も）: `C` が組み込みの値のクラスで、CRuby も `m` を持たなければ
NoMethodError（`coreLacks`）。ほかは、Ruby では Object のメソッド（`to_s`・`object_id` など）が呼ばれうるので意味論の対象外。 -/
def missingOf (f : String) : Error :=
  let c := (f.splitOn "#").getD 0 ""
  let m := f.drop (c.length + 1) |>.toString
  let m := if m.endsWith "&proc" then (m.dropEnd 5).toString else if m.endsWith "&" && 1 < m.length then (m.dropEnd 1).toString else m
  if coreLacks c m then .exc "NoMethodError" s!"undefined method '{m}' for an instance of {c}"
  else .outOfModel s!"method {f} is not defined (methods of Object are not in the semantics)"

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
  -- オブジェクト（Enumerator など）の本体の中の `outOfModelE` は、その理由をそのまま出す
  else if (f.splitOn "#%oom:").length = 2 then .outOfModel ((f.splitOn "#%oom:").getD 1 f)
  else if f.contains '#' then missingOf f
  -- モジュールの関数 `M.f`（モジュールを定義する前の呼び出し。CRuby は NameError）
  else if f.contains '.' then .outOfModel s!"module function {f} before the module is defined"
  else .exc "NoMethodError" s!"undefined method '{f}' for main"

/-- Data の new の引数の数の誤りの印（`MethodDef.arityMsg` に置く。Ruby のメッセージにはならない文字列）。 -/
def dataArityTag : String := "%data"

/-- Data の new に `n` 個の引数を渡したときの ArgumentError のメッセージ（CRuby の `rb_data_initialize_m`）。 -/
def dataArityMsg (xs : List String) (n : Nat) : String :=
  if xs.length < n then s!"wrong number of arguments (given {n}, expected 0..{xs.length})"
  else
    let miss := xs.drop n
    (if miss.length = 1 then "missing keyword: " else "missing keywords: ") ++ ", ".intercalate (miss.map (":" ++ ·))

/-- Ruby では引数の数に上限がないが、意味論は `params` の数までしか受け取らないメソッドの印（`MethodDef.arityMsg` に置く）。
多すぎる引数は ArgumentError でなく意味論の対象外にする。 -/
def variadicArityTag : String := "%variadic"

/-- 可変長引数 `*r` のあるメソッドの引数が足りないときの印（docs/decisions/2026-12-16-rest-setter.md）。`expected 1+` の形 -/
def restArityTag : String := "%rest"

/-- 引数の数が合わないときの ArgumentError。インスタンスメソッドはレシーバの分を数えない。 -/
def arityError (m : MethodDef) (vs : List Value) : Error :=
  let d := if m.name.contains '#' then 1 else 0
  -- Struct の new に多すぎる引数を渡したとき
  if let some msg := m.arityMsg then
    -- Data の new は、足りなければ `missing keyword(s)`、多すぎれば `expected 0..n`
    if msg = dataArityTag then .exc "ArgumentError" (dataArityMsg (m.params.drop 1) (vs.length - 1))
    -- 2026-12-05: Ruby では引数の数に上限のないメソッド（`zip`）に、意味論が受け取れる数より多く渡したとき
    else if msg = variadicArityTag then
      .outOfModel s!"{m.name} with {vs.length - d} arguments (the semantics takes up to {m.params.length - d})"
    -- 可変長引数のあるメソッド（`MethodDef.restDef`。`params` の最後が `*r`、既定引数の最後が `[]`）
    else if msg = restArityTag then
      .exc "ArgumentError"
        s!"wrong number of arguments (given {vs.length - d}, expected {m.params.length - m.defaults.length - d}+)"
    else .exc "ArgumentError" msg else
  if m.defaults.isEmpty then
    .exc "ArgumentError" s!"wrong number of arguments (given {vs.length - d}, expected {m.params.length - d})"
  else
    -- 既定引数があれば `expected 1..2` の形
    .exc "ArgumentError"
      s!"wrong number of arguments (given {vs.length - d}, expected {m.params.length - m.defaults.length - d}..{m.params.length - d})"

/-- 既定引数の代入を本体の前に足す（docs/decisions/2026-12-02-raise-rescue-defaults.md）。 -/
def defaultsPrefix : List (String × Expr) → Expr → Expr
  | [], b => b
  | (x, d) :: r, b => .seq (.assign x d) (defaultsPrefix r b)

/-- 引数 `n` 個で、既定引数を使って呼べるか（必須の引数の数以上で、全部の引数の数より少ない。ちょうどの数は別に扱う）。 -/
def MethodDef.optOk (m : MethodDef) (n : Nat) : Bool :=
  decide (m.params.length - m.defaults.length ≤ n) && decide (n < m.params.length)

/-- 引数 `n` 個で呼ぶときのメソッド: 省略した引数に、既定値の式を左から順に代入してから、もとの本体を実行する。 -/
def MethodDef.withDefaults (m : MethodDef) (n : Nat) : MethodDef :=
  { m with body := defaultsPrefix ((m.params.drop n).zip (m.defaults.drop (n - (m.params.length - m.defaults.length)))) m.body }


/-- 可変長引数 `*r` のあるメソッドを、`r` を最後の引数にしたメソッドにしたもの（docs/decisions/2026-12-16-rest-setter.md）。
`r` の既定値は空の配列（呼ぶたびに新しく作る）なので、`params` に入りきる数の引数なら既定引数の仕組みがそのまま `r = []` を入れる。
引数が足りないときのメッセージは `restArityTag` の `expected 1+` の形。 -/
def MethodDef.restDef (m : MethodDef) (r : String) : MethodDef :=
  { m with params := m.params ++ [r], defaults := m.defaults ++ [.arr []], rest := none, arityMsg := some restArityTag }

/-- ヒープに置くもの: インスタンス変数の表を持つオブジェクトか、配列。 -/
inductive HeapObj where
  | fields : List (String × Value) → HeapObj
  | arr : List Value → HeapObj
  /-- Proc にとらえられたローカル変数の箱（セル。docs/decisions/2026-11-30-proc.md） -/
  | cell : Value → HeapObj
  /-- Proc: lambda か、引数、本体、作った時点の環境（とらえた変数はセルへの参照、ほかに `self` など） -/
  | proc : Bool → List String → Expr → Env → HeapObj
  /-- メソッド（か lambda）の呼び出しの印（docs/decisions/2026-12-01-proc-return-home.md）。本体に `return` を含む proc を
  書いたメソッドを呼ぶたびに1つ置き、番地を呼び出しの印にする（番地は置くたびに新しいので、呼び出しごとに違う） -/
  | home : HeapObj
  /-- Hash（docs/decisions/2026-12-01-hash.md）: 挿入した順のキーと値の組、既定値（`Hash.new(d)` の d。ふつうは nil）、
  いま動いている `each` の数（Ruby の `iter_lev`。0 でなければ新しいキーを足すと RuntimeError） -/
  | hash : List (Value × Value) → Value → Nat → HeapObj
  /-- 定数 `X = v`（docs/decisions/2026-12-02-symbol-const-masgn.md）。定数の表はヒープに置く。ヒープは消さないので、
  代入した定数はプログラムの終わりまで残り、メソッドの呼び出しやブロックをまたいでも同じものが見える。
  Ruby の値としては指されない（この番地への参照は作らない） -/
  | const : String → Value → HeapObj
  /-- 継承したクラス `class C < P` の印（docs/decisions/2026-12-02-open-class-inherit.md）: クラス C と、すぐ上のクラス P。
  クラスの定義を実行したときにヒープの末尾に置き、`is_a?` と `rescue` が祖先を調べるときに読む（`classAncestorsH`） -/
  | cls : String → String → HeapObj
  /-- Struct のクラス `C = Struct.new(:a, :b)` の印（docs/decisions/2026-12-02-struct-retry.md）: クラス C とメンバーの名前。
  クラスの定義を実行したときにヒープの末尾に置き、`==`・`inspect`・`is_a?` が読む。すぐ上のクラスは Struct -/
  | strct : String → List String → HeapObj
  /-- Data のクラス `C = Data.define(:a, :b)` の印（docs/decisions/2026-12-02-data-module.md）。`strct` と同じく
  クラスの定義を実行したときにヒープの末尾に置く。すぐ上のクラスは Data -/
  | dataC : String → List String → HeapObj
  /-- `include M` を書いたクラスの印: クラス C と、祖先に入るモジュール（後に include したものが先） -/
  | incl : String → List String → HeapObj
  /-- 書き換えできる String の中身（docs/decisions/2026-12-07-mutable-string.md）。`+""`・`String.new`・`dup` が置き、
  `<<`・`concat` などが書き換える。Ruby の値としては `.ref "String" a` で指す -/
  | strBuf : String → HeapObj
  /-- `f << g`・`f >> g` で作った Proc（docs/decisions/2026-12-13-proc-compose-curry.md）: lambda か（先に呼ぶ Proc と同じ）、
  先に呼ぶ Proc、その値を渡す Proc。呼ぶと、引数をそのまま先の Proc に渡し、値を後の Proc に1つの引数で渡す -/
  | procComp : Bool → Value → Value → HeapObj
  /-- `curry` で作った Proc: lambda か（もとの Proc と同じ）、引数の数、もとの Proc、それまでに集めた引数。
  呼ぶと引数を集め、数に届けばもとの Proc を集めた引数で呼び、届かなければ集めた引数の多い `curry` の Proc を作る -/
  | procCurry : Bool → Int → Value → List Value → HeapObj
  /-- バイト列の String（docs/decisions/2026-12-19-byte-strings.md）: エンコーディングとバイト（0〜255）。UTF-8 として壊れた文字列
  （`byteslice` が文字の途中で切ったものなど）と ASCII-8BIT の文字列（`b`・`force_encoding`）を表す。正しい UTF-8 の文字列は
  `.str`・`.strBuf` で持つので、エンコーディングが UTF-8 のこれは、いつも壊れている（`mkBytesO`）。`.ref "String" a` で指す -/
  | byteStr : StrEnc → List Nat → HeapObj
  /-- 書き換えできる String のうち、ブロックつきの `gsub`・`scan` などがいま読んでいるもの（docs/decisions/2026-12-22-string-block-more.md）。
  読む側には `strBuf` と同じに見える（`strGet`）。書き換えると `strBuf` に戻るので、ブロックが書き換えたか（同じ中身に戻したときも）が
  わかる。`strLockO` が置いて、抜けるときに戻す -/
  | strLock : String → HeapObj
  /-- バイトが決まらない ASCII-8BIT の String（`Marshal.dump` の結果。docs/decisions/2026-12-19-marshal.md）。意味論は ASCII だけの
  文字列のエンコーディング（UTF-8・US-ASCII・ASCII-8BIT）を区別しないので、そういう文字列を含む値を書いたバイトは CRuby のものと
  同じとは限らない。そのときも `Marshal.load` で読み戻した値は同じになるので、読み戻しは意味論の中、バイトを見る操作（`inspect`・`==`
  など）は意味論の対象外。バイトが決まる結果は `.byteStr .binary`。Ruby の値としては `.ref "String" a` で指す -/
  | bin : List Nat → HeapObj
  /-- 凍結したもの（`obj.freeze`。docs/decisions/2026-12-22-freeze.md）: もとの中身（`fields`・`arr`・`hash`・`strBuf` のどれか）と、
  FrozenError のメッセージにユーザーのクラスのオブジェクトの表示が要るとき、その文字列をプログラムが値として読みうるか。
  `arrGet`・`hashGet`・`fieldsGet`・`strGet` は凍結したものに none を返すので、凍結を扱わない操作は意味論の対象外になる（黙って書き換えない）。
  読む操作は `arrGetF`・`hashGetF`・`fieldsGetF`・`strGetF` で中身を見る -/
  | frozen : HeapObj → Bool → HeapObj
  /-- 要素を同一性で比べる Set（`Set#compare_by_identity`。docs/decisions/2026-12-23-set-hash-rest.md）の要素の表。ふつうの Set の `@h` は
  `hash` で、これはその代わりに置く。`hashGet` は none を返すので、値で比べる Hash の操作は意味論の対象外になる。Hash の値としては現れない -/
  | idHash : List Value → HeapObj
  /-- クラス（かモジュール）C が `==`・`eql?`・`hash` のどれか m を自分で定義した（か、継承・include した）ことの印
  （docs/decisions/2026-12-24-value-object-keys.md）。クラスの定義を実行したときにヒープの末尾に置く -/
  | defines : String → String → HeapObj
  deriving Repr, Inhabited

/-- ヒープ。番地はリストの位置で、置いたものは消さない（GC は観測できない）。 -/
abbrev Heap := List HeapObj

/-! ## 継承したクラスの祖先（docs/decisions/2026-12-02-open-class-inherit.md） -/

/-- ヒープに置いた印から、クラス `x` のすぐ上のクラス（`class x < P` の P）。 -/
def userParent : Heap → String → Option String
  | [], _ => none
  | .cls c p :: h, x => if c = x then some p else userParent h x
  | .strct c _ :: h, x => if c = x then some "Struct" else userParent h x
  | .dataC c _ :: h, x => if c = x then some "Data" else userParent h x
  | _ :: h, x => userParent h x

/-- クラス `x` に include したモジュール（祖先に入る順）。 -/
def includedH : Heap → String → List String
  | [], _ => []
  | .incl c ms :: h, x => if c = x then ms else includedH h x
  | _ :: h, x => includedH h x

/-- 祖先の並びの先頭（クラス自身）の直後に、include したモジュールを入れる。 -/
def withIncl (inc : List String) : List String → List String
  | [] => []
  | c :: r => c :: (inc ++ r)

@[simp] theorem withIncl_nil (l : List String) : withIncl [] l = l := by cases l <;> rfl

/-- クラス `c` のインスタンスの祖先（継承をたどる）。組み込みのクラス・組み込みの例外クラスと、印のないクラスは
`classAncestors` と同じ。すぐ上のクラスが組み込みのクラス（`reservedClassNames`）の印はたどらない（クラスの定義が作らない）。
`n` はたどる段数の上限（`classAncestorsH` はヒープの長さを渡す）。 -/
def ancestorsH (heap : Heap) : Nat → String → List String
  | 0, c => classAncestors c
  | n + 1, c =>
    if reservedClassNames.contains c || isExcClass c then classAncestors c
    else
      -- include したモジュールはクラス自身の直後
      withIncl (includedH heap c) <|
      match userParent heap c with
      | some p =>
        -- Struct のクラスの祖先は C・Struct・Enumerable・Object・Kernel・BasicObject
        if p = "Struct" then c :: classAncestors "Struct"
        -- Data のクラスの祖先は C・Data・Object・Kernel・BasicObject
        else if p = "Data" then c :: classAncestors "Data"
        else if reservedClassNames.contains p then classAncestors c else c :: ancestorsH heap n p
      | none => classAncestors c

def classAncestorsH (heap : Heap) (c : String) : List String := ancestorsH heap heap.length c

/-- `v.is_a?(c)`（継承したクラスの祖先も見る）。`c` が組み込みのクラス（`reservedClassNames`）なら、ヒープを見ない
`isAV` と同じ（ファイルで定義したクラスは組み込みのクラスを継承できないので、祖先に入る組み込みのクラスは
`Object`・`Kernel`・`BasicObject` だけで、それは `isAV` でも入っている）。 -/
def isAVH (heap : Heap) (v : Value) (c : String) : Bool :=
  if reservedClassNames.contains c && !(c = "Struct" || c = "Enumerable" || c = "Data" || c = "Comparable") then isAV v c
  else (classAncestorsH heap v.className).contains c

/-- 評価の状態: ローカル変数と、これまでの stdout（書き出した文字列の逆順。以前は行の逆順で、`St.stdout` が改行を足していた。
`print` が改行なしで書くので、`puts`・`p` は1行ごとに改行つきの文字列を書く）と、ヒープ。 -/
structure St where
  env : Env
  out : List String
  heap : Heap := []
  /-- ブロックを渡してメソッドを呼んでいる間、呼び出し元のローカル変数を積んでおく（先頭が最も内側の呼び出し）。
  `yield` はここから呼び出し元の変数を取り出してブロックの本体を実行し、書き戻す（docs/decisions/2026-11-30-yield.md） -/
  frames : List Env := []
  deriving Repr, Inhabited

/-- 評価の結果。例外で止まっても、それまでの出力は状態に残る。 -/
abbrev Outcome (α : Type) := Except Error α × St

def liftE (st : St) : Except Error α → Outcome α
  | .ok a => (.ok a, st)
  | .error e => (.error e, st)

/-- 結果が正常なら続きを実行し、例外（や fuel 切れ）ならそこで止まる。評価器の `match` と同じ形。 -/
@[inline] def bindO (x : Outcome α) (k : α → St → Outcome β) : Outcome β :=
  match x with
  | (.ok a, st') => k a st'
  | (.error e, st') => (.error e, st')

/-! ## ヒープ（docs/decisions/2026-11-30-heap-array-block.md） -/

/-- 例外（`.exc`）や `return`（`ret`）、ブロック・proc の外へ抜ける `break`・`return`（`brkOut`・`retOut`・`brkProc`・`retProc`・
`retHome`）で呼び出しやブロックを抜けるときに、状態を `f` で戻す。ほかの失敗（その場で受け止める `next`・`break`・`retry` と、
fuel 切れ・意味論の対象外）はそのまま。
抜けた呼び出しのローカル変数を、正常に戻ったときと同じように戻す。途中の呼び出しの `ensure` は、戻した変数で実行する
（docs/decisions/2026-12-07-unwind-restore.md）。 -/
def excFix (f : St → St) : Error → St → St
  | .exc _ _ _, s => f s
  | .ret _, s => f s
  | .brkOut _ _, s => f s
  | .retOut _ _, s => f s
  | .brkProc _ _, s => f s
  | .retProc _ _, s => f s
  | .retHome _ _, s => f s
  | _, s => s

@[simp] theorem excFix_exc (f : St → St) (c m : String) (r : Value) (s : St) : excFix f (.exc c m r) s = f s := rfl
@[simp] theorem excFix_outOfFuel (f : St → St) (s : St) : excFix f .outOfFuel s = s := rfl
@[simp] theorem excFix_outOfModel (f : St → St) (m : String) (s : St) : excFix f (.outOfModel m) s = s := rfl
@[simp] theorem excFix_next (f : St → St) (v : Value) (s : St) : excFix f (.next v) s = s := rfl
@[simp] theorem excFix_brk (f : St → St) (v : Value) (s : St) : excFix f (.brk v) s = s := rfl
@[simp] theorem excFix_brkOut (f : St → St) (d : Nat) (v : Value) (s : St) : excFix f (.brkOut d v) s = f s := rfl
@[simp] theorem excFix_ret (f : St → St) (v : Value) (s : St) : excFix f (.ret v) s = f s := rfl
@[simp] theorem excFix_retOut (f : St → St) (d : Nat) (v : Value) (s : St) : excFix f (.retOut d v) s = f s := rfl
@[simp] theorem excFix_brkProc (f : St → St) (a : Nat) (v : Value) (s : St) : excFix f (.brkProc a v) s = f s := rfl
@[simp] theorem excFix_retProc (f : St → St) (a : Nat) (v : Value) (s : St) : excFix f (.retProc a v) s = f s := rfl
@[simp] theorem excFix_retry (f : St → St) (s : St) : excFix f .retry s = s := rfl
@[simp] theorem excFix_retHome (f : St → St) (k : Nat) (v : Value) (s : St) : excFix f (.retHome k v) s = f s := rfl

/-- `excFix` が状態を戻す失敗（呼び出しやブロックを巻き戻しながら外へ伝わるもの）。 -/
def Error.unwinds : Error → Bool
  | .exc _ _ _ | .ret _ | .brkOut _ _ | .retOut _ _ | .brkProc _ _ | .retProc _ _ | .retHome _ _ => true
  | _ => false

theorem excFix_eq_ite (f : St → St) (e : Error) (s : St) : excFix f e s = if e.unwinds then f s else s := by
  cases e <;> rfl

/-- 結果が `excFix` の戻す失敗（例外や外へ抜ける `break`・`return`）なら状態を `f` で戻す。 -/
def excO (f : St → St) : Outcome Value → Outcome Value
  | (.ok v, s) => (.ok v, s)
  | (.error e, s) => (.error e, excFix f e s)

@[simp] theorem excO_ok (f : St → St) (v : Value) (s : St) : excO f (.ok v, s) = (.ok v, s) := rfl
@[simp] theorem excO_error (f : St → St) (e : Error) (s : St) : excO f (.error e, s) = (.error e, excFix f e s) := rfl

/-- 新しい番地にものを置き、その参照を返す。 -/
def allocO (cls : String) (o : HeapObj) (st : St) : Outcome Value :=
  (.ok (.ref cls st.heap.length), { st with heap := st.heap ++ [o] })

/-- 番地 `a` の配列の中身。 -/
def arrGet (h : Heap) (a : Nat) : Option (List Value) :=
  match h[a]? with
  | some (.arr xs) => some xs
  | _ => none

/-- 番地 `a` の配列の中身（凍結したものも。読むだけの操作が使う）。 -/
@[simp] def arrGetF (h : Heap) (a : Nat) : Option (List Value) :=
  match arrGet h a with
  | some xs => some xs
  | none => match h[a]? with
    | some (.frozen (.arr xs) _) => some xs
    | _ => none

/-- 番地 `a` のものが凍結しているか。 -/
def isFrozenAt (h : Heap) (a : Nat) : Bool :=
  match h[a]? with
  | some (.frozen _ _) => true
  | _ => false

/-- 番地 `a` の書き換えできる String の中身。 -/
def strGet (h : Heap) (a : Nat) : Option String :=
  match h[a]? with
  | some (.strBuf t) => some t
  | some (.strLock t) => some t
  | _ => none

/-- 番地 `a` の書き換えできる String の中身（凍結したものも。読むだけの操作が使う）。 -/
@[simp] def strGetF (h : Heap) (a : Nat) : Option String :=
  match strGet h a with
  | some t => some t
  | none => match h[a]? with
    | some (.frozen (.strBuf t) _) => some t
    | _ => none

/-- 番地 `a` のバイト列の String のエンコーディングとバイト（docs/decisions/2026-12-19-byte-strings.md）。 -/
def byteGet (h : Heap) (a : Nat) : Option (StrEnc × List Nat) :=
  match h[a]? with
  | some (.byteStr e bs) => some (e, bs)
  | some (.frozen (.byteStr e bs) _) => some (e, bs)
  -- リテラル（`"\xFF"`。`isByteLit`）
  | some (.frozen (.frozen (.byteStr e bs) _) _) => some (e, bs)
  | _ => none

/-- 番地 `a` が、UTF-8 として正しくない文字列のリテラル（`"\xFF"`）か。リテラルは CRuby では書き換えられ（警告が出る）、Spinel では
凍結しているので、凍結の印を2重につけて置き、書き換えるメソッドと `frozen?` を意味論の対象外にする
（docs/decisions/2026-12-24-byte-literals.md）。 -/
def isByteLit (h : Heap) (a : Nat) : Bool :=
  match h[a]? with
  | some (.frozen (.frozen (.byteStr _ _) _) _) => true
  | _ => false

/-- 番地 `a` のバイト列の String を出力・`to_s` に使うときの文字列: バイトが正しい UTF-8 ならその文字列（CRuby はバイトをそのまま書くので
同じ出力）、ほかは `none`（`StringIO#read(n)` の ASCII-8BIT の結果を `puts` するときなど。docs/decisions/2026-12-20-stringio-utf8.md）。 -/
def byteText? (h : Heap) (a : Nat) : Option String :=
  match byteGet h a with
  | some (_, bs) => bytesUtf8? bs
  | none => none

/-- `byteText?` のうち ASCII だけのもの（式展開などの `to_s`: ASCII だけの ASCII-8BIT はどの String とも合わせられ、式展開の結果は UTF-8。
ASCII でないものを UTF-8 の String に埋め込むと CRuby は Encoding::CompatibilityError なので `none`）。 -/
def byteAsciiText? (h : Heap) (a : Nat) : Option String :=
  match byteGet h a with
  | some (_, bs) => if bs.all (· < 128) then bytesUtf8? bs else none
  | none => none

/-- バイト列の String を指す参照か。 -/
def isByteRef (h : Heap) : Value → Bool
  | .ref "String" a => (byteGet h a).isSome
  | _ => false

/-- 文字列の値のエンコーディングとバイト（`.str` と書き換えできる String は UTF-8）。String でない値は `none`。 -/
def strView? (h : Heap) : Value → Option (StrEnc × List Nat)
  | .str s => some (.utf8, strBytes s)
  | .ref "String" a =>
    match strGetF h a with
    | some t => some (.utf8, strBytes t)
    | none => byteGet h a
  | _ => none

/-- バイト列の String がかかわる `String#==`（CRuby の `rb_str_equal`・`rb_str_comparable`）: バイトが同じで、エンコーディングが
同じか、どちらも ASCII だけなら等しい。相手が数・nil・true・false・Symbol なら等しくない。ほかの値（`to_str` を持ちうるオブジェクト）は
意味論の対象外。 -/
def byteEqE (h : Heap) (v w : Value) : Except Error Bool :=
  match strView? h v, strView? h w with
  | some (e, bs), some (f, cs) => .ok (bs == cs && (e == f || bs.all (· < 128)))
  | _, _ =>
    let scalar (x : Value) : Bool :=
      match x with
      | .int _ | .float _ | .nil | .bool _ | .sym _ => true
      | _ => false
    if scalar v || scalar w then .ok false
    else .error (.outOfModel "== between a byte String and an object")

/-- バイトとエンコーディングから、新しい文字列の値を作る: UTF-8 として正しければ `.str`、ほかはヒープのバイト列の String。 -/
def mkBytesO (e : StrEnc) (bs : List Nat) (st : St) : Outcome Value :=
  match e, bytesUtf8? bs with
  | .utf8, some t => (.ok (.str t), st)
  | _, _ => allocO "String" (.byteStr e bs) st

/-- 番地 `a` のバイトが決まらない ASCII-8BIT の String（`Marshal.dump` の結果）の、意味論が書いたバイト。 -/
def binGet (h : Heap) (a : Nat) : Option (List Nat) :=
  match h[a]? with
  | some (.bin bs) => some bs
  | _ => none

/-- 書き換えできる String を、いまの中身の値（`.str`）に読む。ほかの値はそのまま。
中身を読む計算（比べる・表示する・組み込みのメソッドの引数）に渡す前に使う。しまう操作（代入・配列に入れる・引数）には使わない。 -/
def strDeref (h : Heap) (v : Value) : Value :=
  if v.isStrRef then
    match v with
    | .ref _ a => match strGetF h a with
      | some t => .str t
      | none => v
    | _ => v
  else v

@[simp] theorem strDeref_of_isStrRef {h : Heap} {v : Value} (hv : v.isStrRef = false) : strDeref h v = v := by
  unfold strDeref; rw [hv]; rfl
@[simp] theorem strDeref_str {h : Heap} {s : String} : strDeref h (.str s) = .str s := rfl
@[simp] theorem strDeref_int {h : Heap} {n : Int} : strDeref h (.int n) = .int n := rfl
@[simp] theorem strDeref_nil {h : Heap} : strDeref h .nil = .nil := rfl
@[simp] theorem strDeref_bool {h : Heap} {b : Bool} : strDeref h (.bool b) = .bool b := rfl
@[simp] theorem strDeref_float {h : Heap} {x : Float.Model} : strDeref h (.float x) = .float x := rfl
@[simp] theorem strDeref_sym {h : Heap} {s : String} : strDeref h (.sym s) = .sym s := rfl
@[simp] theorem strDeref_strIndex {h : Heap} {s : String} {i : Int} : strDeref h (strIndex s i) = strIndex s i := by
  unfold strIndex; dsimp only; split <;> split <;> rfl

/-- オブジェクトを含まない値の並びは、`strDeref` で変わらない。 -/
theorem strDeref_map_of_noObj {h : Heap} : ∀ {vs : List Value}, vs.any Value.isObj = false → vs.map (strDeref h) = vs
  | [], _ => rfl
  | v :: vs, hv => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at hv
    simp only [List.map_cons, strDeref_of_isStrRef (Value.isStrRef_of_isObj hv.1), strDeref_map_of_noObj hv.2]

/-! ### 書き換えできる String を含む String の配列の `min`・`max`・`sort`（docs/decisions/2026-12-08-mutable-str-array.md）

CRuby の `ary_min_opt_string`・`ary_max_opt_string`・`sort` は、要素がどれも String（`T_STRING`）なら中身を `rb_str_cmp` で比べる。
書き換えできる String もそうなので、要素の中身を読んで比べ、結果には要素そのもの（参照）を返す。 -/

/-- 要素がどれも String（値か書き換えできる String）の配列の、中身と要素の組の列。ほかの要素があれば none。 -/
def strPairsH? (h : Heap) : List Value → Option (List (String × Value))
  | [] => some []
  | v :: vs =>
    match strDeref h v, strPairsH? h vs with
    | .str s, some ps => some ((s, v) :: ps)
    | _, _ => none

/-- `min`（空なら nil）: `strsMin` と同じく、前のものより中身が真に小さいときだけ入れ替える。 -/
def strPairsMin : List (String × Value) → Value
  | [] => .nil
  | p :: ps => (ps.foldl (fun m q => if strBefore q.1 m.1 then q else m) p).2

/-- `max`（空なら nil）。 -/
def strPairsMax : List (String × Value) → Value
  | [] => .nil
  | p :: ps => (ps.foldl (fun m q => if strBefore m.1 q.1 then q else m) p).2

/-- 中身が等しく、値として区別できる要素の組があるか（`sort` の並べ方が CRuby の手順に依存する）。 -/
def strPairsTie : List (String × Value) → Bool
  | [] => false
  | p :: ps => ps.any (fun q => p.1 == q.1 && !Value.beq p.2 q.2) || strPairsTie ps

/-- 番地 `a` のオブジェクトのインスタンス変数の表。 -/
def fieldsGet (h : Heap) (a : Nat) : Option (List (String × Value)) :=
  match h[a]? with
  | some (.fields fs) => some fs
  | _ => none

/-- 番地 `a` のオブジェクトのインスタンス変数の表（凍結したものも）。 -/
@[simp] def fieldsGetF (h : Heap) (a : Nat) : Option (List (String × Value)) :=
  match fieldsGet h a with
  | some fs => some fs
  | none => match h[a]? with
    | some (.frozen (.fields fs) _) => some fs
    | _ => none

/-! ## Struct（docs/decisions/2026-12-02-struct-retry.md） -/

/-- クラス `c` が Struct のクラスなら、そのメンバーの名前（ヒープの印 `HeapObj.strct` から）。 -/
def structMembersH : Heap → String → Option (List String)
  | [], _ => none
  | .strct c xs :: h, x => if c = x then some xs else structMembersH h x
  -- Data のクラスも同じ（メンバーの値はフィールド `@x`）
  | .dataC c xs :: h, x => if c = x then some xs else structMembersH h x
  | _ :: h, x => structMembersH h x

/-- クラス `c` が Data のクラスか。 -/
def isDataH : Heap → String → Bool
  | [], _ => false
  | .dataC c _ :: h, x => if c = x then true else isDataH h x
  | _ :: h, x => isDataH h x

/-- Struct・Data の `inspect` の頭。 -/
def structHead (h : Heap) (c : String) : String := if isDataH h c then "#<data " else "#<struct "

/-! ### ユーザーのクラスのオブジェクトの表示（docs/decisions/2026-12-19-user-inspect.md）

CRuby の `Object#inspect`・`Object#to_s` はオブジェクトのアドレスを `#<C:0x00007f...>` の形で出す。アドレスは実行ごとに
変わるので、意味論は決まった文字列 `objAddrShown` を出し、差分テストは CRuby・Spinel の出力のアドレスを同じ文字列に
置き換えてから比べる。アドレスを含む文字列は出力にだけ書き、値（`obj.inspect`・式展開・`[obj].inspect` など）にはしない
（値にすると、比べたり長さを数えたりして結果がアドレスに左右されうるので、意味論の対象外のまま）。 -/

/-- 出力に書くアドレスの代わり（`0x` と16桁。差分テストは CRuby・Spinel の `#<C:0x…` の16桁をこれに置き換える）。 -/
def objAddrShown : String := "0x0000000000000000"

/-- クラス `c` がユーザーのクラス（組み込みのクラス・内部の名前・Struct・Data でない）か。 -/
def userObjClass (h : Heap) (c : String) : Bool :=
  !(builtinClassNames.contains c) && !(reservedClassNames.contains c) &&
    !(["Regexp", "MatchData", "Encoding", "Class", "Thread::Mutex", "Thread::Queue"].contains c) &&
    !c.startsWith "%" && (structMembersH h c).isNone

/-- ユーザーのクラスのオブジェクトか。 -/
def Value.userObj (v : Value) (h : Heap) : Bool :=
  match v with
  | .ref c _ | .obj c _ => userObjClass h c
  | _ => false

/-- ユーザーのクラスのオブジェクトの `Object#to_s`（`#<C:0x…>`。出力にだけ書く）。 -/
def objToSShown (c : String) : String := "#<" ++ c ++ ":" ++ objAddrShown ++ ">"

/-- クラスに `inspect` がないとき、内部のメソッド `%inspect`（`objIntrospect`）が返す印（既定の `Object#inspect` で表示する）。
`%` で始まるクラス名はユーザーのクラスにならないので、ユーザーの `inspect` の値と取り違えない。 -/
def inspectDefaultMark : Value := .obj "%inspect" []

/-- Struct のオブジェクト（番地 `a`）のメンバー `x` の値（インスタンス変数 `@x` に置く。未代入なら nil）。 -/
def structField (h : Heap) (a : Nat) (x : String) : Value :=
  match fieldsGetF h a with
  | some fs => (fs.lookup ("@" ++ x)).getD .nil
  | none => .nil

/-- クラス `c` が `==`・`eql?`・`hash` のうちの `f` を定義しているか（印 `HeapObj.defines` を見る）。 -/
def definesH (h : Heap) (c f : String) : Bool :=
  h.any (fun o => match o with
    | .defines d g => d == c && g == f
    | _ => false)

/-- クラス `c` のオブジェクトの `==` がメソッドの呼び出しになるか: Comparable を include した（印 `HeapObj.incl`。`Comparable#==` は
`<=>` を呼ぶ）か、`==` を自分で定義した。 -/
def cmpClassH (h : Heap) (c : String) : Bool := (includedH h c).contains "Comparable" || definesH h c "=="

/-- 値 `v` を Hash のキーにすると、クラスで定義した `hash` か `eql?` を呼ぶか。 -/
@[simp] def ownKey (h : Heap) : Value → Bool
  -- 組み込みのクラスには定義できない
  | .ref "Array" _ | .ref "Hash" _ | .ref "Set" _ | .ref "String" _ => false
  | .ref c _ => definesH h c "hash" || definesH h c "eql?"
  | _ => false

/-- 番地 `a` の Hash の中身（`eqH` が使うのでここに置く。組、既定値、動いている `each` の数）。 -/
def hashGet (h : Heap) (a : Nat) : Option (List (Value × Value) × Value × Nat) :=
  match h[a]? with
  | some (.hash es d n) => some (es, d, n)
  | _ => none

/-- 番地 `a` の Hash の中身（凍結したものも）。 -/
@[simp] def hashGetF (h : Heap) (a : Nat) : Option (List (Value × Value) × Value × Nat) :=
  match hashGet h a with
  | some r => some r
  | none => match h[a]? with
    | some (.frozen (.hash es d n) _) => some (es, d, n)
    | _ => none

/-- 番地 `a` の、同一性で比べる Set の要素の表。 -/
def idHashGet (h : Heap) (a : Nat) : Option (List Value) :=
  match h[a]? with
  | some (.idHash ks) => some ks
  | _ => none

/-- 番地 `a` の、同一性で比べる Set の要素の表（凍結したものも）。 -/
def idHashGetF (h : Heap) (a : Nat) : Option (List Value) :=
  match h[a]? with
  | some (.idHash ks) => some ks
  | some (.frozen (.idHash ks) _) => some ks
  | _ => none

/-- 凍結をといた中身。 -/
def HeapObj.thaw : HeapObj → HeapObj
  | .frozen o _ => o
  | o => o

/-- どれも凍結していないことにしたヒープ（凍結したものを読むメソッドを、凍結していないときと同じ定義で動かすため）。 -/
def heapThaw (h : Heap) : Heap := h.map HeapObj.thaw

/-- `heapThaw h₀` で動かした後のヒープ `h` で、`h₀` で凍結していたものを元に戻す。 -/
def heapRefreeze : Heap → Heap → Heap
  | .frozen o b :: h₀, _ :: h => .frozen o b :: heapRefreeze h₀ h
  | _ :: h₀, o :: h => o :: heapRefreeze h₀ h
  | [], h => h
  | _, [] => []

/-! ### Hash のキーの比べ方（docs/decisions/2026-12-05-float-hash-keys.md）

CRuby の Hash はキーを `hash` と `eql?` で比べる（`rb_any_hash`・`rb_eql`）。意味論の値では、ほとんどのキーで `eql?` が値の
等しさと一致するが、Float には違いが2つある。
- -0.0 と 0.0: `0.0.eql?(-0.0)` は真で、`rb_dbl_hash` も -0.0 を 0.0 にそろえてから計算する。ビットの並びは違うので、
  キーを比べる前に `keyNorm` で -0.0 を 0.0 にそろえる。表に残すキーは、はじめに入れたほうのまま（CRuby と同じ）
- NaN: `rb_eql` は先頭で同一性を見て、違うオブジェクトなら `rb_float_eql`（C の `==`）で偽になる。同じ NaN のオブジェクト
  どうしだけが等しい。意味論の Float は同一性を持たないので、NaN どうしを比べる場面（表にもう NaN のキーがあるときに NaN で
  探す・足す、`-` の両辺に NaN がある、`==` の両辺の Hash に NaN のキーがある）は意味論の対象外にする。NaN で探して表に
  NaN のキーがなければ、どのキーとも `eql?` でないので見つからない -/

/-- Float の -0.0 か。 -/
def isNegZeroF (f : Float.Model) : Bool :=
  match f.unpack with
  | .zero .negative => true
  | _ => false

/-- NaN の Float か（意味論の NaN は1つにまとめてある）。 -/
def isNaNKey : Value → Bool
  | .float f => match f.unpack with
    | .notANumber => true
    | _ => false
  | _ => false

/-- Hash のキーとして比べる形: -0.0 を 0.0 にそろえ、ほかはそのまま。 -/
def keyNorm : Value → Value
  | .float f => if isNegZeroF f then .float posZero else .float f
  | v => v

/-- 組の列から、キー `k` と `eql?` で等しいキーの組の値を探す（-0.0 と 0.0 は同じキー）。 -/
def hashLookup (es : List (Value × Value)) (k : Value) : Option Value :=
  (es.map (fun p => (keyNorm p.1, p.2))).lookup (keyNorm k)

/-- 組の列に NaN のキーがあるか。 -/
def hasNaNKey (es : List (Value × Value)) : Bool := es.any (fun p => isNaNKey p.1)

/-- `eqH` が自分では決めず、意味論の対象外にする組。CRuby の `rb_equal` は先に同一性で比べ、違えば `==` を呼ぶ。
- 両方が NaN の Float: 同じオブジェクトかどうかで結果が変わる（`n = 0.0 / 0; [n] == [n]` は true、
  `[0.0 / 0] == [0.0 / 0]` は false）が、意味論の Float は値で同一性を持たない
- どちらかが Comparable を include したか `==` を定義したクラスのオブジェクト（番地が同じ組を除く。CRuby の `rb_equal` は同じオブジェクトなら
  `==` を呼ばない）: `==` がメソッドを呼ぶが、`eqH` はメソッドを呼べない。左辺が `==` を定義していない Struct・Data なら、違うクラスの
  右辺には中身を見ずに偽 -/
def eqUnknownH (h : Heap) : Value → Value → Bool
  | .float x, .float y => x.isNaN && y.isNaN
  | .ref c a, .ref d b => !(a = b && c = d) && (cmpClassH h c || (cmpClassH h d && !(c ≠ d && (structMembersH h c).isSome)))
  | .ref c _, _ => cmpClassH h c
  | _, .ref d _ => cmpClassH h d
  | _, _ => false

/-! ### ArithmeticSequence（docs/decisions/2026-12-04-arith-seq.md）

ブロックなしの `a.step(b, s)`・`(a..b).step(s)` が返す Enumerator::ArithmeticSequence は、意味論では Enumerator の
オブジェクトで、覚えたメソッドの名前が `%aseq_y`、レシーバが内部の配列 `[元のレシーバ, 始まり, 終わり, 幅, 端を含まないか]`
のもの（メソッドの本体は下の「Enumerator」の節）。 -/

/-- ArithmeticSequence の Enumerator が覚えるメソッドの名前（内部の配列の `%aseq_y`）。 -/
def aseqName : String := "%aseq_y"

/-- 書き方の印: `step`（引数なし）・`step:e`（終わり）・`step:es`（終わりと幅）・`step:s`（Range の幅）・`%:s`（Range#%）・
`step:to`・`step:by`・`step:to,by`・`step:by,to`（キーワード引数を書いた順）。これら以外（`by: nil` の `?`）は `inspect` が意味論の対象外。
返すのはメソッドの名前と、引数（キーワードならその名前）と内部の配列の何番目か。 -/
def aseqFormArgs : String → Option (String × List (Option String × Nat))
  | "step" => some ("step", [])
  | "step:e" => some ("step", [(none, 2)])
  | "step:es" => some ("step", [(none, 2), (none, 3)])
  | "step:s" => some ("step", [(none, 3)])
  | "%:s" => some ("%", [(none, 3)])
  | "step:to" => some ("step", [(some "to", 2)])
  | "step:by" => some ("step", [(some "by", 3)])
  | "step:to,by" => some ("step", [(some "to", 2), (some "by", 3)])
  | "step:by,to" => some ("step", [(some "by", 3), (some "to", 2)])
  | _ => none

/-- 番地 `a` のオブジェクトが ArithmeticSequence なら、始まり・終わり・幅・端を含まないかの4つ。 -/
def aseqParts (h : Heap) (a : Nat) : Option (List Value) :=
  match fieldsGet h a with
  | some fs =>
    if fs.lookup "@%meth" = some (.sym aseqName) then
      match fs.lookup "@%recv" with
      | some (.ref "Array" r) => (arrGet h r).map (·.drop 1)
      | _ => none
    else none
  | none => none

/-- バイトが決まらない ASCII-8BIT の String（`Marshal.dump` の結果）ならそのバイト。 -/
def binOf (h : Heap) : Value → Option (List Nat)
  | .ref "String" a => binGet h a
  | _ => none

/-- 一方がバイトの決まらない ASCII-8BIT の String（`Marshal.dump` の結果）の `==`（`rb_str_equal`）: 同じオブジェクトなら true、
String でなければ false、String どうしは意味論の対象外。 -/
def binEq (h : Heap) (v w : Value) : Except Error Bool :=
  match v, w with
  | .ref _ a, .ref _ b => if a = b then .ok true else binEq' h v w
  | _, _ => binEq' h v w
where
  binEq' (h : Heap) (v w : Value) : Except Error Bool :=
    let isStr (x : Value) : Bool := (binOf h x).isSome || (strView? h x).isSome
    if isStr v && isStr w then .error (.outOfModel "== with the result of Marshal.dump whose bytes are not determined")
    else .ok false

/-- Hash のキーや `eql?` で値の等しさで比べてよい Float: NaN でも -0.0 でもないもの。`Float.Model` はビットの並びなので、
この範囲ではビットが等しいことと `eql?`（`rb_float_eql` は C の `==`）が一致し、`rb_dbl_hash` も値で決まる。-0.0 は 0.0 と `eql?`
なのにビットが違い、NaN は同一性で比べる（`rb_eql` の先頭の `obj1 == obj2`）ので対象外にする。 -/
def floatKeyOk (f : Float.Model) : Bool :=
  match f.unpack with
  | .notANumber => false
  | .zero .negative => false
  | _ => true

/-- Range の端が、`eql?` で比べるのと値で比べるのが同じか（Float は `floatKeyOk`）。 -/
def rangeEndKeyOk : RangeEnd → Bool
  | .float f => floatKeyOk f
  | _ => true

/-- Rational・Complex の部分が、`eql?` で比べるのと値で比べるのが同じ数か（Rational を部分に持つ Complex は入れない）。 -/
def numKeyOk : Value → Bool
  | .int _ => true
  | .float f => floatKeyOk f
  | _ => false

/-- `keyNorm` で変わらず、ほかのキーと値の等しさで比べてよい Hash のキー: Integer と String（Symbol、nil・true・false、
NaN でも -0.0 でもない Float も）。Hash が受けつけるキーは `hashKeyIn`（-0.0 と NaN も）。 -/
def hashKeyOk : Value → Bool
  | .int _ => true
  | .str _ => true
  | .sym _ => true
  -- nil・true・false（`eql?` と `hash` が値で決まる。CRuby では特別な定数で、同一性で比べても値で比べても同じ）
  | .nil => true
  | .bool _ => true
  -- NaN でも -0.0 でもない Float（`floatKeyOk`）
  | .float f => floatKeyOk f
  -- クラスの値・端が Integer の Range（`eql?` と `hash` が中身で決まり、書き換えられない。docs/decisions/2026-12-24-value-object-keys.md）
  | .obj "Class" _ => true
  | .range _ _ _ => true
  | .frange lo hi _ => rangeEndKeyOk lo && rangeEndKeyOk hi
  | .obj "Rational" fs | .obj "Complex" fs => fs.all (fun p => numKeyOk p.2)
  | _ => false

/-- Hash のキーにできる値の種類: `hashKeyOk` と、どの Float も（-0.0 と NaN は `hashKeyIn` が表を見て決める）。 -/
def hashKeyLike : Value → Bool
  | .float _ => true
  | v => hashKeyOk v

-- Set をキーにする Hash の部品（docs/decisions/2026-12-14-set-rest.md。`hashSetKeyO`）。Hash の `==` などがキーを探すのにも使うので
-- `eqH` より前に置く
/-- 番地 `b` の Set の要素の表の番地（`@h`）。 -/
def setHashAddr (h : Heap) (b : Nat) : Option Nat :=
  match fieldsGet h b with
  | some fs => match Env.lookup fs "@h" with
    | .ref "Hash" c => some c
    | _ => none
  | none => none

/-- 番地 `b` の Set の要素。どれも `hashKeyOk` のときだけ（要素を `eql?` で比べるのが値の等しさと同じになる）。 -/
def setKeyElems (h : Heap) (b : Nat) : Option (List Value) :=
  match setHashAddr h b with
  | some c => match hashGetF h c with
    | some (es, _, _) => if es.all (fun p => hashKeyOk p.1) then some (es.map (·.1)) else none
    | none => none
  | none => none

/-- 要素の集まりとして同じか（`Set#eql?`。要素はどれも `hashKeyOk` で、どちらにも重なりはない）。 -/
def setSameElems (ks ks' : List Value) : Bool :=
  ks.length == ks'.length && ks.all (fun k => (hashLookup (ks'.map (·, Value.nil)) k).isSome)

/-- `hash` と `eql?` を自分で定義していない Struct・Data のオブジェクトか（メンバーで決まるので、中身で比べるキーになる）。 -/
def structKey (h : Heap) (v : Value) : Bool :=
  match v with
  | .ref c _ => (structMembersH h c).isSome && !ownKey h v
  | _ => false

/-- 要素 `ks` の Set と `eql?` で等しいキーの組を表から探す。表のキーに、`setKeyElems` で読めない Set などがあれば none
（等しいかを意味論で決めない）。 -/
def setKeyFind (h : Heap) (ks : List Value) : List (Value × Value) → Option (Option (Value × Value))
  | [] => some none
  | (k, v) :: r =>
    if hashKeyLike k then setKeyFind h ks r
    else match k with
      | .ref "Set" c => match setKeyElems h c with
        | some ks' => if setSameElems ks ks' then some (some (k, v)) else setKeyFind h ks r
        | none => none
      -- Array・Hash と、ユーザーのクラスのオブジェクトは、Set と等しくない（探す側の Set の `eql?` で比べるので、クラスの `eql?` は呼ばない）
      | .ref "Array" _ | .ref "Hash" _ => setKeyFind h ks r
      | _ => if k.userObj h || structKey h k then setKeyFind h ks r else none

/-! ### Array を Hash のキーにする（docs/decisions/2026-12-20-array-keys.md）

CRuby の Array は `hash` と `eql?` が要素で決まるので、Hash のキー（と `uniq`・`tally`・`group_by` の値）にできる。意味論は、要素が
`hashKeyOk` の値か、そういう Array（入れ子も）の Array だけを値で比べる（`keyForm`）。CRuby はキーを入れたときの `hash` を覚えて
おき、探すときはまず `hash` で、次に `eql?`（いまの中身）で比べるので、キーにした後で書き換えた Array は探しても見つからなく
なる（`rehash` するまで）。意味論はキーにしたときの形を、どこからも指されないヒープの配列 `[%akey 番地, 形…]` に残し
（`akeySnaps`）、いまの形が探すキーと同じなのに残した形と違うキーに当たったら意味論の対象外にする。 -/

/-- 中身で比べる組み込みの入れ物のキー（Array・Set・Hash）。これらを Hash のキーとして同一性で比べてはいけない。 -/
def refKey : Value → Bool
  | .ref "Array" _ | .ref "Set" _ | .ref "Hash" _ => true
  | _ => false

/-- `keyForm` が Array の始まりに置く印（要素の数つき。印は Ruby の値にならない）。 -/
def arrKeyTag (n : Nat) : Value := .ref "%akey[" n

/-- `keyForm` が Hash の始まりに置く印（組の数つき）。 -/
def hashFormTag (n : Nat) : Value := .ref "%hkey{" n

/-- `keyForm` が Struct・Data のオブジェクトの始まりに置く印（クラスとメンバーの数つき。クラスが違えば等しくない）。 -/
def structFormTag (c : String) (n : Nat) : Value := .ref ("%skey(" ++ c) n

/-- 形を並べる順を決める文字列。形に出てくる値（`hashKeyOk` の値と印）どうしなら、文字列が同じなら値も同じ。 -/
def formAtom : Value → String
  | .int n => "i" ++ toString n
  | .str s => "s" ++ s
  | .sym s => "y" ++ s
  | .nil => "n"
  | .bool b => if b then "t" else "f"
  | .float f => "d" ++ toString f.toBits.toNat
  | .ref c n => "r" ++ c ++ toString n
  | v => "?" ++ toString (repr v)

/-- 形 `a` が `b` より前か（`formAtom` の辞書式の順）。 -/
def formBefore : List Value → List Value → Bool
  | _, [] => false
  | [], _ :: _ => true
  | x :: a, y :: b => if x = y then formBefore a b else strBefore (formAtom x) (formAtom y)

/-- キーの形の順に並んだ組の形の列に、組 `p` を入れる。 -/
def formInsert (p : List Value × List Value) : List (List Value × List Value) → List (List Value × List Value)
  | [] => [p]
  | q :: r => if formBefore q.1 p.1 then q :: formInsert p r else p :: q :: r

/-- 組の形の列（キーの形と値の形）を、挿入した順によらない1つの形にする: 印の後に、キーの形の順に並べる
（CRuby の `Hash#hash` と `Hash#eql?` は組の順によらない）。 -/
def hashFormOf (ps : List (List Value × List Value)) : List Value :=
  hashFormTag ps.length :: (ps.foldr formInsert []).flatMap (fun p => p.1 ++ p.2)

/-- Hash のキーとして `eql?` で比べる形: `hashKeyOk` の値（書き換えできる String はいまの中身）はその値1つ、Array は印と要素の形を
並べたもの、Hash は `hashFormOf`（既定値は見ない）、Struct・Data のオブジェクトはクラスの印とメンバーの形。ほかの値と、入れ子が `fuel` より深い Array・Hash（自分を含むものも）は none。
形が等しいことと `eql?` が同じ。 -/
def keyForm (h : Heap) : Nat → Value → Option (List Value)
  | 0, _ => none
  | fuel + 1, .ref "Array" b =>
    match arrGetF h b with
    | some xs => (xs.mapM (fun x => keyForm h fuel x)).map (fun fs => arrKeyTag xs.length :: fs.flatten)
    | none => none
  | fuel + 1, .ref "Hash" b =>
    match hashGetF h b with
    | some (es, _, _) => (es.mapM (fun (p : Value × Value) =>
        match keyForm h fuel p.1, keyForm h fuel p.2 with
        | some fk, some fv => some (fk, fv)
        | _, _ => none)).map hashFormOf
    | none => none
  | fuel + 1, v =>
    let v := strDeref h v
    if hashKeyOk v then some [v]
    -- Struct・Data のオブジェクトは、クラスとメンバーの形（CRuby の `rb_struct_hash`・`rb_struct_eql`）
    else if structKey h v then
      match v with
      | .ref c a => match structMembersH h c with
        | some xs => (xs.mapM (fun x => keyForm h fuel (structField h a x))).map (fun fs => structFormTag c xs.length :: fs.flatten)
        | none => none
      | _ => none
    else none

/-- 番地 `b` の Array・Hash を Hash のキーにしたときに残した形（`hashArrKeyO`）。 -/
def akeySnaps (h : Heap) (b : Nat) : List (List Value) :=
  h.filterMap (fun o => match o with
    | .arr (.ref "%akey" c :: fm) => if c = b then some fm else none
    | _ => none)

/-- 番地 `b` の Array・Hash をキーにしたときの形 `fm` を残す、ヒープの末尾の配列。 -/
def akeySnapObj (b : Nat) (fm : List Value) : HeapObj := .arr (.ref "%akey" b :: fm)

/-- 形 `fk` が Hash の形か。 -/
def isHashForm : List Value → Bool
  | .ref "%hkey{" _ :: _ => true
  | _ => false

/-- 表のキー `ek` が Struct・Data のオブジェクトのときの `arrKeyMatch`（`hash`・`eql?` を定義したクラスのものは none）。 -/
def structKeyMatch (h : Heap) (fk : List Value) (ek : Value) : Option Bool :=
  match ek with
  | .ref _ c =>
    if structKey h ek then
      match keyForm h (h.length + 1) ek with
      | some fc =>
        if fc = fk then
          let ss := akeySnaps h c
          if ss.isEmpty then none
          else if ss.all (fun s => s = fk) then some true
          else if ss.all (fun s => s ≠ fk) then some false
          else none
        else some false
      | none => none
    else none
  | _ => none

/-- 表のキー `ek` が、形 `fk` の Array・Hash と `eql?` で等しいか。決められなければ none。CRuby は覚えた `hash` が `fk` の `hash` で、
いまの中身が `fk` のキーに当たる。Array・Hash のキーは、いまの形が `fk` でなければ等しくない。`fk` なら、残した形（覚えた `hash` は
そのどれか。キーを足す操作はどれも形を残す）がどれも `fk` なら等しく、どれも `fk` でなければ等しくない（`hash` はぶつからないと
する。ほかのキーの比べ方と同じ）。両方あれば、この Hash がどちらを覚えたかわからないので none。
クラスの違うキーと、`hashKeyLike` の値・ユーザーのクラスのオブジェクトは等しくない。 -/
def arrKeyMatch (h : Heap) (fk : List Value) (ek : Value) : Option Bool :=
  match ek with
  | .ref "Array" c =>
    match keyForm h (h.length + 1) ek with
    | some fc =>
      if fc = fk then
        let ss := akeySnaps h c
        if ss.isEmpty then none
        else if ss.all (fun s => s = fk) then some true
        else if ss.all (fun s => s ≠ fk) then some false
        else none
      else some false
    | none => none
  | .ref "Hash" c =>
    if !isHashForm fk then some false
    else match keyForm h (h.length + 1) ek with
    | some fc =>
      if fc = fk then
        let ss := akeySnaps h c
        if ss.isEmpty then none
        else if ss.all (fun s => s = fk) then some true
        else if ss.all (fun s => s ≠ fk) then some false
        else none
      else some false
    | none => none
  | .ref "Set" _ => some false
  | v => if hashKeyLike v || v.userObj h then some false else structKeyMatch h fk v

/-- 形 `fk` の Array・Hash のキーの組を表から探す（見つからなければ `some none`、決められなければ none）。 -/
def arrKeyFind (h : Heap) (fk : List Value) : List (Value × Value) → Option (Option (Value × Value))
  | [] => some none
  | p :: r =>
    match arrKeyMatch h fk p.1 with
    | some true => some (some p)
    | some false => arrKeyFind h fk r
    | none => none

/-- キー `k` が、Array・Hash なら、キーにしてから書き換えていない（いまの形があり、残した形がどれもそれ）。ほかのキーなら true。 -/
def arrKeyStable (h : Heap) (k : Value) : Bool :=
  match k with
  | .ref "Array" c | .ref "Hash" c =>
    match keyForm h (h.length + 1) k with
    | some fc => let ss := akeySnaps h c; !ss.isEmpty && ss.all (fun s => s = fc)
    | none => false
  | .ref _ c =>
    -- Struct・Data のキーも同じ。`hash`・`eql?` を定義したクラスのキーは、いまの `hash` を呼ばずには決められないので false
    if structKey h k then
      match keyForm h (h.length + 1) k with
      | some fc => let ss := akeySnaps h c; !ss.isEmpty && ss.all (fun s => s = fc)
      | none => false
    else !ownKey h k
  | _ => true

/-- 中身で比べるキー `k`（`refKey`）の組を表から探す。Array・Hash は `arrKeyFind`、Set は `setKeyFind`（キーにした Set は書き換えると
意味論の対象外になるので、いまの要素で比べてよい）。 -/
def refKeyFind (h : Heap) (es : List (Value × Value)) (k : Value) : Option (Option (Value × Value)) :=
  match k with
  | .ref "Array" _ | .ref "Hash" _ =>
    match keyForm h (h.length + 1) k with
    | some fk => arrKeyFind h fk es
    | none => none
  | .ref "Set" b =>
    match setKeyElems h b with
    | some ks => setKeyFind h ks es
    | none => none
  | _ =>
    if structKey h k then
      match keyForm h (h.length + 1) k with
      | some fk => arrKeyFind h fk es
      | none => none
    else none

/-- 値の等しさ（`hashLookup`）では比べられないキーか: 中身で比べるもの（`refKey` と Struct・Data）と、`hash`・`eql?` を定義したクラスのもの。 -/
def formKey (h : Heap) (v : Value) : Bool := refKey v || structKey h v || ownKey h v

/-- 別の Hash の組の列 `fs` でキー `k` を `eql?` で探す（`==`・`eql?`・`<=` が使う）: 中身で比べるキーは `refKeyFind`、ほかは
`hashLookup`。 -/
def hashLookupR (h : Heap) (fs : List (Value × Value)) (k : Value) : Except Error (Option Value) :=
  if refKey k then
    match refKeyFind h fs k with
    | some r => .ok (r.map (·.2))
    | none => .error (.outOfModel "a Hash key that is a Set, a Hash or an Array whose elements are not Hash keys in the semantics")
  else if structKey h k || ownKey h k then
    match refKeyFind h fs k with
    | some r => .ok (r.map (·.2))
    | none => .error (.outOfModel "looking up a Struct key, or a key whose class defines hash or eql?, in another Hash")
  else .ok (hashLookup fs k)

/-- `v == w`（Struct のオブジェクトはメンバーごとに `==` で比べる。CRuby の `rb_struct_equal`）。
Struct でない値は、これまでの `==`（`evalBinOp`）と同じ。同じクラスの別の Struct なら、メンバーを前から順に比べ、
違うものが見つかったら false。クラスが違えば false、同じオブジェクトなら true。
配列どうしは要素ごとに比べる（CRuby の `rb_ary_equal`）。同じ番地なら true、長さが違えば false、
そうでなければ要素を前から順に比べ、違うものが見つかったら false。配列と配列でないものは false（`to_ary` を持つ
オブジェクトは意味論にない）。比べる組が `eqUnknownH` なら意味論の対象外（docs/decisions/2026-12-03-array-eq.md）。
Hash どうしも組ごとに比べる（CRuby の `rb_hash_equal`）。同じ番地なら true、組の数が違えば false、そうでなければ
左辺の組を挿入した順にたどり、右辺に同じキーがなければ false、あれば値を `==` で比べて違えば false。既定値は比べない
（docs/decisions/2026-12-03-hash-eq.md。キーは `eql?` で探す `hashLookup`）。
`n` は入れ子の深さの上限（自分を含む Struct・配列は CRuby が再帰を見て true にするが、ここでは上限で意味論の対象外にする）。 -/
def eqH (mode : IntMode) (h : Heap) : Nat → Value → Value → Except Error Bool
  | 0, _, _ => .error (.outOfModel "== between structs nested too deep (or containing themselves)")
  | n + 1, v, w =>
    -- 書き換えできる String は中身の文字列で比べる（`String#==`）。ASCII-8BIT の String（`Marshal.dump` の結果）は `binEq`
    if v.isStrRef || w.isStrRef then
      if isByteRef h v || isByteRef h w then byteEqE h v w
      else if (binOf h v).isSome || (binOf h w).isSome then binEq h v w
      else (evalBinOp mode .eq (strDeref h v) (strDeref h w)).map Value.truthy
    else if eqUnknownH h v w then .error (.outOfModel "== that calls Comparable#== or compares NaN objects by identity")
    else
    match v, w with
    | .ref c a, .ref d b =>
      match structMembersH h c with
      | some xs =>
        if a = b then .ok true else if c ≠ d then .ok false
        else xs.allM (fun x => eqH mode h n (structField h a x) (structField h b x))
      | none =>
        if c = "Array" ∧ d = "Array" then
          if a = b then .ok true
          else
            match arrGetF h a, arrGetF h b with
            | some xs, some ys =>
              if xs.length = ys.length then (xs.zip ys).allM (fun p => eqH mode h n p.1 p.2) else .ok false
            | _, _ => .error (.outOfModel "dangling reference (cannot happen for programs run from the start)")
        -- Hash どうしは組ごとに比べる（CRuby の `rb_hash_equal`。既定値は比べない）
        else if c = "Hash" ∧ d = "Hash" then
          if a = b then .ok true
          else
            match hashGetF h a, hashGetF h b with
            | some (es, _, _), some (fs, _, _) =>
              if es.length = fs.length then
                -- キーは `eql?` で探す（`hashLookup`）。NaN のキーを、NaN のキーがある Hash で探すのは対象外
                es.allM (fun p =>
                  if isNaNKey p.1 && hasNaNKey fs then .error (.outOfModel "Hash#== with NaN keys on both sides (compared by identity)")
                  else match hashLookupR h fs p.1 with
                  | .ok (some w2) => eqH mode h n p.2 w2
                  | .ok none => .ok false
                  | .error e => .error e)
              else .ok false
            | _, _ => .error (.outOfModel "dangling reference (cannot happen for programs run from the start)")
        -- ArithmeticSequence どうしは始まり・終わり・幅・端を含まないかを `==` で比べる（`arith_seq_eq`）
        else if c = "Enumerator" ∧ d = "Enumerator" ∧ a ≠ b then
          match aseqParts h a, aseqParts h b with
          | some xs, some ys => (xs.zip ys).allM (fun p => eqH mode h n p.1 p.2)
          | _, _ => objEq v w
        else objEq v w
    | _, _ => (evalBinOp mode .eq v w).map Value.truthy

/-- `Array#-` が値で比べてよい要素（`eql?` と `hash` が値で決まり、同一性を見ても値で比べても同じになるもの）:
Integer・String・Symbol・nil・true・false。Float（NaN の同一性）・配列・Struct などは意味論の対象外にする。 -/
def eqlPlain : Value → Bool
  | .int _ | .str _ | .sym _ | .nil | .bool _ => true
  -- NaN でも -0.0 でもない Float（ビットの並びが値で決まり、`eql?` が値の等しさ）
  | .float f => floatKeyOk f
  | _ => false

/-- `Array#-` が `eql?` で比べてよい要素: `eqlPlain` と、どの Float も（-0.0 は `keyNorm` でそろえ、NaN は両辺を見る）。 -/
def eqlLike : Value → Bool
  | .float _ => true
  | v => eqlPlain v

/-- 要素と、`eql?` で比べる形（`keyForm`）の組。どの要素も形が決まるときだけ（Array の要素も値で比べる。
docs/decisions/2026-12-20-array-keys.md）。 -/
def formPairs (h : Heap) (xs : List Value) : Option (List (Value × List Value)) :=
  xs.mapM (fun x => (keyForm h (h.length + 1) x).map (fun fx => (x, fx)))

/-- 形が `p` と同じ組が `qs` にあるか（`eql?` で等しい要素があるか）。 -/
def formMem (qs : List (Value × List Value)) (p : Value × List Value) : Bool := qs.any (fun q => q.2 = p.2)

/-- 最初に出た形の組だけを残す。 -/
def formUniq (ps : List (Value × List Value)) : List (Value × List Value) :=
  ps.foldl (fun acc p => if formMem acc p then acc else acc ++ [p]) []

/-- `ary1 - ary2`（CRuby 4.0.4 の `rb_ary_diff`）: `ary2` が空なら `ary1` の写しを、そうでなければ `ary2` に `eql?` で
等しい要素がない `ary1` の要素を順に並べた新しい配列を返す。要素がどれも `eqlPlain` なら `eql?` は値の等しさ。 -/
def arrDiffO (a b : Nat) (st : St) : Outcome Value :=
  match arrGetF st.heap a, arrGetF st.heap b with
  | some xs, some ys =>
    if ys = [] then allocO "Array" (.arr xs) st
    -- Float はどれでもよく、`eql?` で比べる（-0.0 と 0.0 は等しい）。両辺に NaN があれば同一性で決まるので対象外
    else if xs.all eqlLike && ys.all eqlLike then
      if xs.any isNaNKey && ys.any isNaNKey then (.error (.outOfModel "Array#- with NaN on both sides (compared by identity)"), st)
      else allocO "Array" (.arr (xs.filter (fun x => !(ys.map keyNorm).contains (keyNorm x)))) st
    -- Array の要素は形（`keyForm`）で比べる
    else match formPairs st.heap xs, formPairs st.heap ys with
      | some ps, some qs => allocO "Array" (.arr ((ps.filter (fun p => !formMem qs p)).map (·.1))) st
      | _, _ => (.error (.outOfModel "Array#- with an element other than Integer, String, Symbol, nil, true, false, a Float or such Arrays"), st)
  | _, _ => (.error (.outOfModel "dangling reference (cannot happen for programs run from the start)"), st)

/-! ### 配列の `+`・`*`（docs/decisions/2026-12-12-array-methods.md） -/

/-- `ary1 + ary2`（`rb_ary_plus`）: つないだ新しい配列。 -/
def arrPlusO (a b : Nat) (st : St) : Outcome Value :=
  match arrGetF st.heap a, arrGetF st.heap b with
  | some xs, some ys => allocO "Array" (.arr (xs ++ ys)) st
  | _, _ => (.error (.outOfModel "dangling reference (cannot happen for programs run from the start)"), st)

/-- `ary * n`（`rb_ary_times`）: `n` 回くり返した新しい配列。負なら ArgumentError。長さが 2^30 を越えるものは意味論の対象外。 -/
def arrTimesO (a : Nat) (n : Int) (st : St) : Outcome Value :=
  match arrGetF st.heap a with
  | some xs =>
    if n < 0 then (.error (.exc "ArgumentError" "negative argument"), st)
    else if xs.length * n.toNat > 2 ^ 30 then (.error (.outOfModel "Array#* with a result longer than 2^30"), st)
    else allocO "Array" (.arr (List.replicate n.toNat xs).flatten) st
  | none => (.error (.outOfModel "dangling reference (cannot happen for programs run from the start)"), st)

/-- `ary * str`（`rb_ary_times` は String の引数なら `join`）。 -/
def arrTimesStrO (a : Nat) (sep : String) (st : St) : Outcome Value :=
  match arrGetF st.heap a with
  | some xs => liftE st (arrJoin (xs.map (strDeref st.heap)) sep)
  | none => (.error (.outOfModel "dangling reference (cannot happen for programs run from the start)"), st)

/-! ### Hash の部分集合の比較（docs/decisions/2026-12-12-hash-methods.md） -/

/-- つなぐ文字列（`join`・式展開）の1つ: 文字列はそのまま、数などは `to_s`。ほかのオブジェクトは `none`。 -/
def byteJoinView? (h : Heap) (v : Value) : Option (StrEnc × List Nat) :=
  match strView? h v with
  | some x => some x
  | none => if v.isObj then none else some (.utf8, strBytes v.toS)

/-- 文字列を左から順につなぐ（エンコーディングは `encJoin`。CRuby の `rb_str_buf_append`）。 -/
def byteConcat (e : StrEnc) (bs : List Nat) : List (StrEnc × List Nat) → Except Error (StrEnc × List Nat)
  | [] => .ok (e, bs)
  | (f, cs) :: r =>
    match encJoin e bs f cs with
    | some g => byteConcat g (bs ++ cs) r
    | none => .error (.exc "Encoding::CompatibilityError" (encClashMsg e f))

/-- バイト列の String を含む `join` と式展開（docs/decisions/2026-12-24-byte-literals.md）。`all7` は、つないだ結果が ASCII だけのときも
答えるか（式展開では、最初が数の `to_s` のときに後の部分のエンコーディングになるので答えない）。文字列にできない値があれば `err`。 -/
def byteJoinO (all7 : Bool) (vs : List Value) (sep : Option Value) (err : Error) (st : St) : Outcome Value :=
  let h := st.heap
  if vs.any (isByteRef h) = false && (sep.any (isByteRef h)) = false then (.error err, st) else
  match vs.mapM (byteJoinView? h), sep.mapM (byteJoinView? h) with
  | some (x :: xs), some sep =>
    let parts := match sep with
      | some s => xs.flatMap (fun y => [s, y])
      | none => xs
    match byteConcat x.1 x.2 parts with
    | .ok (e, bs) => if !all7 && bytesAscii bs then (.error err, st) else mkBytesO e bs st
    | .error e => (.error e, st)
  | _, _ => (.error err, st)

/-- 値の `==`（`eqH`）。Integer・Float・String などの `==` は Integer の範囲のモードによらない（`eqH_mode`）ので、
Hash のメソッドはモードを受け取らずに CRuby モードの `eqH` で比べる。 -/
def hashValEq (h : Heap) (v w : Value) : Except Error Bool := eqH .cruby h (h.length + 1) v w

/-- `es <= fs`（Hash の部分集合）: 組の数が多くなく、`es` のどの組も `fs` に同じキーがあって値が `==`（CRuby の `hash_le`）。
NaN のキーを NaN のキーがある Hash で探すのは意味論の対象外。 -/
def hashLe (h : Heap) (es fs : List (Value × Value)) : Except Error Bool :=
  if es.length > fs.length then .ok false
  else es.allM (fun p =>
    if isNaNKey p.1 && hasNaNKey fs then .error (.outOfModel "Hash#<= with NaN keys on both sides (compared by identity)")
    else match hashLookupR h fs p.1 with
    | .ok (some w) => hashValEq h p.2 w
    | .ok none => .ok false
    | .error e => .error e)

/-- Hash どうしの `<=`・`<`・`>=`・`>`（部分集合。docs/decisions/2026-12-12-hash-methods.md）。`h < g` も `g.send(:<, h)` と同じく
`hashSendMore` から呼ぶ。 -/
def hashCmpO (op : BinOp) (a b : Nat) (st : St) : Outcome Value :=
  match hashGetF st.heap a, hashGetF st.heap b with
  | some (es, _, _), some (fs, _, _) =>
    liftE st ((match op with
      | .le => hashLe st.heap es fs
      | .lt => if es.length < fs.length then hashLe st.heap es fs else .ok false
      | .ge => hashLe st.heap fs es
      | _ => if fs.length < es.length then hashLe st.heap fs es else .ok false).map .bool)
  -- `danglingError` と同じ（ここより後で定義している）
  | _, _ => (.error (.outOfModel "dangling reference (cannot happen for programs run from the start)"), st)

/-- バイト列の String がかかわる二項演算（docs/decisions/2026-12-24-byte-literals.md）: `+`（`encJoin`。合わせられなければ
Encoding::CompatibilityError）、`*`（右が Integer）、`==`・`!=`（`byteEqE`）、`<` などの比較（バイトの辞書順。バイトが同じでも比べられない
組は意味論の対象外）。どちらもバイト列の String でなければ `none`。 -/
def byteBinO (op : BinOp) (v w : Value) (st : St) : Option (Outcome Value) :=
  let h := st.heap
  if (isByteRef h v || isByteRef h w) = false then none else
  let cmp (f : Int → Bool) : Option (Outcome Value) :=
    match strView? h v, strView? h w with
    | some (e, bs), some (g, cs) =>
      let r := bytesCmp bs cs
      if r = 0 ∧ (encJoin e bs g cs).isNone then none else some (.ok (.bool (f r)), st)
    | _, _ => none
  match op, w with
  | .eq, _ => some (liftE st ((byteEqE h v w).map .bool))
  | .ne, _ => some (liftE st ((byteEqE h v w).map (fun x => .bool !x)))
  | .add, _ =>
    match strView? h v, strView? h w with
    | some (e, bs), some (g, cs) =>
      match encJoin e bs g cs with
      | some r => some (mkBytesO r (bs ++ cs) st)
      | none => some (.error (.exc "Encoding::CompatibilityError" (encClashMsg e g)), st)
    | _, _ => none
  | .mul, .int n =>
    match strView? h v with
    | some (e, bs) =>
      if n < 0 then some (.error (.exc "ArgumentError" "negative argument"), st)
      else if bs.length * n.toNat ≤ 1000000 then some (mkBytesO e (List.replicate n.toNat bs).flatten st)
      else none
    | none => none
  | .lt, _ => cmp (· < 0)
  | .le, _ => cmp (· ≤ 0)
  | .gt, _ => cmp (0 < ·)
  | .ge, _ => cmp (0 ≤ ·)
  | _, _ => none

/-- 片方が String の参照の二項演算: 中身の文字列どうしなら `evalBinOp`、バイト列の String がかかわれば `byteBinO`。 -/
def strBinO (mode : IntMode) (op : BinOp) (v w : Value) (st : St) : Outcome Value :=
  match v, w with
  | .str a, .str b => liftE st (evalBinOp mode op (.str a) (.str b))
  | v, w => (byteBinO op v w st).getD (liftE st (evalBinOp mode op v w))

@[simp] theorem strBinO_str (mode : IntMode) (op : BinOp) (a b : String) (st : St) :
    strBinO mode op (.str a) (.str b) st = liftE st (evalBinOp mode op (.str a) (.str b)) := rfl

@[simp] theorem strBinO_str_int (mode : IntMode) (op : BinOp) (a : String) (n : Int) (st : St) :
    strBinO mode op (.str a) (.int n) st = liftE st (evalBinOp mode op (.str a) (.int n)) := rfl

/-- 二項演算（両辺がヒープのオブジェクトの `==`・`!=` は `eqH` で比べる。ほかは `evalBinOp`）。
左辺がヒープのオブジェクトでなければ `evalBinOp` そのもの。 -/
def binopO (mode : IntMode) (op : BinOp) (v w : Value) (st : St) : Outcome Value :=
  -- 左辺が書き換えできる String で右辺が文字列か String なら、中身の文字列にしてから計算する（`s + t`・`s == "a"`）。
  -- 右辺が Integer の `s * 3` と、左辺が文字列の値の `"a" + s`・`"a" == s` も同じ。ほかの右辺（`s * x` の x が数以外など）は
  -- `evalBinOp` のまま（`.ref` を断る）
  match v with
  | .ref c a =>
    match w with
    | .ref d b =>
      if op = .eq then liftE st ((eqH mode st.heap (st.heap.length + 1) (.ref c a) (.ref d b)).map .bool)
      else if op = .ne then liftE st ((eqH mode st.heap (st.heap.length + 1) (.ref c a) (.ref d b)).map (fun x => .bool !x))
      -- 配列どうしの `-`
      else if op = .sub ∧ c = "Array" ∧ d = "Array" then arrDiffO a b st
      -- 配列どうしの `+`
      else if op = .add ∧ c = "Array" ∧ d = "Array" then arrPlusO a b st
      else if c = "String" ∨ d = "String" then strBinO mode op (strDeref st.heap (.ref c a)) (strDeref st.heap (.ref d b)) st
      -- Hash どうしの部分集合の比較（`hashCmpO`）
      else if c = "Hash" ∧ d = "Hash" ∧ (op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge) then hashCmpO op a b st
      else liftE st (evalBinOp mode op (.ref c a) (.ref d b))
    | .str t =>
      if c = "String" then strBinO mode op (strDeref st.heap (.ref c a)) (.str t) st
      -- 配列と文字列の `*`（`join`）
      else if op = .mul ∧ c = "Array" then arrTimesStrO a t st
      else liftE st (evalBinOp mode op (.ref c a) (.str t))
    -- 左辺が書き換えできる String で右辺が Integer（`s * 3`）
    | .int n =>
      if c = "String" then strBinO mode op (strDeref st.heap (.ref c a)) (.int n) st
      -- 配列と Integer の `*`（くり返し）
      else if op = .mul ∧ c = "Array" then arrTimesO a n st
      else liftE st (evalBinOp mode op (.ref c a) (.int n))
    | w => liftE st (evalBinOp mode op (.ref c a) w)
  -- 左辺が文字列の値で右辺が書き換えできる String（`"a" == s`・`"a" + s`）
  | .str t =>
    match w with
    | .ref d b =>
      if d = "String" then strBinO mode op (.str t) (strDeref st.heap (.ref d b)) st
      else liftE st (evalBinOp mode op (.str t) (.ref d b))
    | w => liftE st (evalBinOp mode op (.str t) w)
  | v => liftE st (evalBinOp mode op v w)

/-- Comparable が定義する比較の演算子のメソッド名。`!=` は Ruby では BasicObject#!=（`!(a == b)`）だが、
Comparable を include したクラスでは `==` が Comparable#== になるので、同じ形のメソッドを Comparable の側に置く。 -/
def BinOp.cmpName? : BinOp → Option String
  | .lt => some "<" | .le => some "<=" | .gt => some ">" | .ge => some ">="
  | .eq => some "==" | .ne => some "!="
  | _ => none

/-- ヒープに置いたものが変わっていないか。書き換えられるもの（インスタンス変数・配列・セル・Hash・書き換えできる String）は
中身を、書き換えられないもの（Proc・呼び出しの印など）は種類を比べる。 -/
def HeapObj.same : HeapObj → HeapObj → Bool
  | .fields a, .fields b => decide (a = b)
  | .arr a, .arr b => decide (a = b)
  | .cell a, .cell b => decide (a = b)
  | .hash a d n, .hash b e k => decide (a = b) && decide (d = e) && n == k
  | .idHash a, .idHash b => decide (a = b)
  | .defines a f, .defines b g => a == b && f == g
  | .strBuf a, .strBuf b => a == b
  | .strLock a, .strLock b => a == b
  | .const a v, .const b w => a == b && decide (v = w)
  | .cls a p, .cls b q => a == b && p == q
  | .strct a ms, .strct b ns => a == b && ms == ns
  | .dataC a ms, .dataC b ns => a == b && ms == ns
  | .incl a ms, .incl b ns => a == b && ms == ns
  | .proc .., .proc .. => true
  | .procComp .., .procComp .. => true
  | .procCurry .., .procCurry .. => true
  | .home, .home => true
  | .byteStr e a, .byteStr f b => e == f && a == b
  | .bin a, .bin b => a == b
  | .frozen a x, .frozen b y => a.same b && x == y
  | _, _ => false

/-- 2つのヒープが同じか（`HeapObj.same`）。 -/
def heapSame (a b : Heap) : Bool := a.length == b.length && (a.zip b).all fun p => p.1.same p.2

/-- 値を返すだけのメソッドの呼び出し。前からあったものと出力を変えなければ値だけを取り出し（新しく置いたものは、値が指さなければ
どこからもたどれない）、変えたら意味論の対象外。 -/
def pureCallO (inv : String → List Value → St → Outcome Value) (f : String) (vs : List Value) (st : St) : Except Error Value :=
  match inv f vs st with
  | (.error .outOfFuel, _) => .error .outOfFuel
  | (.error (.outOfModel m), _) => .error (.outOfModel m)
  | (r, st2) =>
    if st2.out = st.out ∧ heapSame st.heap (st2.heap.take st.heap.length) = true then
      match r with
      | .ok v => .ok v
      | .error (.exc c m w) => .error (.exc c m w)
      | .error _ => .error (.outOfModel "hash or eql? that leaves by a jump")
    else .error (.outOfModel "hash or eql? that has a side effect")

/-- `==` を自分で定義したクラスのオブジェクトの、同じオブジェクトどうしの `==`。`a == a` と書けば呼ぶが、組み込みの操作の中（`include?` など。
`rb_equal`）では呼ばずに真になる。どちらでも同じになる、何も変えずに true を返すときだけ値を決める。 -/
def ownSelfEqO (inv : String → List Value → St → Outcome Value) (c : String) (v : Value) (st : St) : Outcome Value :=
  match pureCallO inv (methodKey c "==") [v, v] st with
  | .ok (.bool true) => (.ok (.bool true), st)
  | .error .outOfFuel => (.error .outOfFuel, st)
  | _ => (.error (.outOfModel "== of an object with itself that is not simply true"), st)

/-- 呼び出しの結果の値を true か false にする（CRuby の `num_equal` は、相手の `==` が返した値を真偽値に直して返す）。 -/
def boolO : Outcome Value → Outcome Value
  | (.ok v, st) => (.ok (.bool v.truthy), st)
  | r => r

/-- 二項演算の呼び出し（docs/decisions/2026-12-02-module-comparable.md）。
- 左辺が Comparable を include したクラスのオブジェクトで、演算子が比較（`< <= > >= == !=`）なら、そのクラスのメソッド
  `C#<` などを呼ぶ（`inv`）。ただし `a == a`（同じオブジェクト）は Comparable#== と同じく `<=>` を呼ばずに true
- 左辺が Integer・Float で右辺が Comparable のオブジェクトの `==`・`!=` は、CRuby の `Integer#==`（`num_equal`）と同じく
  右辺の `==` を左右を入れ替えて呼び、結果を true か false にする（`!=` は `!(a == b)`）
- ほかは `binopO` -/
def binopD (mode : IntMode) (inv : String → List Value → St → Outcome Value) (op : BinOp) (v w : Value) (st : St) :
    Outcome Value :=
  match v with
  | .ref "Set" _ => inv (methodKey "Set" op.name) [v, w] st
  -- Rational・Complex は自分のメソッド（docs/decisions/2026-12-15-rational-complex.md）
  | .obj c _ => if c = "Rational" ∨ c = "Complex" ∨ c = "Time" then inv (methodKey c op.name) [v, w] st else binopO mode op v w st
  | .ref c a =>
    match op.cmpName? with
    | some f =>
      if cmpClassH st.heap c then
        match op, w with
        | .eq, .ref _ b =>
          if a = b then (if definesH st.heap c "==" then ownSelfEqO inv c v st else (.ok (.bool true), st))
          else inv (methodKey c f) [v, w] st
        | _, _ => inv (methodKey c f) [v, w] st
      else binopO mode op v w st
    | none => binopO mode op v w st
  | .int _ | .float _ =>
    match op, w with
    | .eq, .ref d _ => if cmpClassH st.heap d then boolO (inv (methodKey d "==") [w, v] st) else binopO mode op v w st
    | .ne, .ref d _ => if cmpClassH st.heap d then boolO (inv (methodKey d "!=") [w, v] st) else binopO mode op v w st
    -- 右辺が Rational・Complex なら、右辺の `%rop+` などが左辺を Rational・Complex（Float なら右辺を Float）に直して計算する
    -- （CRuby の `coerce`）
    | _, .obj d _ => if d = "Rational" ∨ d = "Complex" then inv (methodKey d ("%rop" ++ op.name)) [w, v] st else binopO mode op v w st
    | _, _ => binopO mode op v w st
  | _ => binopO mode op v w st

/-- 番地 `a` の中身を置き換える。 -/
def St.setHeap (st : St) (a : Nat) (o : HeapObj) : St := { st with heap := st.heap.set a o }

/-- 番地 `a` が、ブロックつきのメソッドがいま読んでいる String（`HeapObj.strLock`）か。 -/
def strIsLocked (h : Heap) (a : Nat) : Bool :=
  match h[a]? with
  | some (.strLock _) => true
  | _ => false

/-- 番地 `a` の書き換えできる String に、読んでいる途中の印をつける。 -/
def strLock (st : St) (a : Nat) : St :=
  match st.heap[a]? with
  | some (.strBuf t) => st.setHeap a (.strLock t)
  | _ => st

/-- 番地 `a` の String の、読んでいる途中の印を外す。 -/
def strUnlock (st : St) (a : Nat) : St :=
  match st.heap[a]? with
  | some (.strLock t) => st.setHeap a (.strBuf t)
  | _ => st

@[simp] theorem strUnlock_strBuf {st : St} {a : Nat} {t : String} (h : st.heap[a]? = some (.strBuf t)) :
    strUnlock st a = st := by simp [strUnlock, h]

@[simp] theorem strUnlock_env (st : St) (a : Nat) : (strUnlock st a).env = st.env := by
  unfold strUnlock; split <;> rfl

@[simp] theorem strUnlock_out (st : St) (a : Nat) : (strUnlock st a).out = st.out := by
  unfold strUnlock; split <;> rfl

@[simp] theorem strUnlock_frames (st : St) (a : Nat) : (strUnlock st a).frames = st.frames := by
  unfold strUnlock; split <;> rfl

@[simp] theorem strUnlock_heap_set (st : St) (a : Nat) (o : HeapObj) :
    (strUnlock st a).heap.set a o = st.heap.set a o := by
  unfold strUnlock; split <;> simp [St.setHeap]

def danglingError : Error := .outOfModel "dangling reference (cannot happen for programs run from the start)"

/-- 添字の正規化: 負の添字は後ろから数える。 -/
def normIndex (len : Nat) (i : Int) : Int := if i < 0 then i + len else i

/-- `ary[i]`。範囲外なら nil。 -/
def arrIndex (xs : List Value) (i : Int) : Value :=
  let j := normIndex xs.length i
  if 0 ≤ j ∧ j < xs.length then xs.getD j.toNat .nil else .nil

/-- `ary[i] = v` の後の中身。末尾より後ろなら間を nil で埋める。負で先頭より前なら IndexError（2026-11-30 に Spinel でも同じことを確認）。 -/
def arrSet (xs : List Value) (i : Int) (v : Value) : Except Error (List Value) :=
  let j := normIndex xs.length i
  if j < 0 then .error (.exc "IndexError" s!"index {i} too small for array; minimum: -{xs.length}")
  else if j < xs.length then .ok (xs.set j.toNat v)
  else .ok (xs ++ List.replicate (j.toNat - xs.length) .nil ++ [v])

/-! ## 配列と入れ子のコレクションの表示（docs/decisions/2026-12-01-show-collections.md） -/

/-- Hash の `inspect` でのキーの部分（Symbol を足した）。CRuby 3.4 から、Symbol のキーは `a: 1`
（`=` で終わる名前は `"a=": 1`）、ほかのキーは `k => 1` の形（CRuby 4.0.4 と Spinel で同じ。2026-12-02 に確認）。 -/
def hashKeyShow? : Value → Option String
  | .sym s =>
    if symSimple s then
      if s.toList.getLast? = some '=' then some ("\"" ++ s ++ "\": ") else some (s ++ ": ")
    else none
  | v => (valInspect? v).map (· ++ " => ")

/-- 要素の文字列を `[a, b]` の形につなぐ。 -/
def arrBrackets (ps : List String) : String := "[" ++ ", ".intercalate ps ++ "]"

/-- 組の文字列を `{a, b}` の形につなぐ。 -/
def hashBraces (ps : List String) : String := "{" ++ ", ".intercalate ps ++ "}"

/-- 番地 `a` の Set の要素（インスタンス変数 `@h` の Hash のキーを挿入順に。docs/decisions/2026-12-14-set.md）。 -/
def setKeysH (h : Heap) (a : Nat) : Option (List Value) :=
  match h[a]? with
  | some (.fields fs) =>
    match fs.lookup "@h" with
    | some (.ref "Hash" b) => ((hashGetF h b).map (fun t => t.1.map (·.1))).orElse (fun _ => idHashGetF h b)
    | _ => none
  | _ => none

/-- Enumerator（番地 `a`）の `inspect` に出す受け手・メソッドの名前・引数（`inspect_enumerator`。
docs/decisions/2026-12-17-rationalize-eps.md）。インスタンス変数は `enumrRecv`・`enumrMeth`・`enumrArg`（`@%recv` など）。
覚えたメソッドの名前がそのまま出るものだけ（Hash の `each` は `%each_assoc` を覚える）。引数を省けたもの（`cycle`・`min_by`・
`permutation`・`with_index` など、省いたときに覚える値と区別できない）、Lazy・ArithmeticSequence・chunk などは none（意味論の対象外）。 -/
def enumrShow? (h : Heap) (a : Nat) : Option (Value × String × List Value) :=
  match h[a]? with
  | some (.fields fs) =>
    match fs.lookup "@%recv", fs.lookup "@%meth", fs.lookup "@%arg" with
    | some r, some (.sym f), some v =>
      if f = "%each_assoc" then some (r, "each", [])
      else if ["each", "map", "collect", "select", "filter", "find_all", "reject", "filter_map", "flat_map",
          "each_with_index", "times", "each_char", "reverse_each", "each_index", "each_entry"].contains f then some (r, f, [])
      else if ["each_slice", "each_cons", "each_with_object", "upto", "downto", "combination", "repeated_combination",
          "repeated_permutation", "gsub", "gsub!"].contains f then some (r, f, [v])
      -- 引数を省けるものは、省くと nil を覚える（`min_by(n)`・`max_by(n)` は Spinel が別の文字列にする）
      else if ["cycle", "permutation"].contains f && v != .nil then some (r, f, [v])
      -- 2引数の `upto`（引数の組 `[終わり, 端を含まないか]` を覚える）
      else if f = "%upto_x" then
        match v with
        | .ref "Array" b => (arrGet h b).map (r, "upto", ·)
        | _ => none
      else none
    | _, _, _ => none
  | _ => none

/-- ArithmeticSequence（番地 `a`）の `inspect` に出す元のレシーバ・メソッドの名前・引数（`arith_seq_inspect`。
docs/decisions/2026-12-21-aseq-inspect.md）。書き方の印 `@%form` を読み、引数は内部の配列 `[元のレシーバ, 始まり, 終わり, 幅, 端]`
から取る（キーワード引数はその名前つき）。印のないもの・読めない印は none（意味論の対象外）。 -/
def aseqShow? (h : Heap) (a : Nat) : Option (Value × String × List (Option String × Value)) :=
  match fieldsGet h a with
  | some fs =>
    match fs.lookup "@%form", fs.lookup "@%recv" with
    | some (.sym t), some (.ref "Array" w) =>
      match aseqFormArgs t, arrGet h w with
      | some (f, ps), some (r :: rest) => (ps.mapM (fun (p : Option String × Nat) => (rest[p.2 - 1]?).map (p.1, ·))).map (r, f, ·)
      | _, _ => none
    | _, _ => none
  | none => none

/-- `inspect`。配列は `[e1, e2]`、Hash は `{k1 => v1}` で、要素を入れ子まで表示する。
`stk` は表示している途中の配列・Hash の番地（CRuby の `rb_exec_recursive` が `inspect` ごとに持つ表）で、
もう一度出てきたら `[...]`・`{...}` と書く（自分を含む配列）。値オブジェクト・Proc などは none（意味論の対象外）。
fuel は入れ子の深さの上限で、`inspectTop?` はヒープの大きさ + 1 を渡す（表示している途中の番地はどれも違うので、深さはそれで足りる）。 -/
def inspectV? (h : Heap) : Nat → List Nat → Value → Option String
  | 0, _, _ => none
  | fuel + 1, stk, v =>
    match v with
    | .ref "Array" a =>
      if a ∈ stk then some "[...]" else
      match arrGetF h a with
      | some xs => (xs.mapM (inspectV? h fuel (a :: stk))).map arrBrackets
      | none => none
    | .ref "Hash" a =>
      if a ∈ stk then some "{...}" else
      match hashGetF h a with
      | some (es, _, _) =>
        (es.mapM (fun (p : Value × Value) => do
          -- Set のキーは `Set[1, 2] => v`（docs/decisions/2026-12-14-set-rest.md）
          let k ← match p.1 with
            | .ref "Set" b => (inspectV? h fuel (a :: stk) (.ref "Set" b)).map (· ++ " => ")
            -- Array のキーは `[1, 2] => v`（docs/decisions/2026-12-20-array-keys.md）
            | .ref "Array" b => (inspectV? h fuel (a :: stk) (.ref "Array" b)).map (· ++ " => ")
            -- Hash のキーは `{a: 1} => v`（docs/decisions/2026-12-23-set-hash-rest.md）
            | .ref "Hash" b => (inspectV? h fuel (a :: stk) (.ref "Hash" b)).map (· ++ " => ")
            | .ref c b => if (structMembersH h c).isSome then (inspectV? h fuel (a :: stk) (.ref c b)).map (· ++ " => ") else hashKeyShow? p.1
            | k => hashKeyShow? k
          let w ← inspectV? h fuel (a :: stk) p.2
          pure (k ++ w))).map hashBraces
      | none => none
    -- 書き換えできる String は中身の inspect
    | .ref "String" a =>
      match strGetF h a with
      | some t => strInspect? t
      | none =>
        match byteGet h a with
        -- バイト列の String（docs/decisions/2026-12-19-byte-strings.md）
        | some (e, bs) => some (bytesInspect e bs)
        -- ASCII-8BIT の String（`Marshal.dump` の結果。バイトが決まっているときだけ）
        | none => none
    -- Set は `Set[1, 2]`
    | .ref "Set" a =>
      match setKeysH h a with
      | some ks => (ks.mapM (inspectV? h fuel (a :: stk))).map (fun ts => "Set[" ++ ", ".intercalate ts ++ "]")
      | none => none
    -- Enumerator は `#<Enumerator: 受け手:メソッド(引数)>`（`enumrShow?`。自分を含むものは意味論の対象外）
    | .ref "Enumerator" a =>
      if a ∈ stk then none else
      -- ArithmeticSequence は `(元のレシーバ.メソッド(引数))`。レシーバが Range なら括弧でくくる（`aseqShow?`）
      match aseqShow? h a with
      | some (r, f, args) => do
        let rs ← inspectV? h fuel (a :: stk) r
        let ts ← args.mapM (fun (p : Option String × Value) =>
          (inspectV? h fuel (a :: stk) p.2).map (fun t => match p.1 with | some k => k ++ ": " ++ t | none => t))
        pure ("(" ++ (if r.className = "Range" then "(" ++ rs ++ ")" else rs) ++ "." ++ f ++
          (if ts.isEmpty then "" else "(" ++ ", ".intercalate ts ++ ")") ++ ")")
      | none =>
      match enumrShow? h a with
      | some (r, f, args) => do
        let rs ← inspectV? h fuel (a :: stk) r
        let ts ← args.mapM (inspectV? h fuel (a :: stk))
        let as := if ts.isEmpty then "" else "(" ++ ", ".intercalate ts ++ ")"
        pure ("#<Enumerator: " ++ rs ++ ":" ++ f ++ as ++ ">")
      | none => none
    -- Struct は `#<struct C a=1, b=nil>`（メンバーの値は inspect。自分を含むものは意味論の対象外）
    | .ref c a =>
      match structMembersH h c with
      | some xs =>
        if a ∈ stk then none else
        (xs.mapM (fun x => (inspectV? h fuel (a :: stk) (structField h a x)).map (fun t => x ++ "=" ++ t))).map
          (fun ps => structHead h c ++ c ++ " " ++ ", ".intercalate ps ++ ">")
      | none => valInspect? (.ref c a)
    | v => valInspect? v

/-- いちばん外側の `inspect`。 -/
def inspectTop? (h : Heap) (v : Value) : Option String := inspectV? h (h.length + 1) [] v

/-- 既定の `Object#inspect` に出すインスタンス変数: `@` で始まる名前（内部の `%keyed` などは除く）を、最初に代入した順に
（表は最初に代入した順の逆。`Env.put`）。 -/
def ivarsShown (fs : List (String × Value)) : List (String × Value) :=
  (fs.filter (fun p => p.1.startsWith "@" && !p.1.toList.contains '%')).reverse

/-- 既定の `Object#inspect`: インスタンス変数がなければ `Object#to_s` と同じ `#<C:0x…>`、あれば `#<C:0x… @a=1, @b=2>`
（`ivs` は名前と値、`ts` は値の `inspect`）。 -/
def objInspectShown (c : String) (ivs : List (String × Value)) (ts : List String) : String :=
  if ivs.isEmpty then objToSShown c
  else "#<" ++ c ++ ":" ++ objAddrShown ++ " " ++ ", ".intercalate ((ivs.zip ts).map (fun (p, t) => p.1 ++ "=" ++ t)) ++ ">"

/-! ### 凍結したものへの書き込み（docs/decisions/2026-12-22-freeze.md）

CRuby の `rb_error_frozen_object` のメッセージは `can't modify frozen C: ` と受け手の `inspect`。 -/

/-- FrozenError のメッセージに入れる `v` の `inspect`。`inspectTop?` で決まらないユーザーのクラスのオブジェクトは、プログラムがメッセージを
値として読まず、クラスが `inspect` を定義していないとき（`harness/ast.rb` が調べ、凍結の印の `Bool` が false）だけ、アドレスを
決まった文字列にした既定の表示にする。 -/
def frozenInspect? (h : Heap) (v : Value) : Option String :=
  let h' := heapThaw h
  match inspectTop? h' v with
  | some t => some t
  | none =>
    match v with
    | .ref c a =>
      match h[a]? with
      | some (.frozen (.fields fs) false) =>
        if userObjClass h c then
          ((ivarsShown fs).mapM (fun p => inspectTop? h' p.2)).map (objInspectShown c (ivarsShown fs))
        else none
      | _ => none
    | _ => none

/-- 凍結した `v` を書き換えようとしたときの例外。 -/
def frozenErr (h : Heap) (v : Value) : Error :=
  match frozenInspect? h v with
  | some t => .exc "FrozenError" s!"can't modify frozen {v.className}: {t}"
  | none => .outOfModel "FrozenError for an object that is not shown in the semantics"

/-- 凍結した配列を書き換えるメソッド。どの引数でも、書き換えるものがなくても FrozenError（CRuby の `rb_ary_modify_check`）。 -/
def arrMutNames : List String := ["<<", "[]=", "append", "clear", "compact!", "concat", "fill", "flatten!", "insert", "pop",
  "prepend", "push", "replace", "reverse!", "rotate!", "shift", "shuffle!", "slice!", "sort!", "uniq!", "unshift"]

/-- 凍結した配列を、消すものがあるときだけ FrozenError にするメソッド。 -/
def arrMutIfNames : List String := ["delete", "delete_at"]

/-- 凍結した Hash を書き換えるメソッド（CRuby の `rb_hash_modify_check`）。 -/
def hashMutNames : List String := ["[]=", "clear", "compact!", "compare_by_identity", "default=", "default_proc=", "delete", "merge!",
  "rehash", "replace", "shift", "store", "transform_keys!", "update"]

/-- 長さが大きすぎる配列を作ろうとしたときの ArgumentError か。 -/
def Error.isSizeTooBig : Error → Bool
  | .exc "ArgumentError" "array size too big" _ => true
  | _ => false

/-- 凍結したもの（番地 `a`、値 `v`）へのブロックなしの組み込みのメソッド。`run` は、どれも凍結していないことにしたヒープで動かす
同じメソッドの定義。`muts` の名前は、引数が正しい（`run` が正常に終わる）とき FrozenError。`ifs` の名前は `run` が書き換えたときだけ
FrozenError。ほかの名前は `run` の結果で、書き換えていたら意味論の対象外（表の漏れを黙って通さない）。 -/
def frozenSendO (muts ifs : List String) (v : Value) (a : Nat) (f : String) (same : Heap → Heap → Bool)
    (run : St → Outcome Value) (st : St) : Outcome Value :=
  if isFrozenAt st.heap a then
    let h' := heapThaw st.heap
    match run { st with heap := h' } with
    | (.ok w, s) =>
      if muts.contains f then (.error (frozenErr st.heap v), st)
      else if same h' s.heap then (.ok w, { s with heap := heapRefreeze st.heap s.heap })
      else if ifs.contains f then (.error (frozenErr st.heap v), st)
      else (.error (.outOfModel s!"{v.className}#{f} that modifies a frozen object"), st)
    | (.error e, _) =>
      -- `slice!(i, n)` の長さのあふれは凍結の検査（`rb_ary_modify_check`）の後に見つかるので、FrozenError が先
      if f = "slice!" ∧ e.isSizeTooBig then (.error (frozenErr st.heap v), st)
      else if muts.contains f || ifs.contains f then
        (.error (.outOfModel s!"{v.className}#{f} on a frozen object with arguments that do not modify it"), st)
      else (.error e, st)
  else (.error danglingError, st)

/-- `puts` が配列を出すときの行。CRuby の `io_puts_ary` は要素ごとに `puts` を呼ぶので、入れ子の配列は平らにして
1要素1行で出す（空の配列は何も出さない）。表示している途中の配列がまた出てきたら、CRuby は `[...]` の1行を出す
（Spinel は1段深く出してから `[...]` を出す。Spinel のバグとして reports/2026-12-01-puts-recursive-array.md に下書きした）。
Hash の要素は `to_s`（= `inspect`。`puts` の表とは別に数えるので、新しい表から始める）を1行で出す。 -/
def putsLinesV? (h : Heap) : Nat → List Nat → Value → Option (List String)
  | 0, _, _ => none
  | fuel + 1, stk, v =>
    match v with
    | .ref "Array" a =>
      if a ∈ stk then some ["[...]"] else
      match arrGetF h a with
      | some xs => (xs.mapM (putsLinesV? h fuel (a :: stk))).map List.flatten
      | none => none
    | .ref "Hash" _ => (inspectTop? h v).map (fun t => [t])
    | .ref "Set" _ => (inspectTop? h v).map (fun t => [t])
    -- 例外のオブジェクトは `to_s`（メッセージ）を1行
    | .exc _ m _ => some [(Value.str m).putsLine]
    -- 書き換えできる String は中身（`puts` は文字列と同じに出す）
    | .ref "String" a => ((strGetF h a).orElse (fun _ => byteText? h a)).map (fun t => [(Value.str t).putsLine])
    -- Struct は `to_s`（= `inspect`）を1行
    | .ref c a =>
      if (structMembersH h c).isSome then (inspectTop? h (.ref c a)).map (fun t => [t])
      -- ユーザーのクラスのオブジェクトは `Object#to_s`（`#<C:0x…>`。docs/decisions/2026-12-19-user-inspect.md）
      else if userObjClass h c then some [objToSShown c] else none
    -- Rational・Complex は `to_s` を1行
    | .obj c fs =>
      if c = "Rational" ∨ c = "Complex" then (numObjToS? (.obj c fs)).map (fun t => [t])
      else
        match timeToS? (.obj c fs) with
        | some t => some [Value.str t |>.putsLine]
        | none =>
          if let some n := classValOf? (.obj c fs) then some [(Value.str n).putsLine]
          else if userObjClass h c then some [objToSShown c]
          -- Encoding の `to_s` は名前（docs/decisions/2026-12-23-string-encoding.md）
          else (encodingOf? (.obj c fs)).map (fun n => [(Value.str n).putsLine])
    | v => if v.isObj then none else some [v.putsLine]

/-- `puts v` の行。 -/
def putsLinesTop? (h : Heap) (v : Value) : Option (List String) :=
  putsLinesV? h (h.length + 1) [] v

/-- オブジェクトの `to_s`（`puts` と式展開が使う）。Hashと配列は `inspect` と同じ。
ほかのオブジェクトは none（意味論の対象外）。 -/
def objToS? (h : Heap) : Value → Option String
  | .ref "Hash" a => inspectTop? h (.ref "Hash" a)
  | .ref "Array" a => inspectTop? h (.ref "Array" a)
  | .ref "Set" a => inspectTop? h (.ref "Set" a)
  -- 例外のオブジェクトの `to_s` はメッセージ
  | .exc _ m _ => some m
  -- 書き換えできる String の `to_s` は中身
  | .ref "String" a => (strGetF h a).orElse (fun _ => byteAsciiText? h a)
  -- Struct の `to_s` は `inspect` と同じ
  | .ref c a => if (structMembersH h c).isSome then inspectTop? h (.ref c a) else none
  -- Rational・Complex（`1/3`・`1+2i`）
  | .obj c fs => (numObjToS? (.obj c fs)).orElse (fun _ => (timeToS? (.obj c fs)).orElse (fun _ =>
    (classValOf? (.obj c fs)).orElse (fun _ => encodingOf? (.obj c fs))))
  | _ => none

/-- `ary.count(x)`: 要素 `e` ごとに `e == x` を左から評価し、真の数を数える（CRuby の `rb_ary_count` は `rb_equal(e, x)`）。
NaN との比較は、`rb_equal` が先に同一性で比べる（同じ NaN のオブジェクトは等しい）ので意味論の対象外。 -/
def countEqE (mode : IntMode) (h : Heap) (x : Value) : List Value → Except Error Nat
  | [] => .ok 0
  | e :: es =>
    match e, x with
    -- 数と Rational・Complex は CRuby では値で比べる
    | .int _, .obj "Rational" _ | .int _, .obj "Complex" _ | .float _, .obj "Rational" _ | .float _, .obj "Complex" _ =>
      .error (.outOfModel "count(x) comparing a number with a Rational or a Complex")
    | .float f, _ => if f.isNaN then .error (.outOfModel "count(x) comparing a NaN") else
      match evalBinOp mode .eq e x with
      | .ok v => match countEqE mode h x es with
        | .ok n => .ok (if v.truthy then n + 1 else n)
        | .error err => .error err
      | .error err => .error err
    | _, .float f => if f.isNaN then .error (.outOfModel "count(x) comparing a NaN") else
      match evalBinOp mode .eq e x with
      | .ok v => match countEqE mode h x es with
        | .ok n => .ok (if v.truthy then n + 1 else n)
        | .error err => .error err
      | .error err => .error err
    -- ヒープのオブジェクトどうしは `eqH`（Struct はメンバーで比べる）
    | .ref c a, .ref d b =>
      match eqH mode h (h.length + 1) (.ref c a) (.ref d b) with
      | .ok t =>
        match countEqE mode h x es with
        | .ok n => .ok (if t then n + 1 else n)
        | .error err => .error err
      | .error err => .error err
    -- 片方が書き換えできる String なら中身で比べる（`String#==`）
    | _, _ =>
      match evalBinOp mode .eq (strDeref h e) (strDeref h x) with
      | .ok v =>
        match countEqE mode h x es with
        | .ok n => .ok (if v.truthy then n + 1 else n)
        | .error err => .error err
      | .error err => .error err

/-- `ary.delete(x)` の1要素ぶんの比べ方 `e == x`（`countEqE` と同じ。Float を含む比較は意味論の対象外、
ヒープのオブジェクトどうしは `eqH`、ほかは `evalBinOp`）。 -/
def delEqE (mode : IntMode) (h : Heap) (x e : Value) : Except Error Bool :=
  match e, x with
  -- Float は NaN でなければ `==` で比べる（NaN は `rb_equal` の同一性の比べ方で CRuby と Spinel が食い違いうるので対象外）
  | .float f, _ => if f.isNaN then .error (.outOfModel "delete(x) comparing a NaN") else (evalBinOp mode .eq e x).map Value.truthy
  | _, .float f => if f.isNaN then .error (.outOfModel "delete(x) comparing a NaN") else (evalBinOp mode .eq e x).map Value.truthy
  | .ref c a, .ref d b => eqH mode h (h.length + 1) (.ref c a) (.ref d b)
  -- 片方が書き換えできる String なら中身で比べる（`String#==`）
  | _, _ => (evalBinOp mode .eq (strDeref h e) (strDeref h x)).map Value.truthy

/-- `ary.delete(x)`（CRuby 4.0.4 の `rb_ary_delete`）の結果: `e == x` が偽の要素を順に残した列と、真になった最後の要素
（なければ none）。`rb_ary_delete` は要素を前から1つずつ `rb_equal(e, x)` で比べ、等しいものを飛ばして詰め、最後に等しかった
要素を返す。 -/
def deleteEqE (mode : IntMode) (h : Heap) (x : Value) : List Value → Except Error (List Value × Option Value)
  | [] => .ok ([], none)
  | e :: es =>
    match delEqE mode h x e with
    | .ok t =>
      match deleteEqE mode h x es with
      | .ok (ys, r) => .ok (if t then (ys, some (r.getD e)) else (e :: ys, r))
      | .error err => .error err
    | .error err => .error err

/-- `insert(i, ...)` の入れる位置（`rb_ary_insert`）: `-1` は末尾、ほかの負の `i` は `i + 1 + 長さ`（`-(長さ) - 1` より小さければ
IndexError）。長さを越える位置は間を nil で埋める（`rb_ary_splice`）。位置が `2^30` を越えるものは意味論の対象外にする
（CRuby はメモリの上限で失敗する）。 -/
def arrInsertPos (n : Nat) (i : Int) : Except Error Nat :=
  if i = -1 then .ok n
  else if i < 0 then
    if i < -(n : Int) - 1 then
      .error (.exc "IndexError" ("index " ++ toString i ++ " too small for array; minimum: " ++ toString (-(n : Int) - 1)))
    else .ok (i + 1 + n).toNat
  else if i > 2 ^ 30 then .error (.outOfModel "Array#insert at a position beyond 2^30")
  else .ok i.toNat

/-- 位置 `p` の前に `ws` を入れた列（長さを越える位置は間を nil で埋める）。 -/
def arrInsertAt (xs : List Value) (p : Nat) (ws : List Value) : List Value :=
  xs.take p ++ List.replicate (p - xs.length) .nil ++ ws ++ xs.drop p

/-- `rotate(n)`・`rotate!(n)` の結果（`rb_ary_rotate`・`rotate_count`）: 空の配列はそのまま、そうでなければ先頭から
`n` を長さで割った余り（0 以上。負の `n` は後ろから回す）の個数を末尾に回す。 -/
def arrRotate (xs : List Value) (n : Int) : List Value :=
  if xs = [] then [] else xs.drop (n % xs.length).toNat ++ xs.take (n % xs.length).toNat

/-- `rotate(n)` の回す数は C の `long` に直す（`NUM2LONG`）。int64 に収まらなければ RangeError。 -/
def rotateLongErr : Error := .exc "RangeError" "bignum too big to convert into 'long'"

/-- `Array#first(n)`・`last(n)`（CRuby 4.0.4 の array.c の `ary_take_first_or_last_n`）: `n` が負なら ArgumentError、
長さより大きければ全体。末尾（`last`）なら長さから `n` を引いた位置から。`n` が long に収まらない（CRuby は RangeError）なら
意味論の対象外。 -/
def aryFirstLastN (last : Bool) (xs : List Value) (n : Int) (st : St) : Outcome Value :=
  if n < -9223372036854775808 ∨ 9223372036854775807 < n then
    (.error (.outOfModel "Array#first or #last with a count that is not a long"), st)
  else if n < 0 then (.error (.exc "ArgumentError" "negative array size"), st)
  else allocO "Array" (.arr (if last then xs.drop (xs.length - n.toNat) else xs.take n.toNat)) st

/-- Symbol の配列の、名前と要素の組の列（docs/decisions/2026-12-08-str-sym-compare.md）。Symbol でない要素があれば none。
同じ名前の Symbol は同じ値なので、`strPairsTie` は偽になる。 -/
def symPairs? : List Value → Option (List (String × Value))
  | [] => some []
  | .sym s :: vs => (symPairs? vs).map ((s, .sym s) :: ·)
  | _ :: _ => none

/-! ### ユーザーのクラスのオブジェクトの配列の `sort`（docs/decisions/2026-12-08-user-cmp-sort.md）

CRuby の `Array#sort` は libc の `qsort_r`（glibc ではマージソート）で並べるので、`<=>` を呼ぶ組と順は libc で変わる。
意味論は呼ぶ順を写さず、異なる要素のすべての組の `<=>` を（`%obj_cmp` で）呼び、結果が厳密な全順序のときだけ並べる。
どの比べる手順でも結果は同じになる。`<=>` が出力やヒープを変えるとき・例外を起こすとき・nil や Integer でない値・0 を
返すときは、呼ぶ組と順で結果が変わるので意味論の対象外。 -/

/-- `<=>` の値の符号（Integer だけ）。 -/
def cmpSign? : Value → Option Int
  | .int n => some (if n < 0 then -1 else if n = 0 then 0 else 1)
  | _ => none

/-- 比べた結果の表（配列の配列）を符号の表に読む。 -/
def cmpTable? (h : Heap) (rows : List Value) : Option (List (List Int)) :=
  rows.mapIdx (fun i r => match r with
    | .ref "Array" b => (arrGet h b).bind fun ys => (ys.mapIdx fun j y => if i = j then some 0 else cmpSign? y).mapM id
    | _ => none) |>.mapM id

/-- 符号の表 `t` の `i` 行 `j` 列（`xs[i] <=> xs[j]` の符号）。 -/
def cmpAt (t : List (List Int)) (i j : Nat) : Int := (t.getD i []).getD j 0

/-- 符号の表 `t` が厳密な全順序か: 正方形で、対角の外がどれも ±1 で反対称、`-1`（小さい）が推移的。 -/
def cmpOrderOk (t : List (List Int)) : Bool :=
  let r := List.range t.length
  t.all (·.length == t.length) &&
  r.all (fun i => r.all fun j => i == j || ((cmpAt t i j == 1 || cmpAt t i j == -1) && cmpAt t i j == -cmpAt t j i)) &&
  r.all (fun i => r.all fun j => r.all fun k => !(cmpAt t i j == -1 && cmpAt t j k == -1) || cmpAt t i k == -1)

/-- 添字 `i` を、表で小さい添字の後ろに入れる（挿入ソート）。 -/
def idxInsert (t : List (List Int)) (i : Nat) : List Nat → List Nat
  | [] => [i]
  | j :: js => if cmpAt t j i == -1 then j :: idxInsert t i js else i :: j :: js

/-- 添字 `0` から `n - 1` を表の小さい順に並べる。 -/
def idxSort (t : List (List Int)) (n : Nat) : List Nat := (List.range n).foldr (idxInsert t) []

/-- 並べた添字の隣どうしが、どれも表で小さい順か。 -/
def cmpChainOk (t : List (List Int)) : List Nat → Bool
  | i :: j :: r => cmpAt t i j == -1 && cmpChainOk t (j :: r)
  | _ => true

/-- `%sort_ranked(t)`: 比べた結果の表 `t` で配列 `xs` を並べた新しい配列。表が厳密な全順序（`cmpOrderOk`）のときだけ。
厳密な全順序で並べた列は1つに決まるので、CRuby のどの手順で並べても同じ列になる。 -/
def sortRankedO (xs : List Value) (m : Nat) (st : St) : Outcome Value :=
  match (arrGet st.heap m).bind (cmpTable? st.heap) with
  | none => (.error (.outOfModel "Array#sort with a <=> that returns a value other than an Integer"), st)
  | some t =>
    if t.length = xs.length ∧ cmpOrderOk t = true ∧ cmpChainOk t (idxSort t xs.length) = true then
      allocO "Array" (.arr ((idxSort t xs.length).map (xs.getD · .nil))) st
    else (.error (.outOfModel "Array#sort with a <=> that is not a strict total order (ties or inconsistent results)"), st)

/-! ### 配列のブロックなしのメソッドの続き（docs/decisions/2026-12-12-array-methods.md）

`arraySendO`・`arraySendMore` が扱わない名前は `arraySendRest` に渡す（`arraySendO` の場合を増やすと、配列のメソッドを開く証明が
重くなる）。CRuby 4.0.4 の array.c と同じ値を返す。 -/

/-- 引数の配列の中身の列（`concat`・`product`・`union` など）。Array でない引数（CRuby は `to_ary` で変換するか TypeError）は none。 -/
def arrArgs (h : Heap) : List Value → Option (List (List Value))
  | [] => some []
  | .ref "Array" b :: r =>
    match arrGetF h b with
    | some ys => (arrArgs h r).map (ys :: ·)
    | none => none
  | _ :: _ => none

/-- `eql?`（`keyNorm`）で比べる集合の演算をしてよい要素の列: どの要素も `eqlLike` で、NaN がない（NaN は同一性で比べる）。 -/
def eqlSetOk (xss : List (List Value)) : Bool := xss.all (fun xs => xs.all eqlLike && !xs.any isNaNKey)

/-- `ys` に `eql?` で等しい要素があるか。 -/
def eqlMem (ys : List Value) (x : Value) : Bool := (ys.map keyNorm).contains (keyNorm x)

/-- 最初に出た要素だけを残す（`eql?` で比べる。`rb_ary_uniq` など）。 -/
def eqlUniq (xs : List Value) : List Value := xs.foldl (fun acc x => if eqlMem acc x then acc else acc ++ [x]) []

/-- `ary & other`（`rb_ary_and`）: `ary` の要素のうち `other` にもあるものを、重なりを除いて順に。 -/
def eqlAnd (xs ys : List Value) : List Value := eqlUniq (xs.filter (eqlMem ys))

/-- 長さ `len` の配列の、位置 `i` から `l` 個の切り出しの範囲（`rb_ary_subseq`）: 負の位置は後ろから数え、先頭より前・長さより後ろ・
負の個数なら none。 -/
def arrSubRange (len : Nat) (i l : Int) : Option (Nat × Nat) :=
  let j := normIndex len i
  if j < 0 ∨ len < j ∨ l < 0 then none else some (j.toNat, l.toNat)

/-- C の `int` に変換する引数（CRuby の `NUM2INT`）が範囲の外なら、その RangeError。long にも収まらなければ、先に `long` への変換で止まる。 -/
def intArgErr? (n : Int) : Option Error :=
  if ¬ inInt64 n then some (.exc "RangeError" "bignum too big to convert into 'long'")
  else if n < -(2 ^ 31) then some (.exc "RangeError" s!"integer {n} too small to convert to 'int'")
  else if 2 ^ 31 ≤ n then some (.exc "RangeError" s!"integer {n} too big to convert to 'int'")
  else none

/-- `flatten` の本体: 深さ `lv`（負なら全部）まで入れ子の配列を開く。`fuel` が尽きたら（再帰する配列など）none。 -/
def arrFlat (h : Heap) : Nat → Int → List Value → Option (List Value)
  | 0, _, _ => none
  | fuel + 1, lv, xs =>
    (xs.mapM (fun (x : Value) => match x with
      | .ref "Array" b => if lv = 0 then some [x] else (arrGetF h b).bind (arrFlat h fuel (lv - 1))
      | x => some [x])).map List.flatten

/-- 要素のうち配列の、位置 `pos` の値が `k` と `==` の最初のもの（`assoc` は 0、`rassoc` は 1。CRuby の `rb_equal(e[pos], k)`）。 -/
def arrAssocE (mode : IntMode) (h : Heap) (k : Value) (pos : Nat) : List Value → Except Error Value
  | [] => .ok .nil
  | x :: r =>
    match x with
    | .ref "Array" b =>
      match arrGetF h b with
      | some ys =>
        if pos < ys.length then
          match delEqE mode h k (ys.getD pos .nil) with
          | .ok true => .ok x
          | .ok false => arrAssocE mode h k pos r
          | .error e => .error e
        else arrAssocE mode h k pos r
      | none => .error danglingError
    | _ => arrAssocE mode h k pos r

/-- `rindex(x)`（`rb_ary_rindex`）: 後ろから `e == x` を調べ、最初に真になった位置。`ps` は位置と要素の組を後ろから並べたもの。 -/
def arrRindexE (mode : IntMode) (h : Heap) (x : Value) : List (Value × Nat) → Except Error Value
  | [] => .ok .nil
  | (e, i) :: r =>
    match delEqE mode h x e with
    | .ok true => .ok (.int i)
    | .ok false => arrRindexE mode h x r
    | .error err => .error err

/-- 配列どうしの `<=>`（`rb_ary_cmp`）: 要素を前から `<=>` で比べ、0 でない最初の値（nil を含む）。全部 0 なら長さで比べる。
要素の `<=>` は組み込みの値の `spaceship`（入れ子の配列やオブジェクトの要素は意味論の対象外）。 -/
def arrCmpE (mode : IntMode) : List Value → List Value → Except Error Value
  | x :: xs, y :: ys =>
    match spaceship mode x y with
    | .ok (.int n) => if n = 0 then arrCmpE mode xs ys else .ok (.int n)
    | .ok r => .ok r
    | .error e => .error e
  | [], [] => .ok (.int 0)
  | [], _ :: _ => .ok (.int (-1))
  | _ :: _, [] => .ok (.int 1)

/-! ### 配列の配列の `sort`・`min`・`max`・`min(n)`・`max(n)`（Hash のブロックなしの `sort` もここを通る）

要素がどれも配列のとき、配列どうしを `Array#<=>`（`arrCmpE`。要素は Integer・String・Symbol などの組み込みの値）で比べる。
`sort`・`min(n)`・`max(n)` は、異なる要素の組がどれも `<=>` で Integer を返し、同じ中身の配列がなく、厳密な全順序になるときだけ
扱う（等しい要素があると CRuby の並べ方で結果が変わる。`<=>` が nil なら CRuby は ArgumentError だが、どの組から比べて
気づくかが並べ方の手順で決まるので意味論の対象外）。`min`・`max` は CRuby の `ary_min_generic` と同じく先頭から順に比べ、
等しいときは先のものを残す。 -/

/-- 要素がどれも配列のとき、その中身の列。 -/
def rowsOf? (h : Heap) : List Value → Option (List (List Value))
  | [] => some []
  | .ref "Array" b :: r =>
    match arrGetF h b with
    | some ys => (rowsOf? h r).map (ys :: ·)
    | none => none
  | _ :: _ => none

/-- 配列の配列の比べた結果の符号の表（`<=>` が Integer でない組があれば none）。 -/
def rowsSign? (rows : List (List Value)) : Option (List (List Int)) :=
  (rows.mapIdx fun i r =>
    (rows.mapIdx fun j s =>
      if i = j then some 0
      else match arrCmpE .cruby r s with
        | .ok (.int n) => some (if n < 0 then -1 else if n = 0 then 0 else 1)
        | _ => none).mapM id).mapM id

/-- キー `ks` がどれも配列のとき、キーの小さい順に値 `xs` を並べたもの（キーが厳密な全順序のときだけ）。`sort_by` のキーが配列のときにも使う
（docs/decisions/2026-12-15-hash-rest.md）。 -/
def rowsSortBy? (h : Heap) (ks xs : List Value) : Option (List Value) :=
  match rowsOf? h ks with
  | none => none
  | some rows =>
    match rowsSign? rows with
    | none => none
    | some t =>
      if t.length = ks.length ∧ cmpOrderOk t = true ∧ cmpChainOk t (idxSort t ks.length) = true then
        some ((idxSort t ks.length).map (xs.getD · .nil))
      else none

/-- 要素がどれも配列の列 `xs` を小さい順に並べたもの（厳密な全順序のときだけ）。 -/
def rowsOrder? (h : Heap) (xs : List Value) : Option (List Value) := rowsSortBy? h xs xs

/-- `min`（`lt = true`）・`max` の選び方: 先頭から順に、いまの値より小さい（`max` は大きい）ものに入れ替える。 -/
def rowsPickGo (lt : Bool) : List (Value × List Value) → Value × List Value → Option Value
  | [], (v, _) => some v
  | (y, s) :: r, (v, rv) =>
    match arrCmpE .cruby s rv with
    | .ok (.int n) => rowsPickGo lt r (if (if lt then n < 0 else 0 < n) then (y, s) else (v, rv))
    | _ => none

def rowsPick? (lt : Bool) (h : Heap) (xs : List Value) : Option Value :=
  match xs, rowsOf? h xs with
  | x :: xr, some (r :: rr) => rowsPickGo lt (xr.zip rr) (x, r)
  | _, _ => none

/-- `min(n)`・`max(n)`: 小さい順（`max` は大きい順）に並べた先頭の `n` 個。 -/
def rowsMinMaxN? (isMax : Bool) (h : Heap) (xs : List Value) (n : Nat) : Option (List Value) :=
  (rowsOrder? h xs).map fun ys => (if isMax then ys.reverse else ys).take n

/-- 書き換えできる String を含む String の配列か、Symbol の配列の `min`（`lt = true`）・`max`。Symbol は名前で比べる
（`sym_cmp`）。要素がどれも String でもどれも Symbol でもなければ意味論の対象外。 -/
def strRefPickO (lt : Bool) (xs : List Value) (st : St) : Outcome Value :=
  match strPairsH? st.heap xs with
  | some ps => (.ok (if lt then strPairsMin ps else strPairsMax ps), st)
  | none =>
    match symPairs? xs with
    | some ps => (.ok (if lt then strPairsMin ps else strPairsMax ps), st)
    | none =>
      match rowsPick? lt st.heap xs with
      | some r => (.ok r, st)
      | none => (.error (minMaxNonInt (if lt then "min" else "max")), st)

/-- 書き換えできる String を含む String の配列か、Symbol の配列の `sort`。String の中身が等しく区別できる要素があれば、
並べ方が CRuby の手順に依存するので意味論の対象外。 -/
def strRefSortO (xs : List Value) (st : St) : Outcome Value :=
  match strPairsH? st.heap xs with
  | some ps =>
    if strPairsTie ps then (.error (.outOfModel "Array#sort of Strings with equal contents that are different objects"), st)
    else allocO "Array" (.arr (keySort strBefore ps)) st
  | none =>
    match symPairs? xs with
    | some ps => allocO "Array" (.arr (keySort strBefore ps)) st
    | none =>
      match rowsOrder? st.heap xs with
      | some ys => allocO "Array" (.arr ys) st
      | none => (.error (minMaxNonInt "sort"), st)

/-- `product` の組（前の配列ほどゆっくり変わる）。 -/
def prodRows : List (List Value) → List (List Value)
  | [] => [[]]
  | ys :: r => ys.flatMap (fun y => (prodRows r).map (y :: ·))

/-- 配列の配列を作る: 行を順に新しい番地に置き、その参照を並べた配列を置く。 -/
def allocRowsO (rows : List (List Value)) (st : St) : Outcome Value :=
  allocO "Array" (.arr ((List.range rows.length).map (fun i => .ref "Array" (st.heap.length + i))))
    { st with heap := st.heap ++ rows.map .arr }

/-- `min(n)`・`max(n)`（Integer だけ、String だけか Symbol だけの配列）: 小さい順（`max` は大きい順）に並べた先頭の `n` 個。 -/
def arrMinMaxN (isMax : Bool) (xs : List Value) (n : Nat) : Option (List Value) :=
  match intsOf? xs with
  | some ns => some (((if isMax then (intSort ns).reverse else intSort ns).take n).map .int)
  | none =>
    match strsOf? xs with
    | some ss => some (((if isMax then (strSort ss).reverse else strSort ss).take n).map .str)
    | none =>
      -- Symbol の配列（名前で比べる。同じ名前の Symbol は同じ値）
      match symPairs? xs with
      | some ps => some ((if isMax then (keySort strBefore ps).reverse else keySort strBefore ps).take n)
      | none => none

/-- `ary[i, n]`・`slice(i, n)`（`rb_ary_subseq`）: 切り出した新しい配列か nil。位置か個数が long に収まらなければ意味論の対象外。 -/
def arySubseqO (xs : List Value) (i l : Int) (st : St) : Outcome Value :=
  if !(inInt64 i && inInt64 l) then (.error (.outOfModel "Array#[] or #slice with an Integer that is not a long"), st)
  else match arrSubRange xs.length i l with
    | some (j, k) => allocO "Array" (.arr ((xs.drop j).take k)) st
    | none => (.ok .nil, st)

/-- `&`・`|`・`difference`・`union`・`intersection`・`intersect?`（引数がある形）: `eql?` で比べる集合の演算。 -/
def arySetOpO (xs : List Value) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match arrArgs st.heap vs with
  | some yss =>
    if !eqlSetOk (xs :: yss) then
      -- Array の要素は形（`keyForm`）で比べる
      match formPairs st.heap xs, yss.mapM (formPairs st.heap) with
      | some ps, some qss =>
        match f with
        | "&" | "intersection" =>
          allocO "Array" (.arr ((qss.foldl (fun acc qs => formUniq (acc.filter (formMem qs))) ps).map (·.1))) st
        | "|" | "union" => allocO "Array" (.arr ((formUniq (ps ++ qss.flatten)).map (·.1))) st
        | "difference" =>
          allocO "Array" (.arr ((qss.foldl (fun acc qs => acc.filter (fun p => !formMem qs p)) ps).map (·.1))) st
        | _ => (.ok (.bool (ps.any (formMem qss.flatten))), st)
      | _, _ =>
        (.error (.outOfModel s!"Array#{f} with an element other than Integer, String, Symbol, nil, true, false, a non-NaN Float or such Arrays"), st)
    else match f with
      | "&" => allocO "Array" (.arr (yss.foldl eqlAnd xs)) st
      | "intersection" => allocO "Array" (.arr (yss.foldl eqlAnd xs)) st
      | "|" => allocO "Array" (.arr (eqlUniq (xs ++ yss.flatten))) st
      | "union" => allocO "Array" (.arr (eqlUniq (xs ++ yss.flatten))) st
      | "difference" => allocO "Array" (.arr (yss.foldl (fun acc ys => acc.filter (fun x => !eqlMem ys x)) xs)) st
      | _ => (.ok (.bool (xs.any (eqlMem (yss.flatten)))), st)
  | none => (.error (.outOfModel s!"Array#{f} with an argument other than an Array"), st)

/-! ### dig（docs/decisions/2026-12-12-dig.md）

Hash のキーの扱い（`hashKeyOk`・`hashKeyIn`・`hashFind`）は、Array#dig・Hash#dig（`digO`）が使うので配列のメソッドより前に置く。 -/

/-- 組の列 `es` の Hash で、キー `k` を探したり足したりしてよいか: `hashKeyLike` で、NaN なら表に NaN のキーがないこと
（あれば同じオブジェクトかどうかで結果が変わる）。 -/
def hashKeyIn (es : List (Value × Value)) (k : Value) : Bool := hashKeyLike k && !(isNaNKey k && hasNaNKey es)

/-- キーに探す Array・Hash（`.ref`）が表のどのキーとも `eql?` で等しくないか: 表のキーがどれも `hashKeyLike`
（Integer・String・Symbol・nil・true・false・Float）なら等しいものはない。`Array#eql?`・`Hash#eql?` は Array・Hash でない値には
false。探す側の `eql?` だけを呼ぶので、表のキーのクラスが `eql?` を定義していても呼ばれない。 -/
def hashMissKey (es : List (Value × Value)) : Value → Bool
  | .ref c _ => (c == "Array" || c == "Hash") && es.all (fun p => hashKeyLike p.1)
  | _ => false

/-- キー `k` で探した結果。探してよいキーなら `some`（見つかった値か none）、意味論で決めないキーなら none。 -/
def hashFind (es : List (Value × Value)) (k : Value) : Option (Option Value) :=
  if hashKeyIn es k then some (hashLookup es k) else if hashMissKey es k then some none else none

/-- `v.dig(k, ...)`（CRuby 4.0.4 の `rb_hash_dig`・`rb_ary_dig` と `rb_obj_dig`）: キーを順に、いまの値が nil なら nil で終わり、
Hash なら `self[k]`（既定値を使う）、Array なら `at(k)` で進む。ほかの値は、CRuby では `dig` を持てば呼び、持たなければ TypeError。
`dig` を定義できない true・false・Symbol・Range・Proc は TypeError（トップレベルの `def dig` は `topReservedNames` が断る）。
開いてメソッドを足せる Integer・Float・String と、ユーザーのクラスのオブジェクトは `dig` を定義しうるので意味論の対象外。 -/
def digO (st : St) (v : Value) : List Value → Outcome Value
  | [] => (.ok v, st)
  | k :: ks =>
    match v with
    | .nil => (.ok .nil, st)
    | .ref "Hash" a =>
      match hashGetF st.heap a with
      | some (es, d, _) =>
        match hashFind es (strDeref st.heap k) with
        | some r => digO st (r.getD d) ks
        | none => (.error (.outOfModel "a Hash key other than Integer, String or Symbol"), st)
      | none => (.error danglingError, st)
    | .ref "Array" a =>
      match arrGetF st.heap a, k with
      | some xs, .int i =>
        if inInt64 i then digO st (arrIndex xs i) ks
        else (.error (.outOfModel "Array#dig with an Integer that is not a long"), st)
      | some _, _ => (.error (.outOfModel "Array#dig with an index other than an Integer"), st)
      | none, _ => (.error danglingError, st)
    | .bool _ | .sym _ | .range .. | .frange .. | .ref "Proc" _ =>
      (.error (.exc "TypeError" s!"{v.className} does not have #dig method"), st)
    | _ => (.error (.outOfModel s!"dig on {v.className}, which may define #dig"), st)

/-! ### Array の fill・fetch_values（docs/decisions/2026-12-13-array-rest.md） -/

/-- CRuby 4.0.4 の `ARY_MAX_SIZE`（`LONG_MAX / sizeof(VALUE)`）。 -/
def aryMaxSize : Int := 1152921504606846975

/-- `fill` で伸ばしてよい長さの上限。これより長くなる `fill` は意味論の対象外にする（CRuby は確保できればそのまま伸ばす）。 -/
def aryFillGrowMax : Int := 2 ^ 24

/-- Range の端を `rb_range_component_beg_len` が読む形（nil は省いた端）に。Integer と nil でない端は none。 -/
def RangeEnd.intOrNil? : RangeEnd → Option (Option Int)
  | .int n => some (some n)
  | .nil => some none
  | _ => none

/-- `rb_range_component_beg_len(b, e, excl, len, err = 1)`: 始まりは nil なら 0、負なら長さを足し、まだ負なら none（RangeError）。
終わりは nil なら長さ（`excl` を見ない）、負なら長さを足し、含むなら 1 を足す。`err = 1` なので長さで切り詰めない。数は 0 以上。 -/
def aryRangeBegLen (b e : Option Int) (excl : Bool) (len : Int) : Option (Int × Int) :=
  let beg := b.getD 0
  let beg := if beg < 0 then beg + len else beg
  if beg < 0 then none
  else
    let fin := match e with
      | none => len
      | some e => (if e < 0 then e + len else e) + (if excl then 0 else 1)
    some (beg, max (fin - beg) 0)

/-- 配列に差し込む値の並び（CRuby の `rb_ary_to_ary`）: 配列はその要素、ほかの組み込みの値はそれ1つ。
`to_ary` を定義しうるオブジェクトは意味論の対象外。 -/
def aryRplE (h : Heap) : Value → Except Error (List Value)
  | .ref "Array" b => match arrGetF h b with
    | some ys => .ok ys
    | none => .error danglingError
  | v =>
    if !v.isObj || (match v with | .ref c _ => ["Hash", "String", "Proc", "Set"].contains c | .obj c _ => ["Rational", "Complex"].contains c | _ => false) then
      .ok [v]
    else .error (.outOfModel "Array#[]= with an object that may define to_ary")

/-- 位置 `i` から `l` 個を `rpl` に置き換えた配列（CRuby の `rb_ary_splice`）。終わりより後ろなら間を nil で埋める。 -/
def arySpliceE (xs : List Value) (i l : Int) (rpl : List Value) : Except Error (List Value) :=
  let len : Int := xs.length
  let b := if i < 0 then i + len else i
  if l < 0 then .error (.exc "IndexError" s!"negative length ({l})")
  else if b < 0 then .error (.exc "IndexError" s!"index {i} too small for array; minimum: -{len}")
  else if b ≥ len then
    if b ≤ aryFillGrowMax then .ok (xs ++ List.replicate (b - len).toNat .nil ++ rpl)
    else .error (.outOfModel "Array#[]= that makes an array longer than 2^24")
  else .ok (xs.take b.toNat ++ rpl ++ xs.drop (b.toNat + l.toNat))

/-- `values_at` の引数を順に読んだもの: Range は範囲の要素（足りない分は nil。始まりが前にはみ出せば RangeError）、ほかは位置。 -/
def aryValuesAtE (xs : List Value) : List Value → Except Error (List Value)
  | [] => .ok []
  | w :: ws => do
    let ys ← match idxRange? w with
      | some r => do
        let (a, b, x) ← r
        match aryRangeBegLen a b x xs.length, w with
        | some (beg, l), _ =>
          if l ≤ aryFillGrowMax then
            let ys := (xs.drop beg.toNat).take l.toNat
            pure (ys ++ List.replicate (l.toNat - ys.length) .nil)
          else .error (.outOfModel "Array#values_at that makes an array longer than 2^24")
        | none, .range b e x => .error (.exc "RangeError" s!"{b}{if x then "..." else ".."}{e} out of range")
        | none, _ => .error (.outOfModel "Array#values_at with a Range out of range")
      | none => (numToLongE w).map (fun i => [arrIndex xs i])
    let zs ← aryValuesAtE xs ws
    pure (ys ++ zs)

/-- `rb_ary_fill` の位置の引数（ブロックつきなら全部、ブロックなしなら埋める値の後ろ）から、埋める範囲 `(始まり, 終わり)` を決める。
none は数が負で、配列を変えない。引数がなければ全体、1つで Range なら `aryRangeBegLen`（始まりが前にはみ出せば RangeError）、
ほかは始まり（nil なら 0、負なら長さを足して 0 で止める）と数（nil なら残り全部）。始まりか終わりが `ARY_MAX_SIZE` を越えれば
ArgumentError。Integer・nil・Integer か nil を端にもつ Range でない引数と、long に収まらない Integer と、`aryFillGrowMax` より
長く伸ばすものは意味論の対象外。 -/
def aryFillSpan (len : Int) (args : List Value) : Except Error (Option (Int × Int)) :=
  let oom (m : String) : Except Error (Option (Int × Int)) := .error (.outOfModel s!"Array#fill {m}")
  let pos (v : Value) : Except Error (Option Int) :=
    match v with
    | .nil => .ok none
    | .int n => if inInt64 n then .ok (some n) else .error (.outOfModel "Array#fill with an Integer that is not a long")
    | _ => .error (.outOfModel "Array#fill with a position other than an Integer, nil or a Range")
  let finish (beg cnt : Int) : Except Error (Option (Int × Int)) :=
    if cnt < 0 then .ok none
    else if beg ≥ aryMaxSize ∨ cnt > aryMaxSize - beg then .error (.exc "ArgumentError" "argument too big")
    else if beg + cnt > max len aryFillGrowMax then oom "that grows the array past 2^24 elements"
    else .ok (some (beg, beg + cnt))
  let start (a1 a2 : Value) : Except Error (Option (Int × Int)) := do
    let b ← pos a1
    let beg := b.getD 0
    let beg := if beg < 0 then max (beg + len) 0 else beg
    let c ← pos a2
    finish beg (c.getD (len - beg))
  match args with
  | [] => finish 0 len
  | [.range a b x] =>
    if !(inInt64 a && inInt64 b) then oom "with a Range whose ends are not longs"
    else match aryRangeBegLen (some a) (some b) x len with
      | some (beg, cnt) => finish beg cnt
      | none => .error (.exc "RangeError" s!"{a}{if x then "..." else ".."}{b} out of range")
  | [.frange lo hi x] =>
    match lo.intOrNil?, hi.intOrNil? with
    | some b, some e =>
      if !(inInt64 (b.getD 0) && inInt64 (e.getD 0)) then oom "with a Range whose ends are not longs"
      else match aryRangeBegLen b e x len with
        | some (beg, cnt) => finish beg cnt
        | none => .error (.exc "RangeError"
            s!"{(b.map toString).getD ""}{if x then "..." else ".."}{(e.map toString).getD ""} out of range")
    | _, _ => oom "with a Range whose ends are not Integers"
  | [a1] => start a1 .nil
  | [a1, a2] => start a1 a2
  | _ => oom "with too many arguments"

/-- `xs` を `(始まり, 終わり)` まで nil で伸ばしたもの（`rb_ary_fill` の `ary_mem_clear`）。 -/
def aryGrowTo (xs : List Value) (fin : Int) : List Value :=
  xs ++ List.replicate (fin.toNat - xs.length) .nil

/-- 位置 `beg` から `fin` の手前までを `v` で埋める（`ary_memfill`）。 -/
def aryFillWith (xs : List Value) (beg fin : Int) (v : Value) : List Value :=
  (aryGrowTo xs fin).mapIdx fun i y => if beg ≤ i ∧ i < fin then v else y

/-- `fetch_values(*indexes)`（ブロックなし。array.rb の `indexes.map! { |i| fetch(i) }`）: 前から順に `fetch` し、範囲の外なら
IndexError（メッセージは `rb_ary_fetch`）。Integer でない添字と long に収まらない添字は意味論の対象外。 -/
def aryFetchValues (xs : List Value) : List Value → Except Error (List Value)
  | [] => .ok []
  | .int i :: is =>
    if !inInt64 i then .error (.outOfModel "Array#fetch_values with an Integer that is not a long")
    else
      let len := xs.length
      let j := normIndex len i
      if 0 ≤ j ∧ j < len then (aryFetchValues xs is).map (xs.getD j.toNat .nil :: ·)
      else .error (.exc "IndexError" s!"index {i} outside of array bounds: {-(len : Int)}...{len}")
  | _ :: _ => .error (.outOfModel "Array#fetch_values with an index other than an Integer")

/-- 配列の `[]`・`slice`・`slice!`・`values_at` の Range の引数と、`[]=` の Range・位置と長さの引数（CRuby 4.0.4 の array.c の
`rb_ary_aref1`・`rb_ary_aset`・`rb_ary_splice`・`ary_slice_bang`・`rb_ary_values_at`。docs/decisions/2026-12-24-out-of-model.md）。
ほかの呼び出しは `coreMissE`。 -/
def arySliceO (a : Nat) (xs : List Value) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  let len := xs.length
  let put (ys : List Value) : St := st.setHeap a (.arr ys)
  -- Range の引数の読む範囲（始まりが配列の外なら none）
  let span (r : Option Int × Option Int × Bool) : Option (Nat × Nat) :=
    match aryRangeBegLen r.1 r.2.1 r.2.2 len with
    | some (b, l) => arrSubRange len b l
    | none => none
  let splice (i l : Int) (v : Value) : Outcome Value :=
    match aryRplE st.heap v with
    | .error e => (.error e, st)
    | .ok rpl => match arySpliceE xs i l rpl with
      | .ok ys => (.ok v, put ys)
      | .error e => (.error e, st)
  match f, vs with
  | "[]", [w] | "slice", [w] | "at", [w] =>
    match (if f = "at" then none else idxRange? w) with
    | some (.ok r) => match span r with
      | some (j, k) => allocO "Array" (.arr ((xs.drop j).take k)) st
      | none => (.ok .nil, st)
    | some (.error e) => (.error e, st)
    | none => liftE st ((numToLongE w).map (arrIndex xs))
  | "[]", [i, l] | "slice", [i, l] =>
    match numToLongE i, numToLongE l with
    | .ok i, .ok l => arySubseqO xs i l st
    | .error e, _ => (.error e, st)
    | _, .error e => (.error e, st)
  | "slice!", [w] =>
    match idxRange? w with
    | some (.ok r) => match span r with
      | some (j, k) => allocO "Array" (.arr ((xs.drop j).take k)) (put (xs.take j ++ xs.drop (j + k)))
      | none => (.ok .nil, st)
    | some (.error e) => (.error e, st)
    | none => match numToLongE w with
      | .error e => (.error e, st)
      | .ok i =>
        let j := normIndex len i
        if 0 ≤ j ∧ j < len then (.ok (xs.getD j.toNat .nil), put (xs.eraseIdx j.toNat)) else (.ok .nil, st)
  | "[]=", [w, v] =>
    match idxRange? w with
    | some (.ok r) => match aryRangeBegLen r.1 r.2.1 r.2.2 len with
      | some (b, l) => splice b l v
      | none => match w with
        | .range b e x => (.error (.exc "RangeError" s!"{b}{if x then "..." else ".."}{e} out of range"), st)
        | .frange (.int b) .nil x => (.error (.exc "RangeError" s!"{b}{if x then "..." else ".."} out of range"), st)
        | _ => (.error (.outOfModel "Array#[]= with a Range out of range"), st)
    | some (.error e) => (.error e, st)
    | none => match numToLongE w with
      | .error e => (.error e, st)
      | .ok i => match arrSet xs i v with
        | .ok ys => (.ok v, put ys)
        | .error e => (.error e, st)
  | "[]=", [i, l, v] =>
    match numToLongE i, numToLongE l with
    | .ok i, .ok l => splice i l v
    | .error e, _ => (.error e, st)
    | _, .error e => (.error e, st)
  | f, vs => liftE st (coreMissE (.ref "Array" a) f vs)

/-- 配列のブロックなしのメソッドの続き（`arraySendMore` の残り）。書き換えるものは番地 `a` の中身を置き換える。 -/
def arraySendRest (mode : IntMode) (a : Nat) (xs : List Value) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  let h := st.heap
  let oom (m : String) : Outcome Value := (.error (.outOfModel m), st)
  let notLong : Outcome Value := oom s!"Array#{f} with an Integer that is not a long"
  let self : Value := .ref "Array" a
  let put (ys : List Value) : St := st.setHeap a (.arr ys)
  let len := xs.length
  match f, vs with
  -- 自分を返す（Array のサブクラスは意味論にない）
  | "to_a", [] => (.ok self, st)
  | "to_ary", [] => (.ok self, st)
  | "deconstruct", [] => (.ok self, st)
  -- 位置で読む（`rb_ary_at`・`rb_ary_fetch`・`rb_ary_values_at`）
  | "at", [.int i] => if inInt64 i then (.ok (arrIndex xs i), st) else notLong
  -- `dig`（`digO`）
  | "dig", k :: ks => digO st self (k :: ks)
  | "fetch", [.int i] =>
    if !inInt64 i then notLong
    else
      let j := normIndex len i
      if 0 ≤ j ∧ j < len then (.ok (xs.getD j.toNat .nil), st)
      else (.error (.exc "IndexError" s!"index {i} outside of array bounds: {-(len : Int)}...{len}"), st)
  | "fetch", [.int i, d] =>
    if !inInt64 i then notLong
    else
      let j := normIndex len i
      if 0 ≤ j ∧ j < len then (.ok (xs.getD j.toNat .nil), st) else (.ok d, st)
  | "values_at", is =>
    match is.mapM (fun v => match v with | .int i => if inInt64 i then some (arrIndex xs i) else none | _ => none) with
    | some ys => allocO "Array" (.arr ys) st
    | none => match aryValuesAtE xs is with
      | .ok ys => allocO "Array" (.arr ys) st
      | .error e => (.error e, st)
  -- 切り出し（`ary[i, n]`・`slice`・`drop`）
  | "[]", [.int i, .int l] => arySubseqO xs i l st
  | "slice", [.int i] => if inInt64 i then (.ok (arrIndex xs i), st) else notLong
  | "slice", [.int i, .int l] => arySubseqO xs i l st
  | "drop", [.int n] =>
    if !inInt64 n then notLong
    else if n < 0 then (.error (.exc "ArgumentError" "attempt to drop negative size"), st)
    else allocO "Array" (.arr (xs.drop n.toNat)) st
  -- 取り除く（`delete_at`・`slice!`・`pop(n)`・`compact!`・`clear`）
  | "delete_at", [.int i] =>
    if !inInt64 i then notLong
    else
      let j := normIndex len i
      if 0 ≤ j ∧ j < len then (.ok (xs.getD j.toNat .nil), put (xs.eraseIdx j.toNat)) else (.ok .nil, st)
  | "slice!", [.int i] =>
    if !inInt64 i then notLong
    else
      let j := normIndex len i
      if 0 ≤ j ∧ j < len then (.ok (xs.getD j.toNat .nil), put (xs.eraseIdx j.toNat)) else (.ok .nil, st)
  | "slice!", [.int i, .int l] =>
    if !(inInt64 i && inInt64 l) then notLong
    else match arrSubRange len i l with
      | some (j, k) =>
        -- CRuby の `ary_slice_bang_by_rb_ary_splice` は `pos + len` が long をあふれると長さを配列の端で切らず、
        -- その長さの配列を作ろうとして ArgumentError（`slice`・`[]` は切る）
        if j + k ≥ 2 ^ 63 then (.error (.exc "ArgumentError" "array size too big"), st)
        else allocO "Array" (.arr ((xs.drop j).take k)) (put (xs.take j ++ xs.drop (j + k)))
      | none => (.ok .nil, st)
  | "pop", [.int n] =>
    if !inInt64 n then notLong
    else if n < 0 then (.error (.exc "ArgumentError" "negative array size"), st)
    else allocO "Array" (.arr (xs.drop (len - n.toNat))) (put (xs.take (len - n.toNat)))
  | "compact", [] => allocO "Array" (.arr (xs.filter (· != .nil))) st
  | "compact!", [] => if xs.any (· == .nil) then (.ok self, put (xs.filter (· != .nil))) else (.ok .nil, st)
  | "clear", [] => (.ok self, put [])
  -- 書き換える（`replace`・`concat`・`push`・`append`・`fill`・`reverse!`・`sort!`・`uniq!`）
  | "replace", [.ref "Array" b] =>
    match arrGetF h b with
    | some ys => (.ok self, put ys)
    | none => (.error danglingError, st)
  | "concat", ws =>
    match arrArgs h ws with
    | some yss => (.ok self, put (xs ++ yss.flatten))
    | none => oom "Array#concat with an argument other than an Array"
  | "push", ws => (.ok self, put (xs ++ ws))
  | "append", ws => (.ok self, put (xs ++ ws))
  | "fill", [v] => (.ok self, put (List.replicate len v))
  -- 位置つきの `fill`（`rb_ary_fill`。docs/decisions/2026-12-13-array-rest.md）
  | "fill", v :: ps =>
    match aryFillSpan len ps with
    | .ok (some (beg, fin)) => (.ok self, put (aryFillWith xs beg fin v))
    | .ok none => (.ok self, st)
    | .error e => (.error e, st)
  -- ブロックつきの `fill` の本体（`aryFillE`）が使う、埋める範囲 `[始まり, 終わり]`（数が負なら nil）。範囲まで nil で伸ばす
  | "%fill_span", ps =>
    match aryFillSpan len ps with
    | .ok (some (beg, fin)) => allocO "Array" (.arr [.int beg, .int fin]) (put (aryGrowTo xs fin))
    | .ok none => (.ok .nil, st)
    | .error e => (.error e, st)
  | "fetch_values", is =>
    match aryFetchValues xs is with
    | .ok ys => allocO "Array" (.arr ys) st
    | .error e => (.error e, st)
  -- `dup`（`rb_obj_dup`。中身を写した新しい配列）
  | "dup", [] => allocO "Array" (.arr xs) st
  -- `===` は Object#===（`rb_equal`）で `==` と同じ
  | "===", [w] => binopO mode .eq self w st
  | "reverse!", [] => (.ok self, put xs.reverse)
  | "sort!", [] =>
    match intsOf? xs with
    | some ns => (.ok self, put ((intSort ns).map .int))
    | none =>
      match strsOf? xs with
      | some ss => (.ok self, put ((strSort ss).map .str))
      | none =>
        match symPairs? xs with
        | some ps => (.ok self, put (keySort strBefore ps))
        | none => oom "Array#sort! of an array that is not all Integers, all Strings or all Symbols"
  | "uniq!", [] =>
    if eqlSetOk [xs] then
      let ys := eqlUniq xs
      if ys.length = len then (.ok .nil, st) else (.ok self, put ys)
    else oom "Array#uniq! with an element other than Integer, String, Symbol, nil, true, false or a non-NaN Float"
  -- 入れ子の配列（`flatten`・`flatten!`・`assoc`・`rassoc`・`transpose`・`product`）
  | "flatten", [] =>
    match arrFlat h (h.length + 1) (-1) xs with
    | some ys => allocO "Array" (.arr ys) st
    | none => oom "Array#flatten of a recursive array"
  | "flatten", [.int lv] =>
    if let some e := intArgErr? lv then (.error e, st)
    else match arrFlat h (h.length + 1) lv xs with
    | some ys => allocO "Array" (.arr ys) st
    | none => oom "Array#flatten of a recursive array"
  | "flatten!", [] =>
    if !xs.any (fun x => match x with | .ref "Array" _ => true | _ => false) then (.ok .nil, st)
    else match arrFlat h (h.length + 1) (-1) xs with
      | some ys => (.ok self, put ys)
      | none => oom "Array#flatten! of a recursive array"
  | "flatten!", [.int lv] =>
    if let some e := intArgErr? lv then (.error e, st)
    else if lv = 0 ∨ !xs.any (fun x => match x with | .ref "Array" _ => true | _ => false) then (.ok .nil, st)
    else match arrFlat h (h.length + 1) lv xs with
      | some ys => (.ok self, put ys)
      | none => oom "Array#flatten! of a recursive array"
  | "assoc", [k] => liftE st (arrAssocE mode h (strDeref h k) 0 xs)
  | "rassoc", [k] => liftE st (arrAssocE mode h (strDeref h k) 1 xs)
  | "transpose", [] =>
    match arrArgs h xs with
    | some [] => allocO "Array" (.arr []) st
    | some (r0 :: rows) =>
      match (r0 :: rows).find? (fun r => r.length ≠ r0.length) with
      | some r => (.error (.exc "IndexError" s!"element size differs ({r.length} should be {r0.length})"), st)
      | none => allocRowsO ((List.range r0.length).map (fun j => (r0 :: rows).map (·.getD j .nil))) st
    | none => oom "Array#transpose with an element other than an Array"
  | "product", ws =>
    match arrArgs h ws with
    | some yss =>
      if ((xs :: yss).map List.length).foldl (· * ·) 1 > 2 ^ 20 then oom "Array#product with more than 2^20 combinations"
      else allocRowsO (prodRows (xs :: yss)) st
    | none => oom "Array#product with an argument other than an Array"
  -- 探す（`rindex`・`one?`・`min(n)`・`max(n)`）
  | "rindex", [x] => liftE st (arrRindexE mode h (strDeref h x) (xs.zipIdx.reverse))
  | "min", [.int n] =>
    if !inInt64 n then notLong
    else if n < 0 then (.error (.exc "ArgumentError" s!"negative size ({n})"), st)
    else match arrMinMaxN false xs n.toNat with
      | some ys => allocO "Array" (.arr ys) st
      | none =>
        match rowsMinMaxN? false st.heap xs n.toNat with
        | some ys => allocO "Array" (.arr ys) st
        | none => oom "Array#min(n) of an array that is not all Integers, all Strings, all Symbols or all Arrays that compare strictly"
  | "max", [.int n] =>
    if !inInt64 n then notLong
    else if n < 0 then (.error (.exc "ArgumentError" s!"negative size ({n})"), st)
    else match arrMinMaxN true xs n.toNat with
      | some ys => allocO "Array" (.arr ys) st
      | none =>
        match rowsMinMaxN? true st.heap xs n.toNat with
        | some ys => allocO "Array" (.arr ys) st
        | none => oom "Array#max(n) of an array that is not all Integers, all Strings, all Symbols or all Arrays that compare strictly"
  -- 比べる（`eql?`・`<=>`）
  | "eql?", [.ref "Array" b] =>
    if a = b then (.ok (.bool true), st)
    else match arrGetF h b with
      | some ys =>
        if xs.length ≠ ys.length then (.ok (.bool false), st)
        else if xs.all eqlPlain && ys.all eqlPlain then (.ok (.bool (decide (xs = ys))), st)
        else oom "Array#eql? with an element other than Integer, String, Symbol, nil, true, false or a Float"
      | none => (.error danglingError, st)
  | "eql?", [_] => (.ok (.bool false), st)
  | "<=>", [.ref "Array" b] =>
    if a = b then (.ok (.int 0), st)
    else match arrGetF h b with
      | some ys => liftE st (arrCmpE mode xs ys)
      | none => (.error danglingError, st)
  | "<=>", [_] => (.ok .nil, st)
  -- 集合の演算（`eql?` で比べる。`&`・`|`・`difference`・`union`・`intersection`・`intersect?`）
  | "&", [_] | "|", [_] | "difference", _ :: _ | "union", _ :: _ | "intersection", _ :: _ | "intersect?", [_] =>
    arySetOpO xs f vs st
  | "difference", [] => allocO "Array" (.arr xs) st
  | "intersection", [] => allocO "Array" (.arr xs) st
  | "union", [] =>
    if eqlSetOk [xs] then allocO "Array" (.arr (eqlUniq xs)) st
    else oom "Array#union with an element other than Integer, String, Symbol, nil, true, false or a non-NaN Float"
  | f, vs => arySliceO a xs f vs st

/-- 配列のメソッドのうち `arraySendO` の場合分けの後に調べるもの（`first(n)`・`last(n)`）。ほかは `arraySendRest`。 -/
def arraySendMore (mode : IntMode) (a : Nat) (xs : List Value) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match f, vs with
  | "first", [.int n] => aryFirstLastN false xs n st
  | "last", [.int n] => aryFirstLastN true xs n st
  | "%sort_ranked", [.ref "Array" m] => sortRankedO xs m st
  | f, vs => arraySendRest mode a xs f vs st

set_option hygiene false in
/-- `arraySendO` の本体（`xs` はいまの中身）。凍結した配列（`arrFrozenO`）も同じ本体で読むので、式のマクロにして2か所に置く
（関数に分けると、`arraySendO` を開く証明がどれも1段増える）。 -/
local macro "arraySendBody%" : term => `(
    match f, vs with
    -- `sum`・`sum(s)`（Integer だけ）
    | "sum", [] => liftE st (sumInts mode (.int 0) xs)
    | "sum", [s] => liftE st (sumArrInit mode s xs)
    -- `count`・`count(x)`・`min`・`max`（Integer だけ）・`sort`（Integer だけ。新しい配列）
    | "count", [] => (.ok (.int xs.length), st)
    | "count", [x] => liftE st ((countEqE mode st.heap x xs).map (fun n => .int n))
    -- 要素がどれも String の配列の `min`・`max`・`sort`（`ary_min_opt_string` など。`rb_str_cmp` で比べる）。
    -- 書き換えできる String を含むときは中身で比べ、要素そのものを返す（`strRefPickO`・`strRefSortO`）
    | "min", [] => match intsOf? xs with
      | some ns => (.ok (intsMin ns), st)
      | none => match strsOf? xs with
        | some ss => (.ok (strsMin ss), st)
        | none => if numsOk xs then (.ok (numsPick true xs), st) else strRefPickO true xs st
    | "max", [] => match intsOf? xs with
      | some ns => (.ok (intsMax ns), st)
      | none => match strsOf? xs with
        | some ss => (.ok (strsMax ss), st)
        | none => if numsOk xs then (.ok (numsPick false xs), st) else strRefPickO false xs st
    | "sort", [] => match intsOf? xs with
      | some ns => allocO "Array" (.arr ((intSort ns).map .int)) st
      | none => match strsOf? xs with
        | some ss => allocO "Array" (.arr ((strSort ss).map .str)) st
        | none =>
          -- Integer と Float の混ざった配列（等しくて区別できる要素がないとき）
          if numsOk xs && !numsTie xs then allocO "Array" (.arr (numSort xs)) st else strRefSortO xs st
    | "size", [] => (.ok (.int xs.length), st)
    | "length", [] => (.ok (.int xs.length), st)
    -- `to_s`・`inspect`（`[e1, e2]`。入れ子の配列・Hash も表示する）
    | "to_s", [] => match inspectTop? st.heap (.ref "Array" a) with
      | some t => (.ok (.str t), st)
      | none => (.error (.outOfModel "Array#to_s of an array with an element that is not shown in the semantics"), st)
    | "inspect", [] => match inspectTop? st.heap (.ref "Array" a) with
      | some t => (.ok (.str t), st)
      | none => (.error (.outOfModel "Array#inspect of an array with an element that is not shown in the semantics"), st)
    | "[]", [.int i] => (.ok (arrIndex xs i), st)
    | "[]=", [.int i, v] =>
      match arrSet xs i v with
      | .ok ys => (.ok v, st.setHeap a (.arr ys))
      | .error e => (.error e, st)
    | "push", [v] => (.ok (.ref "Array" a), st.setHeap a (.arr (xs ++ [v])))
    -- `<<`（`push` と同じ）・`first`・`last`・`empty?`・`include?`（`count(x)` と同じ比べ方）・`reverse`（新しい配列）・`join`
    | "<<", [v] => (.ok (.ref "Array" a), st.setHeap a (.arr (xs ++ [v])))
    | "first", [] => (.ok (xs.head?.getD .nil), st)
    | "last", [] => (.ok (xs.getLast?.getD .nil), st)
    | "empty?", [] => (.ok (.bool xs.isEmpty), st)
    | "include?", [x] => liftE st ((countEqE mode st.heap x xs).map (fun n => .bool (decide (0 < n))))
    | "reverse", [] => allocO "Array" (.arr xs.reverse) st
    -- 書き換えできる String の要素は中身をつなぐ
    | "join", [] => match arrJoin (xs.map (strDeref st.heap)) "" with
      | .ok v => (.ok v, st)
      | .error e => byteJoinO true (xs.map (strDeref st.heap)) none e st
    | "join", [.str sep] => match arrJoin (xs.map (strDeref st.heap)) sep with
      | .ok v => (.ok v, st)
      | .error e => byteJoinO true (xs.map (strDeref st.heap)) (some (.str sep)) e st
    | "join", [.ref "String" b] =>
      byteJoinO true (xs.map (strDeref st.heap)) (some (.ref "String" b)) (.outOfModel "Array#join with this separator") st
    -- Array#take_while・drop_while の最後の切り出し（`rb_ary_subseq`。Ruby からは呼べない名前）
    | "%take", [.int i] => allocO "Array" (.arr (xs.take i.toNat)) st
    | "%drop", [.int i] => allocO "Array" (.arr (xs.drop i.toNat)) st
    -- `delete(x)`（ブロックなし。`rb_ary_delete`）: `e == x` が真の要素を取り除き、最後に取り除いた要素を返す。
    -- 1つもなければ配列を変えずに nil（ブロックつきは Enumerable の表の `Array#delete` が `include?` と組み合わせて呼ぶ）
    | "delete", [x] =>
      match deleteEqE mode st.heap x xs with
      | .ok (ys, some r) => (.ok r, st.setHeap a (.arr ys))
      | .ok (_, none) => (.ok .nil, st)
      | .error e => (.error e, st)
    -- `shift`（`rb_ary_shift`）: 先頭の要素を取り除いて返す。空なら配列を変えずに nil
    | "shift", [] =>
      match xs with
      | v :: ys => (.ok v, st.setHeap a (.arr ys))
      | [] => (.ok .nil, st)
    -- `shift(n)`（`rb_ary_shift_m`）: 先頭の n 個を新しい配列にして返し、残りをその番地に書く。負なら ArgumentError
    | "shift", [.int n] =>
      if n < 0 then (.error (.exc "ArgumentError" "negative array size"), st)
      else allocO "Array" (.arr (xs.take n.toNat)) (st.setHeap a (.arr (xs.drop n.toNat)))
    -- `unshift`・`prepend`（`rb_ary_unshift_m`）: 引数を順に先頭に足し、配列そのものを返す（引数がなければ何もしない）
    | "unshift", ws => (.ok (.ref "Array" a), st.setHeap a (.arr (ws ++ xs)))
    | "prepend", ws => (.ok (.ref "Array" a), st.setHeap a (.arr (ws ++ xs)))
    -- `rotate`・`rotate(n)`（`rb_ary_rotate_m`）は回した新しい配列を、`rotate!`・`rotate!(n)`（`rb_ary_rotate_bang`）は
    -- その番地を書き換えて配列そのものを返す（`arrRotate`）。`n` は Integer だけ（Float などは意味論の対象外）
    | "rotate", [] => allocO "Array" (.arr (arrRotate xs 1)) st
    | "rotate", [.int n] => if inInt64 n then allocO "Array" (.arr (arrRotate xs n)) st else (.error rotateLongErr, st)
    | "rotate!", [] => (.ok (.ref "Array" a), st.setHeap a (.arr (arrRotate xs 1)))
    | "rotate!", [.int n] =>
      if inInt64 n then (.ok (.ref "Array" a), st.setHeap a (.arr (arrRotate xs n))) else (.error rotateLongErr, st)
    -- `insert(i, v, ...)`（`rb_ary_insert`）: 位置 `i` の前に値を入れ、配列そのものを返す（`arrInsertPos`）
    | "insert", [.int _] => (.ok (.ref "Array" a), st)
    | "insert", .int i :: w :: ws =>
      match arrInsertPos xs.length i with
      | .ok p => (.ok (.ref "Array" a), st.setHeap a (.arr (arrInsertAt xs p (w :: ws))))
      | .error e => (.error e, st)
    | "pop", [] =>
      match xs.getLast? with
      | some v => (.ok v, st.setHeap a (.arr xs.dropLast))
      | none => (.ok .nil, st)
    -- Enumerable#sort_by の並べ替え（キーの配列を渡す。Ruby からは呼べない名前）
    | "%sort_by", [.ref "Array" k] =>
      match arrGet st.heap k with
      | some ks => match sortByKeys ks xs with
        | .ok ys => allocO "Array" (.arr ys) st
        | .error e =>
          -- キーがどれも配列なら `Array#<=>` で比べる（`rowsSortBy?`）
          match rowsSortBy? st.heap ks xs with
          | some ys => allocO "Array" (.arr ys) st
          | none => (.error e, st)
      | none => (.error danglingError, st)
    -- `first(n)`・`last(n)` は `arraySendMore`（ここの場合分けを増やすと、配列のメソッドを開く証明が重くなる）
    | f, vs => arraySendMore mode a xs f vs st)

/-- 凍結した配列へのブロックなしのメソッド（`frozenSendO`）。 -/
def arrFrozenO (mode : IntMode) (a : Nat) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  frozenSendO arrMutNames arrMutIfNames (.ref "Array" a) a f (fun h h' => arrGet h a = arrGet h' a)
    (fun st => match arrGet st.heap a with
      | none => (.error danglingError, st)
      | some xs => arraySendBody%) st

/-- 配列のメソッド（`size`・`length`・`[]`・`[]=`・`push`・`pop`）。添字が Integer でないものなど、
これ以外の組は Ruby では定義されていても意味論の対象外にする。 -/
def arraySendO (mode : IntMode) (a : Nat) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match arrGet st.heap a with
  | none => arrFrozenO mode a f vs st
  | some xs =>
    arraySendBody%

/-! ## Hash（docs/decisions/2026-12-01-hash.md）

キーは Integer と String だけを扱う（`hashKeyOk`。のちに Symbol・nil・true・false・Float を足した）。キーは `eql?` で比べる
（`hashLookup`。-0.0 と 0.0 は同じキーで、NaN どうしを比べる場面は対象外）。
組は挿入した順に並べ、すでにあるキーへの代入は位置を変えない（Ruby の Hash と同じ）。 -/


/-- `h[k] = v` の後の組: キーがあれば値だけを置き換え（位置もキーも変えない）、なければ末尾に足す。キーは `eql?` で比べる。 -/
def hashInsert (es : List (Value × Value)) (k v : Value) : List (Value × Value) :=
  if (hashLookup es k).isSome then es.map (fun p => if keyNorm p.1 = keyNorm k then (p.1, v) else p) else es ++ [(k, v)]

/-- `h.delete(k)` の後の組。キーは `eql?` で比べる。 -/
def hashErase (es : List (Value × Value)) (k : Value) : List (Value × Value) := es.filter (fun p => keyNorm p.1 ≠ keyNorm k)

/-- Hash リテラルのキーがどれも `hashKeyLike` で、NaN が多くても1つ（2つあれば同じオブジェクトかどうかで組の数が変わる）。 -/
def hashLitKeysOk (ps : List (Value × Value)) : Bool := ps.all (fun p => hashKeyLike p.1) && ps.countP (fun p => isNaNKey p.1) ≤ 1

/-- Hash リテラルの並び `k₁ :: v₁ :: ...` を組にする（長さが奇数なら none。`harness/ast.rb` は作らない）。 -/
def hashPairs : List Value → Option (List (Value × Value))
  | [] => some []
  | k :: v :: r => (hashPairs r).map ((k, v) :: ·)
  | [_] => none

/-- 番地 `b` の Set に、Hash のキーにした印 `%keyed` をつける。 -/
def setMarkKeyed (st : St) (b : Nat) : St :=
  match fieldsGet st.heap b with
  | some fs => st.setHeap b (.fields (Env.set fs "%keyed" (.bool true)))
  | none => st

/-- ヒープに置いたクラス `c` のオブジェクトを、同一性で比べるキーにしてよいか: 組み込みのクラスでなく、Struct・Data でない。 -/
def hashObjKeyOk (h : Heap) (c : String) : Bool :=
  !(builtinClassNames.contains c) && c != "Regexp" && c != "MatchData" && !c.startsWith "%" && (structMembersH h c).isNone

/-- Array・Hash のキーがある Hash リテラルの組（docs/decisions/2026-12-20-array-keys.md）: キーを順に足し（Array・Hash は `arrKeyFind`、
Set は `refKeyFind`、書き換えできる String は中身、ほかは `hashKeyIn` のキーと `hashObjKeyOk` のオブジェクトを `hashInsert`）、新しく足した Array のキーの形を残すヒープの配列（`akeySnapObj`）を集める。
決められないキーがあれば none。 -/
def hashLitArr (h : Heap) : List (Value × Value) → List (Value × Value) → List HeapObj →
    Option (List (Value × Value) × List HeapObj)
  | [], es, ss => some (es, ss)
  | (k, v) :: r, es, ss =>
    match k with
    | .ref "Array" b | .ref "Hash" b =>
      match keyForm h (h.length + 1) k with
      | some fk =>
        match arrKeyFind (h ++ ss) fk es with
        | some (some q) => hashLitArr h r (es.map (fun p => if p.1 = q.1 then (p.1, v) else p)) ss
        | some none => hashLitArr h r (es ++ [(k, v)]) (ss ++ [akeySnapObj b fk])
        | none => none
      | none => none
    -- Set のキー（印 `%keyed` は `hashLitO` がつける）と、同一性で比べるオブジェクトのキー
    | .ref "Set" _ =>
      match refKeyFind h es k with
      | some (some q) => hashLitArr h r (es.map (fun p => if p.1 = q.1 then (p.1, v) else p)) ss
      | some none => hashLitArr h r (es ++ [(k, v)]) ss
      | none => none
    -- 書き換えできる String のキーは中身の複製（`hashRefKeyO` と同じ）
    | .ref c b =>
      if (hashObjKeyOk h c && !ownKey h k) || hashKeyIn es (strDeref h k) then hashLitArr h r (hashInsert es (strDeref h k) v) ss
      -- Struct・Data のキーは Array と同じ
      else if structKey h k then
        match keyForm h (h.length + 1) k with
        | some fk =>
          match arrKeyFind (h ++ ss) fk es with
          | some (some q) => hashLitArr h r (es.map (fun p => if p.1 = q.1 then (p.1, v) else p)) ss
          | some none => hashLitArr h r (es ++ [(k, v)]) (ss ++ [akeySnapObj b fk])
          | none => none
        | none => none
      else none
    | _ => if hashKeyIn es k then hashLitArr h r (hashInsert es k v) ss else none

/-- Hash を作る（`Expr.hash` の値。並びは既定値、キー、値、キー、値…）。同じキーが2回あれば後の値（Ruby と同じ）。 -/
def hashLitO (vs : List Value) (st : St) : Outcome Value :=
  match vs with
  | d :: kvs =>
    match hashPairs kvs with
    | some ps =>
      if hashLitKeysOk ps then
        allocO "Hash" (.hash (ps.foldl (fun es p => hashInsert es p.1 p.2) []) d 0) st
      else match hashLitArr st.heap ps [] [] with
        | some (es, ss) =>
          let st' := es.foldl (fun s p => match p.1 with | .ref "Set" b => setMarkKeyed s b | _ => s) st
          (.ok (.ref "Hash" st.heap.length), { st' with heap := st'.heap ++ [.hash es d 0] ++ ss })
        | none => (.error (.outOfModel "a Hash key other than Integer, String or Symbol"), st)
    | none => (.error danglingError, st)
  | [] => (.error danglingError, st)

/-- KeyError のメッセージに出すキー（`inspect`）。 -/
def hashKeyInspect : Value → String
  | .str s => "\"" ++ s ++ "\""
  | .sym s => ":" ++ s
  | .nil => "nil"
  | v => v.toS

/-- `each` の間に新しいキーを足したとき（CRuby も Spinel も同じ。2026-12-01 に確認）。 -/
def hashIterAddError : Error := .exc "RuntimeError" "can't add a new key into hash during iteration"

/-! ### Hash のブロックなしのメソッドの続き（docs/decisions/2026-12-12-hash-methods.md）

`hashSendCore` が扱わない名前は `hashSendMore` に渡す（`hashSendCore` の場合を増やすと、Hash のメソッドを開く証明が重くなる）。
キーに Array・Hash を渡したときは、表に同じキーはない（`hashMissKey`）として `hashMissO` が答える。 -/


/-- KeyError のメッセージ（`key not found: キーの inspect`）。表示できないキーは意味論の対象外。 -/
def hashKeyError (h : Heap) (k : Value) : Error :=
  match inspectTop? h k with
  | some t => .exc "KeyError" s!"key not found: {t}"
  | none => .outOfModel "KeyError for a key that is not shown in the semantics"

/-- 引数の Hash の組の列（`merge`・`update` など）。Hash でない引数（CRuby は `to_hash` で変換するか TypeError）と、
NaN のキーを持つ Hash（同じオブジェクトかどうかで結果が変わる）は none。 -/
def hashArgs (h : Heap) : List Value → Option (List (List (Value × Value)))
  | [] => some []
  | .ref "Hash" b :: r =>
    match hashGetF h b with
    | some (fs, _, _) => if hasNaNKey fs then none else (hashArgs h r).map (fs :: ·)
    | none => none
  | _ :: _ => none

/-- `merge`・`update`: 引数の Hash の組を順に `hashInsert` で足す（あるキーは値だけを置き換え、位置とキーは変えない）。 -/
def hashMergeAll (es : List (Value × Value)) (fss : List (List (Value × Value))) : List (Value × Value) :=
  fss.foldl (fun acc fs => fs.foldl (fun acc p => hashInsert acc p.1 p.2) acc) es

/-- 組の列にキー `k` と値 `v` を足す（あるキーは値だけを置き換え、位置とキーは変えない）。Array のキーは `arrKeyFind` で探し、
新しく足すならいまの形を残す（`akeySnapObj`。CRuby は足すときのいまの中身で `hash` を覚える）。Hash のキーも同じ。
Set のキーは `setKeyFind`。決められないキーは none。ほかのキーは `hashInsert`。 -/
def hashInsertR (h : Heap) (acc : List (Value × Value) × List HeapObj) (k v : Value) :
    Option (List (Value × Value) × List HeapObj) :=
  let (es, ss) := acc
  if refKey k then
    match k, keyForm h (h.length + 1) k with
    | .ref "Array" b, some fk | .ref "Hash" b, some fk =>
      match arrKeyFind (h ++ ss) fk es with
      | some (some q) => some (es.map (fun p => if p.1 = q.1 then (p.1, v) else p), ss)
      | some none => if es.any (fun p => p.1 = k) then none else some (es ++ [(k, v)], ss ++ [akeySnapObj b fk])
      | none => none
    -- Set のキーは、もとの Hash のキーにしたときに印 `%keyed` がついている（`hashSetKeyO`）
    | .ref "Set" _, _ =>
      match refKeyFind h es k with
      | some (some q) => some (es.map (fun p => if p.1 = q.1 then (p.1, v) else p), ss)
      | some none => some (es ++ [(k, v)], ss)
      | none => none
    | _, _ => none
  else if structKey h k then
    match k, keyForm h (h.length + 1) k with
    | .ref _ b, some fk =>
      match arrKeyFind (h ++ ss) fk es with
      | some (some q) => some (es.map (fun p => if p.1 = q.1 then (p.1, v) else p), ss)
      | some none => if es.any (fun p => p.1 = k) then none else some (es ++ [(k, v)], ss ++ [akeySnapObj b fk])
      | none => none
    | _, _ => none
  else if ownKey h k then none
  else some (hashInsert es k v, ss)

/-- `merge`・`update` の組（`hashMergeAll`）。どちらかに中身で比べるキー（Array・Set・Hash）があれば、キーを `hashInsertR` で
足す（キーを同一性で比べてはいけない）。新しく足した Array のキーの形を残すヒープの配列も返す。決められなければ none。 -/
def hashMergeR (h : Heap) (es : List (Value × Value)) (fss : List (List (Value × Value))) :
    Option (List (Value × Value) × List HeapObj) :=
  if (es ++ fss.flatten).any (fun p => formKey h p.1) then
    fss.foldlM (fun acc fs => fs.foldlM (fun acc p => hashInsertR h acc p.1 p.2) acc) (es, [])
  else some (hashMergeAll es fss, [])

/-- キーに Array か Hash（番地 `b`）を渡した Hash（番地 `a`）のメソッド（`[]`・`key?` の仲間・`fetch`・`delete`・`[]=`）。キーの形
（`keyForm`）が決まらないか、表のキーと等しいかを決められなければ意味論の対象外。新しいキーを足すときは、キーにしたときの形を
ヒープの末尾に残す（`akeySnapObj`。CRuby が覚える `hash` の代わり）。キーにした Array は複製しない（CRuby の `rb_hash_aset` は
String のキーだけを複製する）。 -/
def hashArrKeyO (a : Nat) (k : Value) (f : String) (r : List Value) (st : St) : Outcome Value :=
  let oom : Outcome Value :=
    (.error (.outOfModel "a Hash key that is an Array or a Hash whose elements are not Integer, String, Symbol, nil, true, false, Float or such Arrays and Hashes"), st)
  match k with
  | .ref _ b =>
    match hashGet st.heap a with
    | none => (.error danglingError, st)
    | some (es, d, n) =>
      match keyForm st.heap (st.heap.length + 1) k with
      | none => oom
      | some fk =>
        match arrKeyFind st.heap fk es with
        | none => oom
        | some m =>
          match f, r with
          | "[]", [] => (.ok ((m.map (·.2)).getD d), st)
          | "key?", [] | "has_key?", [] | "include?", [] | "member?", [] => (.ok (.bool m.isSome), st)
          | "fetch", [dv] => (.ok ((m.map (·.2)).getD dv), st)
          | "fetch", [] => match m with
            | some (_, v) => (.ok v, st)
            | none => (.error (hashKeyError st.heap k), st)
          | "delete", [] => match m with
            | some (mk, v) => (.ok v, st.setHeap a (.hash (es.filter (fun p => !(p.1 = mk))) d n))
            | none => (.ok .nil, st)
          | "[]=", [v] => match m with
            | some (mk, _) => (.ok v, st.setHeap a (.hash (es.map (fun p => if p.1 = mk then (p.1, v) else p)) d n))
            | none =>
              if n ≠ 0 then (.error hashIterAddError, st)
              else if es.any (fun p => p.1 = k) then (.error (.outOfModel "the same Array or Hash object as two keys of a Hash"), st)
              else
                let st' := st.setHeap a (.hash (es ++ [(k, v)]) d n)
                (.ok v, { st' with heap := st'.heap ++ [akeySnapObj b fk] })
          | _, _ => oom
  | _ => oom

/-- 組の列の値を `x` と `==` で比べ（`value == x`。CRuby の `rb_equal(value, x)`）、最初に等しい組。 -/
def hashFindValue (h : Heap) (x : Value) : List (Value × Value) → Except Error (Option (Value × Value))
  | [] => .ok none
  | p :: r =>
    match hashValEq h p.2 x with
    | .ok true => .ok (some p)
    | .ok false => hashFindValue h x r
    | .error e => .error e

/-- 組 `p` を配列 `[k, v]` として `x` と `==` で比べる（`rb_ary_equal`）: `x` が配列でなければ false（`to_ary` は意味論のプログラムに
定義できない）、長さが 2 でなければ false、そうでなければキー、値の順に `==`。 -/
def hashPairEq (h : Heap) (p : Value × Value) (x : Value) : Except Error Bool :=
  match x with
  | .ref "Array" b => match arrGetF h b with
    | some [k, v] => do
      if (← hashValEq h p.1 k) then hashValEq h p.2 v else pure false
    | some _ => .ok false
    | none => .error danglingError
  | _ => .ok false

/-- 組の配列が `x` と `==` の組の数（前から比べ、最初の例外で止まる）。 -/
def hashPairCount (h : Heap) (x : Value) : List (Value × Value) → Except Error Int
  | [] => .ok 0
  | p :: r => do
    let t ← hashPairEq h p x
    let n ← hashPairCount h x r
    pure (if t then n + 1 else n)

/-- Hash の値の `eql?`: どちらも `hashKeyOk`（Integer・String・Symbol・nil・true・false と、NaN でも -0.0 でもない Float）なら
値が等しいこと（1 と 1.0 は違う）。ほかは意味論の対象外。 -/
def hashValEql (h : Heap) (v w : Value) : Except Error Bool :=
  let v := strDeref h v
  let w := strDeref h w
  if hashKeyOk v && hashKeyOk w then .ok (decide (v = w))
  else .error (.outOfModel "Hash#eql? with a value other than Integer, String, Symbol, nil, true, false or Float")

/-- `eql?` で比べる Hash どうし（CRuby の `hash_equal(h1, h2, TRUE)`）: 組の数が違えば false、そうでなければ `es` の組を順に
`fs` で探し、なければ false、あれば値を `hashValEql` で比べる。 -/
def hashEql (h : Heap) (es fs : List (Value × Value)) : Except Error Bool :=
  if es.length ≠ fs.length then .ok false
  else es.allM (fun p =>
    if isNaNKey p.1 && hasNaNKey fs then .error (.outOfModel "Hash#eql? with NaN keys on both sides (compared by identity)")
    else match hashLookupR h fs p.1 with
    | .ok (some w) => hashValEql h p.2 w
    | .ok none => .ok false
    | .error e => .error e)

/-- Float の値か（`assoc` は `==` でキーを比べるので、1 と 1.0 が等しくなる）。 -/
def isFloatV : Value → Bool
  | .float _ => true
  | _ => false

/-! ### Set をキーにする Hash（docs/decisions/2026-12-14-set-rest.md）

CRuby の Set は `hash` と `eql?` が要素で決まるので、Set を Hash のキー（と Set の要素）にできる。意味論は、要素がどれも
`hashKeyOk` の Set だけをキーにし、表のキーがどれも `hashKeyLike` か、そういう Set のときだけ、要素の集まりで比べて探す。
キーにした Set には `%keyed` の印をつけ、その後に書き換えると意味論の対象外にする（CRuby はキーの `hash` を入れたときに覚えるので、
書き換えた後の探し方は `rehash` するまで中身と食い違う）。 -/

/-- キーに Set（番地 `b`）を渡した Hash（番地 `a`）のメソッド。Set の要素の表が `a` そのもの（`s << s`）なら意味論の対象外。 -/
def hashSetKeyO (a b : Nat) (f : String) (r : List Value) (st : St) : Outcome Value :=
  let oom : Outcome Value := (.error (.outOfModel "a Hash key that is a Set whose elements are not Integer, String, Symbol, nil, true, false or Float"), st)
  match hashGet st.heap a with
  | none => (.error danglingError, st)
  | some (es, d, n) =>
    match setKeyElems st.heap b with
    | none => oom
    | some ks =>
      if setHashAddr st.heap b = some a then oom else
      match setKeyFind st.heap ks es with
      | none => oom
      | some m =>
        match f, r with
        | "[]", [] => (.ok ((m.map (·.2)).getD d), st)
        | "key?", [] | "has_key?", [] | "include?", [] | "member?", [] => (.ok (.bool m.isSome), st)
        | "fetch", [dv] => (.ok ((m.map (·.2)).getD dv), st)
        | "fetch", [] => match m with
          | some (_, v) => (.ok v, st)
          | none => (.error (hashKeyError st.heap (.ref "Set" b)), st)
        | "delete", [] => match m with
          | some (mk, v) => (.ok v, st.setHeap a (.hash (es.filter (fun p => !(p.1 = mk))) d n))
          | none => (.ok .nil, st)
        | "[]=", [v] => match m with
          | some (mk, _) => (.ok v, st.setHeap a (.hash (es.map (fun p => if p.1 = mk then (p.1, v) else p)) d n))
          | none =>
            if n ≠ 0 then (.error hashIterAddError, st)
            else (.ok v, (setMarkKeyed st b).setHeap a (.hash (es ++ [(.ref "Set" b, v)]) d n))
        | _, _ => (.error (.outOfModel s!"Hash#{f} with a Set key is not in the semantics"), st)

/-! ### ユーザーのクラスのオブジェクトをキーにする Hash（docs/decisions/2026-12-16-object-introspect.md）

`hash` も `eql?` も定義していないクラスのオブジェクトのキーは、Object#hash・Object#eql? の同一性で比べる（定義したクラスのものは
`hashOwnKeyO`。docs/decisions/2026-12-24-value-object-keys.md）。ヒープに置いたオブジェクト（`.ref C b`）は番地が同一性なので、組の列の中で値として等しいキーがちょうど同じ
オブジェクト。値オブジェクト（`.obj`）は同一性を持たないので、キーにすると意味論の対象外のまま。Struct・Data のクラスは
`hash`・`eql?` がメンバーで決まるので、形で比べる（`structKey`）。 -/

/-- オブジェクトのキー `k` で探す・足す・消す（`[]`・`key?` の仲間・`fetch`・`delete`・`[]=`）。 -/
def hashObjKeyO (a : Nat) (k : Value) (f : String) (r : List Value) (st : St) : Outcome Value :=
  match hashGet st.heap a with
  | none => (.error danglingError, st)
  | some (es, d, n) =>
    let m := hashLookup es k
    match f, r with
    | "[]", [] => (.ok (m.getD d), st)
    | "key?", [] | "has_key?", [] | "include?", [] | "member?", [] => (.ok (.bool m.isSome), st)
    | "fetch", [dv] => (.ok (m.getD dv), st)
    | "fetch", [] => match m with
      | some v => (.ok v, st)
      | none => (.error (hashKeyError st.heap k), st)
    | "delete", [] => match m with
      | some v => (.ok v, st.setHeap a (.hash (hashErase es k) d n))
      | none => (.ok .nil, st)
    | "[]=", [v] =>
      if n ≠ 0 ∧ m.isNone then (.error hashIterAddError, st)
      else (.ok v, st.setHeap a (.hash (hashInsert es k v) d n))
    | _, _ => (.error (.outOfModel s!"Hash#{f} with an object key is not in the semantics"), st)

/-- 組の列を、キーに `hashInsert` で順に入れた Hash の組にする。キーがどれも `hashKeyLike` で NaN が多くても1つのときだけ。 -/
def hashFromPairs? (ps : List (Value × Value)) : Option (List (Value × Value)) :=
  if hashLitKeysOk ps then some (ps.foldl (fun es p => hashInsert es p.1 p.2) []) else none

/-- Hash の `default=`（`rb_hash_set_default`）: 既定値を v にして v を返す（`each` の間でもよい）。`default_proc=` は nil なら
既定値を nil にする（`rb_hash_set_default_proc`）。Proc などは既定のブロックになるので意味論の対象外。ほかの名前は `hashSendMore` の
残りで、意味論の対象外（`hashSendMore` の場合分けを増やすと等式の補題を作れなくなるので分けた）。 -/
def hashSetDefaultO (a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match f, vs with
  -- 書き換えできる String は呼び出しの前に中身（`.str`）にされていて、渡した参照を既定値に持てないので、String はどれも対象外
  | "default=", [.str _] => (.error (.outOfModel "Hash#default= with a String (the semantics would keep a copy instead of the object)"), st)
  | "default=", [v] => (.ok v, st.setHeap a (.hash es v n))
  | "default_proc=", [.nil] => (.ok .nil, st.setHeap a (.hash es .nil n))
  -- 内部のメソッド `%set_assoc(k, v)`（`transform_values!`）: いまの組のうち、キーが k そのもの（Array なら同じ番地）の組の値を v にする。
  -- 同じ Array を2回キーにした Hash は作れない（`hashArrKeyO`）ので、組は高々1つ。ブロックがその組を消していれば意味論の対象外
  -- （CRuby は8組までの表では消した組のキーと値を書き戻し、`size` と中身が合わない Hash を残す）
  | "%set_assoc", [k, v] =>
    if es.any (fun p => p.1 = k) then (.ok v, st.setHeap a (.hash (es.map (fun p => if p.1 = k then (p.1, v) else p)) d n))
    else (.error (.outOfModel "Hash#transform_values! whose block deletes the entry it was called for"), st)
  -- 内部のメソッド（docs/decisions/2026-12-23-set-hash-rest.md）。`%by_identity`: キーを同一性で比べる表にした新しい写し（値は捨てる。Set だけが使う）。
  -- `%own?(k)`: この表から取り出したキー k が、まだ表にあるか
  | "%by_identity", [] => allocO "Hash" (.idHash (es.map (·.1))) st
  | "%own?", [k] => (.ok (.bool (es.any (fun p => p.1 = k))), st)
  | "default_proc=", [_] => (.error (.outOfModel "Hash#default_proc= with a value other than nil (a default block)"), st)
  | f, vs => liftE st (coreMissE (.ref "Hash" a) f vs)

/-- Hash のブロックなしのメソッドの続き（`hashSendCore` の残り）。CRuby 4.0.4 の hash.c と同じ値を返す。
書き換えるもの（`store` を除く）は、`each` の間（`n ≠ 0`）なら意味論の対象外。 -/
def hashSendMore (a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (f : String) (vs : List Value) (st : St) :
    Outcome Value :=
  let h := st.heap
  let oom (m : String) : Outcome Value := (.error (.outOfModel m), st)
  match f, vs with
  -- 自分を返す（CRuby の `rb_hash_to_h` は Hash のサブクラスでなければ自分）
  | "to_h", [] => (.ok (.ref "Hash" a), st)
  | "to_hash", [] => (.ok (.ref "Hash" a), st)
  | "dup", [] => allocO "Hash" (.hash es d 0) st
  | "deconstruct_keys", [_] => (.ok (.ref "Hash" a), st)
  | "compare_by_identity?", [] => (.ok (.bool false), st)
  -- 既定値（`Hash.new` のブロックは意味論にないので、既定のブロックはいつも nil）
  | "default", [] => (.ok d, st)
  | "default", [_] => (.ok d, st)
  | "default_proc", [] => (.ok .nil, st)
  -- `store`（`[]=` と同じ）
  | "store", [k, v] =>
    let k := strDeref h k
    if hashKeyIn es k then
      if n ≠ 0 ∧ (hashLookup es k).isNone then (.error hashIterAddError, st)
      else (.ok v, st.setHeap a (.hash (hashInsert es k v) d n))
    else match k with
      | .ref "Array" _ | .ref "Hash" _ => hashArrKeyO a k "[]=" [v] st
      | .ref "Set" b => hashSetKeyO a b "[]=" [v] st
      | .ref c _ =>
        if hashObjKeyOk h c then hashObjKeyO a k "[]=" [v] st
        else if structKey h k then hashArrKeyO a k "[]=" [v] st else oom "a Hash key other than Integer, String or Symbol"
      | _ => oom "a Hash key other than Integer, String or Symbol"
  -- `dig(k, ...)` は `self[k]`（既定値を使う）から続ける（`digO`）
  | "dig", k :: ks => digO st (.ref "Hash" a) (k :: ks)
  -- `assoc(k)` はキーを `==` で比べる。Float のキーか引数は意味論の対象外（1 と 1.0 が等しく、返すキーが表の大きさで変わる）
  | "assoc", [k] =>
    let k := strDeref h k
    if isFloatV k || es.any (fun p => isFloatV p.1) then oom "Hash#assoc with a Float key"
    else match hashFind es k with
      | some (some v) => allocO "Array" (.arr [k, v]) st
      | some none => (.ok .nil, st)
      | none => oom "a Hash key other than Integer, String or Symbol"
  | "values_at", ks =>
    match ks.mapM (fun k => hashFind es (strDeref h k)) with
    | some rs => allocO "Array" (.arr (rs.map (·.getD d))) st
    | none => oom "a Hash key other than Integer, String or Symbol"
  -- `fetch_values`: 見つからない最初のキーで KeyError
  | "fetch_values", ks =>
    match ks.mapM (fun k => (hashFind es (strDeref h k)).map (fun r => (strDeref h k, r))) with
    | some rs =>
      match rs.find? (fun p => p.2.isNone) with
      | some (k, _) => (.error (hashKeyError h k), st)
      | none => allocO "Array" (.arr (rs.map (fun p => p.2.getD .nil))) st
    | none => oom "a Hash key other than Integer, String or Symbol"
  -- `slice(k, ...)`: 見つかったキーを引数の順に（キーは引数のもの）。既定値は nil
  | "slice", ks =>
    match ks.mapM (fun k => (hashFind es (strDeref h k)).map (fun r => (strDeref h k, r))) with
    | some rs => allocO "Hash" (.hash (rs.foldl (fun acc p =>
        match p.2 with
        | some v => hashInsert acc p.1 v
        | none => acc) []) .nil 0) st
    | none => oom "a Hash key other than Integer, String or Symbol"
  -- `except(k, ...)`: 引数のキーを除いた Hash。既定値は nil
  | "except", ks =>
    let ks := ks.map (strDeref h)
    if ks.all (fun k => (hashFind es k).isSome) then
      allocO "Hash" (.hash (es.filter (fun p => !ks.any (fun k => hashKeyIn es k && keyNorm p.1 == keyNorm k))) .nil 0) st
    else oom "a Hash key other than Integer, String or Symbol"
  -- `invert`: 値をキーにする（書き換えできる String は中身の String に。CRuby も複製して凍結する）
  | "invert", [] =>
    match hashFromPairs? (es.map (fun p => (strDeref h p.2, p.1))) with
    | some fs => allocO "Hash" (.hash fs .nil 0) st
    | none => oom "Hash#invert with a value that is not a Hash key in the semantics"
  -- `compact`: 値が nil の組を除く（既定値は残す）
  | "compact", [] => allocO "Hash" (.hash (es.filter (fun p => p.2 != .nil)) d 0) st
  | "compact!", [] =>
    if n ≠ 0 then oom "Hash#compact! during each"
    else if es.any (fun p => p.2 == .nil) then (.ok (.ref "Hash" a), st.setHeap a (.hash (es.filter (fun p => p.2 != .nil)) d n))
    else (.ok .nil, st)
  | "clear", [] =>
    if n ≠ 0 then oom "Hash#clear during each" else (.ok (.ref "Hash" a), st.setHeap a (.hash [] d n))
  -- キーは Integer・String などの値なので、ハッシュ値を計算し直しても変わらない
  -- Array のキーは、キーにしてから書き換えていなければ同じ（`arrKeyStable`）。書き換えたものは意味論の対象外
  | "rehash", [] =>
    if n ≠ 0 then oom "Hash#rehash during each"
    else if es.all (fun p => arrKeyStable h p.1) then (.ok (.ref "Hash" a), st)
    else oom "Hash#rehash with an Array or Hash key changed after it became a key"
  -- `shift`: 最初の組を取り除いて `[k, v]`。空なら nil（既定値によらない）
  | "shift", [] =>
    if n ≠ 0 then oom "Hash#shift during each"
    else match es with
      | [] => (.ok .nil, st)
      | (k, v) :: r => allocO "Array" (.arr [k, v]) (st.setHeap a (.hash r d n))
  -- `flatten`・`flatten(1)`: キーと値を交互に並べた配列（値の配列は平らにしない）
  | "flatten", [] => allocO "Array" (.arr (es.flatMap (fun p => [p.1, p.2]))) st
  | "flatten", [.int 1] => allocO "Array" (.arr (es.flatMap (fun p => [p.1, p.2]))) st
  -- `merge`: 写した Hash に引数の Hash を順に足す（既定値は残す）
  | "merge", hs =>
    match hashArgs h hs with
    | some fss => if hasNaNKey es && !fss.isEmpty then oom "Hash#merge with NaN keys"
      else match hashMergeR h es fss with
        | some (ms, ss) => (.ok (.ref "Hash" st.heap.length), { st with heap := st.heap ++ [.hash ms d 0] ++ ss })
        | none => oom "Hash#merge with keys that are not compared in the semantics"
    | none => oom "Hash#merge with an argument other than a Hash"
  | "merge!", hs | "update", hs =>
    if n ≠ 0 then oom s!"Hash#{f} during each"
    else match hashArgs h hs with
      | some fss => if hasNaNKey es && !fss.isEmpty then oom s!"Hash#{f} with NaN keys"
        else match hashMergeR h es fss with
          | some (ms, ss) =>
            let st' := st.setHeap a (.hash ms d n)
            (.ok (.ref "Hash" a), { st' with heap := st'.heap ++ ss })
          | none => oom s!"Hash#{f} with keys that are not compared in the semantics"
      | none => oom s!"Hash#{f} with an argument other than a Hash"
  -- `replace(other)`: 組と既定値を写す
  | "replace", [.ref "Hash" b] =>
    if n ≠ 0 then oom "Hash#replace during each"
    else match hashGetF h b with
      | some (fs, d2, _) => (.ok (.ref "Hash" a), st.setHeap a (.hash fs d2 n))
      | none => (.error danglingError, st)
  -- `transform_keys(map)`: 新しいキーは `map[k]`、なければ k（同じキーになれば後の値）。既定値は nil
  | "transform_keys", [.ref "Hash" b] =>
    match hashGetF h b with
    | some (ms, _, _) =>
      if hasNaNKey es && hasNaNKey ms then oom "Hash#transform_keys with NaN keys"
      else match hashFromPairs? (es.map (fun p => (strDeref h ((hashLookup ms p.1).getD p.1), p.2))) with
        | some fs => allocO "Hash" (.hash fs .nil 0) st
        | none => oom "Hash#transform_keys to a key that is not a Hash key in the semantics"
    | none => (.error danglingError, st)
  -- 値を `==` で探す
  | "has_value?", [x] | "value?", [x] =>
    match hashFindValue h x es with
    | .ok r => (.ok (.bool r.isSome), st)
    | .error e => (.error e, st)
  | "key", [x] =>
    match hashFindValue h x es with
    | .ok r => (.ok ((r.map (·.1)).getD .nil), st)
    | .error e => (.error e, st)
  | "rassoc", [x] =>
    match hashFindValue h x es with
    | .ok (some (k, v)) => allocO "Array" (.arr [k, v]) st
    | .ok none => (.ok .nil, st)
    | .error e => (.error e, st)
  -- 部分集合の比較（相手が Hash でなければ CRuby は `to_hash` で変換するか TypeError。意味論の対象外）
  | "<=", [.ref "Hash" b] => hashCmpO .le a b st
  | "<", [.ref "Hash" b] => hashCmpO .lt a b st
  | ">=", [.ref "Hash" b] => hashCmpO .ge a b st
  | ">", [.ref "Hash" b] => hashCmpO .gt a b st
  -- `eql?`: Hash でなければ false（`to_hash` はユーザーのクラスに定義できない）
  | "eql?", [.ref "Hash" b] =>
    if a = b then (.ok (.bool true), st)
    else match hashGetF h b with
      | some (fs, _, _) => match hashEql h es fs with
        | .ok t => (.ok (.bool t), st)
        | .error e => (.error e, st)
      | none => (.error danglingError, st)
  | "eql?", [_] => (.ok (.bool false), st)
  -- `===`（Hash は定義せず Kernel#===、`rb_equal`）: 同じものか `==`（docs/decisions/2026-12-15-hash-rest.md）
  | "===", [x] => liftE st ((hashValEq h (.ref "Hash" a) x).map .bool)
  -- `count(obj)`（Enumerable#count の `count_i`）: 組の配列 `[k, v]` が `obj` と `==` の組の数
  | "count", [x] => liftE st ((hashPairCount h x es).map .int)
  | f, vs => hashSetDefaultO a es d n f vs st

/-- キーに Array・Hash を渡した Hash のメソッド（`hashMissKey` なら見つからない）。 -/
def hashMissO (a : Nat) (f : String) (k : Value) (r : List Value) (st : St) : Outcome Value :=
  match hashGet st.heap a with
  | none => (.error danglingError, st)
  | some (es, d, _) =>
    if hashMissKey es k then
      match f, r with
      | "[]", [] => (.ok d, st)
      | "key?", [] | "has_key?", [] | "include?", [] | "member?", [] => (.ok (.bool false), st)
      | "fetch", [dv] => (.ok dv, st)
      | "fetch", [] => (.error (hashKeyError st.heap k), st)
      | "delete", [] => (.ok .nil, st)
      | _, _ => hashArrKeyO a k f r st
    else hashArrKeyO a k f r st

/-- `Hash#to_proc` の Proc: 引数 `%k` の lambda で、本体は `%h[%k]`（`%h` は Hash）。`%` を含む名前は Ruby の変数と重ならない -/
def hashProcObj (a : Nat) : HeapObj :=
  .proc true ["%k"] (.send (.var "%h") "[]" [.var "%k"]) [("%h", .ref "Hash" a)]

/-- Hash のメソッドの本体（`[]`・`[]=`・`size`・`length`・`empty?`・`key?`・`has_key?`・`include?`・`member?`・`fetch`・
`delete`・`keys`・`values`）。受けつけないキーは `badKey`、これ以外の組は意味論の対象外。
`each` の間の `delete` は組を消すだけで、まだ渡していない組を飛ばすのは繰り返しの側（`hashSkipW`）。 -/
def hashSendCore (a : Nat) (f : String) (vs : List Value) (st : St) (badKey : Outcome Value) : Outcome Value :=
  match hashGet st.heap a with
  | none => (.error danglingError, st)
  | some (es, d, n) =>
    match f, vs with
    | "[]", [k] => if hashKeyIn es k then (.ok ((hashLookup es k).getD d), st) else badKey
    | "[]=", [k, v] =>
      if hashKeyIn es k then
        if n ≠ 0 ∧ (hashLookup es k).isNone then (.error hashIterAddError, st)
        else (.ok v, st.setHeap a (.hash (hashInsert es k v) d n))
      else badKey
    | "size", [] => (.ok (.int es.length), st)
    | "length", [] => (.ok (.int es.length), st)
    | "count", [] => (.ok (.int es.length), st)
    -- `to_s`（`inspect` と同じ。値が意味論で表示できるものだけ）
    | "to_s", [] => match inspectTop? st.heap (.ref "Hash" a) with
      | some t => (.ok (.str t), st)
      | none => (.error (.outOfModel "Hash#to_s of a Hash with a value that is not shown in the semantics"), st)
    -- `inspect`（`to_s` と同じ）
    | "inspect", [] => match inspectTop? st.heap (.ref "Hash" a) with
      | some t => (.ok (.str t), st)
      | none => (.error (.outOfModel "Hash#inspect of a Hash with a value that is not shown in the semantics"), st)
    | "empty?", [] => (.ok (.bool es.isEmpty), st)
    -- `to_proc`: 引数1つの lambda で、呼ぶと `h[k]`（CRuby の hash.c の `hash_proc_call` は `rb_hash_aref`。
    -- docs/decisions/2026-12-14-proc-block-hash-to-proc.md）
    | "to_proc", [] => allocO "Proc" (hashProcObj a) st
    | "key?", [k] => if hashKeyIn es k then (.ok (.bool (hashLookup es k).isSome), st) else badKey
    | "has_key?", [k] => if hashKeyIn es k then (.ok (.bool (hashLookup es k).isSome), st) else badKey
    | "include?", [k] => if hashKeyIn es k then (.ok (.bool (hashLookup es k).isSome), st) else badKey
    | "member?", [k] => if hashKeyIn es k then (.ok (.bool (hashLookup es k).isSome), st) else badKey
    | "fetch", [k] =>
      if hashKeyIn es k then
        match hashLookup es k with
        | some v => (.ok v, st)
        | none => (.error (.exc "KeyError" s!"key not found: {hashKeyInspect k}"), st)
      else badKey
    | "fetch", [k, dv] => if hashKeyIn es k then (.ok ((hashLookup es k).getD dv), st) else badKey
    | "delete", [k] =>
      if hashKeyIn es k then (.ok ((hashLookup es k).getD .nil), st.setHeap a (.hash (hashErase es k) d n))
      else badKey
    | "keys", [] => allocO "Array" (.arr (es.map (·.1))) st
    | "values", [] => allocO "Array" (.arr (es.map (·.2))) st
    -- 1つ目の引数の書き換えできる String は中身の String にして渡す（キーと、`==` で比べる値。`store` の値は2つ目）
    | f, vs => hashSendMore a es d n f (match vs with | v :: r => strDeref st.heap v :: r | [] => []) st

attribute [simp] hashSendCore

/-- キーが書き換えできる String の Hash のメソッド: いまの中身の `.str` をキーにして `hashSendCore` を呼ぶ（Ruby の Hash は
String のキーを複製して凍結してしまい、`eql?` と `hash` は中身で決まる。docs/decisions/2026-12-07-fresh-strings.md）。
Array・Hash のキーは `hashMissO`、ほかの受けつけないキーは意味論の対象外。 -/
def hashRefKeyO (a : Nat) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  let bad : Outcome Value := (.error (.outOfModel "a Hash key other than Integer, String or Symbol"), st)
  match vs with
  | .ref "String" b :: r => match strGetF st.heap b with
    | some s => hashSendCore a f (.str s :: r) st bad
    | none => (.error danglingError, st)
  -- Array・Hash のキー（`hashMissO`）
  | .ref "Array" b :: r => hashMissO a f (.ref "Array" b) r st
  | .ref "Hash" b :: r => hashMissO a f (.ref "Hash" b) r st
  -- Set のキー（`hashSetKeyO`）
  | .ref "Set" b :: r => hashSetKeyO a b f r st
  -- ヒープに置いたユーザーのクラスのオブジェクトのキー（`hashObjKeyO`）
  | .ref c b :: r =>
    if hashObjKeyOk st.heap c then hashObjKeyO a (.ref c b) f r st
    -- Struct・Data のキーは Array と同じく中身の形で比べる
    else if structKey st.heap (.ref c b) then hashArrKeyO a (.ref c b) f r st else bad
  | _ => bad

/-- CRuby が値そのものを持つ（同じ値がいつも同じオブジェクトになる）Float か: 0.0 と、絶対値が 2^-200〜2^200 のもの
（flonum。境目は 2^-255 と 2^256 の近くだが、内側だけにする）。 -/
def flonumLike (x : Float.Model) : Bool :=
  let a := intToFloat (2 ^ 200)
  let b := intToFloat 1 / a
  (x == intToFloat 0 && !floatSignBit x) || (b ≤ x && x ≤ a) || (b ≤ -x && -x ≤ a)

/-- `v.equal?(w)`（docs/decisions/2026-12-22-class-values.md）。同じオブジェクトかが意味論の値から決まらないものは none:
中身の等しい String・Range・例外・値オブジェクト（意味論は同じ中身の値を区別しない）と、Proc など、CRuby が同じものを
使い回しうるオブジェクトの番地が違うとき。
- 即値（nil・true・false・Symbol・62 ビットに収まる Integer・`flonumLike` の Float）とクラスは、値が同じなら同じオブジェクト
- ヒープのオブジェクトは番地が同じなら同じオブジェクト。番地が違えば、中身を書き換えられるクラスのもの（`identRef`）は別のオブジェクト
- 値が違えば別のオブジェクト -/
def sameObj? (v w : Value) : Option Bool :=
  match v, w with
  | .ref c a, .ref d b =>
    if v = w then some true
    else if a ≠ b ∧ (c ≠ d ∨ identRef c) then some false else none
  | .ref c _, .obj d _ | .obj c _, .ref d _ => if c = d then none else some false
  -- 3つ目は raise や捕まえたときに変わる印（`excMark`）なので、同じ例外でも違うことがある
  | .exc c m _, .exc d n _ => if c = d ∧ m = n then none else some false
  | _, _ =>
    if v ≠ w then some false
    else match v with
      | .nil | .bool _ | .sym _ | .obj "Class" _ => some true
      | .int n => if -(2 ^ 62) ≤ n ∧ n < 2 ^ 62 then some true else none
      | .float x => if flonumLike x then some true else none
      | _ => none
where
  identRef (c : String) : Bool :=
    ["Array", "Hash", "String", "Set", "StringIO"].contains c ||
      !(builtinClassNames.contains c || reservedClassNames.contains c || c.startsWith "%" || c = "Regexp" || c = "MatchData" ||
        c = "Encoding" || c = "Thread::Mutex" || c = "Thread::Queue")

/-- 中身の等しい、別々の値として持っている凍結した String か（`equal?`）。CRuby は凍結した String を重複なしの表で共有しうるので
（`"a".freeze` どうしや、その `-s`）、同じオブジェクトかは意味論の値から決まらない。片方が凍結していなければ別のオブジェクト。 -/
def frozenStrTie (h : Heap) (v w : Value) : Bool :=
  let fz : Value → Bool := fun
    | .ref "String" a => isFrozenAt h a
    | .str _ => true
    | _ => false
  v != w && fz v && fz w && strView? h v == strView? h w

/-! ### 要素を同一性で比べる Set の表（docs/decisions/2026-12-23-set-hash-rest.md）

`Set#compare_by_identity` を呼んだ Set の `@h` は、Hash の代わりに `HeapObj.idHash`（要素を挿入した順に）を指す。要素は `equal?`
（`sameObj?`・`frozenStrTie`）で比べ、同じオブジェクトかが意味論の値から決まらない組に当たったら意味論の対象外にする。 -/

/-- 要素の列 `ks` に `v` と同じオブジェクトがあるか。決まらなければ none。 -/
def idFind (h : Heap) (v : Value) : List Value → Option Bool
  | [] => some false
  | k :: r =>
    match (if frozenStrTie h k v then none else sameObj? k v) with
    | some true => some true
    | some false => idFind h v r
    | none => none

/-- 同一性で比べる表（番地 `a`、要素 `ks`）のメソッド。Set の本体（`setMethods`）が `@h` に呼ぶものだけ。凍結した表を書き換えるのは
Set の本体が先に FrozenError にする（`thawedO`）ので、ここまで来たら意味論の対象外。 -/
def idHashSendO (a : Nat) (ks : List Value) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  let oom (m : String) : Outcome Value := (.error (.outOfModel m), st)
  let find (v : Value) (k : Bool → Outcome Value) : Outcome Value :=
    match idFind st.heap v ks with
    | some b => k b
    | none => oom "a Set compared by identity with an element whose identity is not in the semantics"
  let write (ks' : List Value) (r : Value) : Outcome Value :=
    if isFrozenAt st.heap a then oom s!"Set##{f} that modifies a frozen Set" else (.ok r, st.setHeap a (.idHash ks'))
  match f, vs with
  | "size", [] => (.ok (.int ks.length), st)
  | "empty?", [] => (.ok (.bool ks.isEmpty), st)
  | "keys", [] => allocO "Array" (.arr ks) st
  | "key?", [v] => find v (fun b => (.ok (.bool b), st))
  | "[]=", [v, _] => find v (fun b => if b then (.ok v, st) else write (ks ++ [v]) v)
  -- 同じオブジェクトは値も等しく、値の等しい別の要素があれば `find` が決まらないので、値の等しい要素を除けばよい
  | "delete", [v] => find v (fun b => if b then write (ks.filter (fun k => k ≠ v)) (.bool true) else (.ok .nil, st))
  | "clear", [] => write [] .nil
  | "compare_by_identity?", [] => (.ok (.bool true), st)
  | "%own?", [v] => (.ok (.bool (ks.contains v)), st)
  | f, _ => oom s!"Set compared by identity: {f} is not in the semantics"

/-- Hash のメソッド（`hashSendCore`）。受けつけないキーは `hashRefKeyO`。 -/
def hashSendO (a : Nat) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match hashGet st.heap a with
  | some _ => hashSendCore a f vs st (hashRefKeyO a f vs st)
  | none =>
    match idHashGetF st.heap a with
    -- 同一性で比べる Set の要素の表
    | some ks => idHashSendO a ks f vs st
    -- 凍結した Hash（docs/decisions/2026-12-22-freeze.md）
    | none => frozenSendO hashMutNames [] (.ref "Hash" a) a f (fun h h' => hashGet h a = hashGet h' a)
        (fun st => hashSendCore a f vs st (hashRefKeyO a f vs st)) st

/-- いまのオブジェクトの値（`curRef` と同じく、作りかけのオブジェクトを先に見る）。 -/
def curSelf (env : Env) : Value :=
  match List.lookup ctorKey env with
  | some v => v
  | none => (List.lookup selfKey env).getD .nil

/-- `@x = v` の結果。いまのオブジェクトがヒープにあればヒープを書き換える（どのメソッドの中でもよい）。
値オブジェクトなら initialize の中だけ。 -/
def ivarSetO (st : St) (x : String) (v : Value) : Outcome Value :=
  match curRef st.env with
  | some a =>
    match fieldsGet st.heap a with
    | some fs => (.ok v, st.setHeap a (.fields (Env.ivarUpd fs x v)))
    -- 凍結したオブジェクト
    | none => match fieldsGetF st.heap a with
      | some _ => (.error (frozenErr st.heap (curSelf st.env)), st)
      | none => (.error danglingError, st)
  | none =>
    match setIvar st.env x v with
    | .ok env' => (.ok v, { st with env := env' })
    | .error e => (.error e, st)

/-- `@x` の結果。いまのオブジェクトがヒープにあればヒープから読む。 -/
def ivarO (st : St) (x : String) : Outcome Value :=
  match curRef st.env with
  | some a =>
    match fieldsGetF st.heap a with
    | some fs => (.ok (Env.lookup fs x), st)
    | none => (.error danglingError, st)
  | none => liftE st (evalIvar st.env x)

theorem ivarO_of_curFields {st : St} {fs : List (String × Value)} (h : curFields st.env = some fs) (x : String) :
    ivarO st x = (.ok (Env.lookup fs x), st) := by
  simp [ivarO, curRef_of_curFields h, evalIvar, h, liftE]

theorem ivarSetO_of_ctor {st : St} {cls : String} {fs : List (String × Value)}
    (h : List.lookup ctorKey st.env = some (.obj cls fs)) (x : String) (v : Value) :
    ivarSetO st x v = (.ok v, { st with env := st.env.set ctorKey (.obj cls (Env.ivarUpd fs x v)) }) := by
  have hr : curRef st.env = none := by simp [curRef, h]
  simp [ivarSetO, hr, setIvar, h]

/-! ## Proc にとらえられる変数（docs/decisions/2026-11-30-proc.md）

Proc の本体が参照する外側のローカル変数は、Proc を作る時点でヒープのセル（`HeapObj.cell`）に移し、変数の値を
セルへの参照 `.ref "%cell" a` にする。とらえられうる変数は `cvar` / `cassign` で読み書きし、セルなら中身を読み書きする。
セルへの参照は変数の値の中にだけあり、`cvar` が中身を読むので、Ruby の値としては外に出ない。 -/

/-- セルへの参照なら中身、そうでなければそのままの値。 -/
def cellRead (h : Heap) : Value → Value
  | .ref "%cell" a =>
    match h[a]? with
    | some (.cell v) => v
    | _ => .nil
  | v => v

@[simp] theorem cellRead_int (h : Heap) (n : Int) : cellRead h (.int n) = .int n := rfl
@[simp] theorem cellRead_bool (h : Heap) (b : Bool) : cellRead h (.bool b) = .bool b := rfl
@[simp] theorem cellRead_nil (h : Heap) : cellRead h .nil = .nil := rfl
@[simp] theorem cellRead_str (h : Heap) (s : String) : cellRead h (.str s) = .str s := rfl
@[simp] theorem cellRead_obj (h : Heap) (c : String) (fs : List (String × Value)) : cellRead h (.obj c fs) = .obj c fs := rfl
@[simp] theorem cellRead_float (h : Heap) (f : Float.Model) : cellRead h (.float f) = .float f := rfl
@[simp] theorem cellRead_range (h : Heap) (a b : Int) (x : Bool) : cellRead h (.range a b x) = .range a b x := rfl

/-- `cvar x` の結果。 -/
def cvarO (st : St) (x : String) : Outcome Value := (.ok (cellRead st.heap (st.env.lookup x)), st)

/-- `cassign x v` の結果: 変数がセルなら中身を書き換え、そうでなければふつうの代入。 -/
def cassignO (st : St) (x : String) (v : Value) : Outcome Value :=
  match st.env.lookup x with
  | .ref "%cell" a => (.ok v, st.setHeap a (.cell v))
  | _ => (.ok v, { st with env := st.env.set x v })

/-- 変数 `x` をセルにする（すでにセルならそのまま。未代入なら nil のセル）。 -/
def ensureCell (st : St) (x : String) : St :=
  match st.env.lookup x with
  | .ref "%cell" _ => st
  | v => { st with heap := st.heap ++ [.cell v], env := st.env.set x (.ref "%cell" st.heap.length) }

def ensureCells (st : St) (cs : List String) : St := cs.foldl ensureCell st

/-- いまの呼び出しの印（`HeapObj.home` への参照）を入れておくローカル変数の名前（Ruby のローカル変数の名前にならない）。
本体に `return` を含む proc を書いたメソッド（か lambda）の呼び出しの中でだけ環境にある。 -/
@[simp] def homeKey : String := "%home"

/-- 呼び出しの印への参照のクラス名（Ruby の値としては外に出ない）。 -/
def homeClass : String := "%home"

/-- Proc の環境: `self`（と、ヒープに置くクラスの initialize の中なら作りかけのオブジェクト）と、呼び出しの印と、とらえる変数。
ブロックの印（`blockMarker`）は入れない（Proc の本体の `yield` と `block_given?` は `harness/ast.rb` が読まない）。 -/
def procEnv (env : Env) (cs : List String) : Env :=
  (match List.lookup selfKey env with | some v => [(selfKey, v)] | none => []) ++
  (match List.lookup ctorKey env with | some v => [(ctorKey, v)] | none => []) ++
  (match List.lookup homeKey env with | some v => [(homeKey, v)] | none => []) ++
  cs.map (fun x => (x, env.lookup x))

/-- Proc を作る（`proc { }`・`lambda { }`）。とらえる変数 `cs` をセルにしてから、環境ごとヒープに置く。
値オブジェクトの initialize の中（作りかけのオブジェクトが値で、Proc から書き換えられない）では意味論の対象外。 -/
def procLitO (lam : Bool) (ps cs : List String) (body : Expr) (st : St) : Outcome Value :=
  match List.lookup ctorKey st.env with
  | some (.obj _ _) => (.error (.outOfModel "a proc inside initialize of a value object"), st)
  | _ =>
    let st1 := ensureCells st cs
    allocO "Proc" (.proc lam ps body (procEnv st1.env cs)) st1

/-- ブロックの引数を束縛する（引数より値が少なければ nil、多ければ捨てる）。 -/
def bindParams (env : Env) : List String → List Value → Env
  | [], _ => env
  | p :: ps, vs => bindParams (env.set p (vs.headD .nil)) ps vs.tail

/-- ブロックの中だけの変数 `ls` を、呼び出し前の環境 `saved` の状態に戻す（なかったものは消す）。 -/
def restoreVars (saved : Env) : List String → Env → Env
  | [], env => env
  | x :: xs, env =>
    restoreVars saved xs
      (match List.lookup x saved with
       | some v => env.set x v
       | none => env.filter (·.1 != x))

/-- ブロックの本体（か while の本体）の結果 `x` を場合分けする: 正常に終わったか `next v` なら `k v`、
`break v` なら `kb v`、それ以外の失敗はそのまま。 -/
def handleO (x : Outcome Value) (k kb : Value → St → Outcome Value) : Outcome Value :=
  match x with
  | (.ok v, s) => k v s
  | (.error (.next v), s) => k v s
  | (.error (.brk v), s) => kb v s
  | (.error e, s) => (.error e, s)

@[simp] theorem handleO_ok (v : Value) (s : St) (k kb : Value → St → Outcome Value) : handleO (.ok v, s) k kb = k v s := rfl
@[simp] theorem handleO_next (v : Value) (s : St) (k kb : Value → St → Outcome Value) :
    handleO (.error (.next v), s) k kb = k v s := rfl
@[simp] theorem handleO_brk (v : Value) (s : St) (k kb : Value → St → Outcome Value) :
    handleO (.error (.brk v), s) k kb = kb v s := rfl
@[simp] theorem handleO_exc (c m : String) (r : Value) (s : St) (k kb : Value → St → Outcome Value) :
    handleO (.error (.exc c m r), s) k kb = (.error (.exc c m r), s) := rfl
@[simp] theorem handleO_outOfFuel (s : St) (k kb : Value → St → Outcome Value) :
    handleO (.error .outOfFuel, s) k kb = (.error .outOfFuel, s) := rfl
@[simp] theorem handleO_outOfModel (m : String) (s : St) (k kb : Value → St → Outcome Value) :
    handleO (.error (.outOfModel m), s) k kb = (.error (.outOfModel m), s) := rfl
@[simp] theorem handleO_brkOut (d : Nat) (v : Value) (s : St) (k kb : Value → St → Outcome Value) :
    handleO (.error (.brkOut d v), s) k kb = (.error (.brkOut d v), s) := rfl

/-- `yield` の引数を、ブロックの引数に束ねる値の並びにする。配列を1つだけ渡し、ブロックの引数が2つ以上なら、
配列の要素に分解する（Ruby の Proc と同じ。CRuby も Spinel も同じことを 2026-11-30 に確認）。 -/
def yieldArgs (ps : List String) (ws : List Value) (h : Heap) : List Value :=
  match ws with
  | [.ref "Array" a] => if 2 ≤ ps.length then (arrGetF h a).getD ws else ws
  | _ => ws

/-- ブロックを渡されたメソッドの中で、ブロックがあることを示すローカル変数の名前（Ruby のローカル変数の名前にならない）。 -/
def blockMarker : String := "%block"

/-- ブロックを渡してメソッド `g` を呼ぶときに、呼び出し先として使う名前（`&` は Ruby のメソッド名に入らない）。 -/
def blockName (g : String) : String := g ++ "&"

/-- 名前 `f` が `blockName g` の形で、`g` がメソッド表にあれば、その `g`。
（文字列を分解せずに、メソッド表の名前と比べる。`rfl` で計算できるようにするため） -/
def blockTarget? (ms : Methods) (f : String) : Option String :=
  (List.find? (fun (m : MethodDef) => blockName m.name == f) ms).map (·.name)

/-- メソッドの本体の結果 `x` で、`return v` が伝わってきたら値 v で正常に終わったことにする。 -/
def catchRetO (x : Outcome Value) : Outcome Value :=
  match x with
  | (.error (.ret v), s) => (.ok v, s)
  | x => x

@[simp] theorem catchRetO_ok (v : Value) (s : St) : catchRetO (.ok v, s) = (.ok v, s) := rfl
@[simp] theorem catchRetO_ret (v : Value) (s : St) : catchRetO (.error (.ret v), s) = (.ok v, s) := rfl
@[simp] theorem catchRetO_exc (c m : String) (r : Value) (s : St) : catchRetO (.error (.exc c m r), s) = (.error (.exc c m r), s) := rfl
@[simp] theorem catchRetO_outOfFuel (s : St) : catchRetO (.error .outOfFuel, s) = (.error .outOfFuel, s) := rfl
@[simp] theorem catchRetO_outOfModel (m : String) (s : St) :
    catchRetO (.error (.outOfModel m), s) = (.error (.outOfModel m), s) := rfl
@[simp] theorem catchRetO_next (v : Value) (s : St) : catchRetO (.error (.next v), s) = (.error (.next v), s) := rfl
@[simp] theorem catchRetO_brk (v : Value) (s : St) : catchRetO (.error (.brk v), s) = (.error (.brk v), s) := rfl
@[simp] theorem catchRetO_brkOut (d : Nat) (v : Value) (s : St) :
    catchRetO (.error (.brkOut d v), s) = (.error (.brkOut d v), s) := rfl

/-- ブロックの本体の結果 `x` で、`return v` が伝わってきたら `f v` にする（`yield` で呼ばれるブロックは `retOut`、
proc は `retProc`）。 -/
def retToO (f : Value → Error) (x : Outcome Value) : Outcome Value :=
  match x with
  | (.error (.ret v), s) => (.error (f v), s)
  | x => x

@[simp] theorem retToO_ok (f : Value → Error) (v : Value) (s : St) : retToO f (.ok v, s) = (.ok v, s) := rfl
@[simp] theorem retToO_ret (f : Value → Error) (v : Value) (s : St) : retToO f (.error (.ret v), s) = (.error (f v), s) := rfl
@[simp] theorem retToO_exc (f : Value → Error) (c m : String) (r : Value) (s : St) :
    retToO f (.error (.exc c m r), s) = (.error (.exc c m r), s) := rfl
@[simp] theorem retToO_outOfFuel (f : Value → Error) (s : St) : retToO f (.error .outOfFuel, s) = (.error .outOfFuel, s) := rfl
@[simp] theorem retToO_outOfModel (f : Value → Error) (m : String) (s : St) :
    retToO f (.error (.outOfModel m), s) = (.error (.outOfModel m), s) := rfl
@[simp] theorem retToO_next (f : Value → Error) (v : Value) (s : St) : retToO f (.error (.next v), s) = (.error (.next v), s) := rfl
@[simp] theorem retToO_brk (f : Value → Error) (v : Value) (s : St) : retToO f (.error (.brk v), s) = (.error (.brk v), s) := rfl
@[simp] theorem retToO_brkOut (f : Value → Error) (d : Nat) (v : Value) (s : St) :
    retToO f (.error (.brkOut d v), s) = (.error (.brkOut d v), s) := rfl

/-- `yield` で呼ばれるブロックと proc の本体の `return`（Ruby ではブロックを書いたメソッドから戻る）。は入れなかった
（は `retToO` を使い、`noRetO` はどこからも使わない）。 -/
def retInBlockError : Error := .outOfModel "return in a block passed with yield or in a proc"

/-- ブロック（`yield` で呼ばれるものか proc）の本体の結果 `x` で、`return` が伝わってきたら意味論の対象外にする。 -/
def noRetO (x : Outcome Value) : Outcome Value :=
  match x with
  | (.error (.ret _), s) => (.error retInBlockError, s)
  | x => x

@[simp] theorem noRetO_ok (v : Value) (s : St) : noRetO (.ok v, s) = (.ok v, s) := rfl
@[simp] theorem noRetO_ret (v : Value) (s : St) : noRetO (.error (.ret v), s) = (.error retInBlockError, s) := rfl
@[simp] theorem noRetO_exc (c m : String) (r : Value) (s : St) : noRetO (.error (.exc c m r), s) = (.error (.exc c m r), s) := rfl
@[simp] theorem noRetO_outOfFuel (s : St) : noRetO (.error .outOfFuel, s) = (.error .outOfFuel, s) := rfl
@[simp] theorem noRetO_outOfModel (m : String) (s : St) :
    noRetO (.error (.outOfModel m), s) = (.error (.outOfModel m), s) := rfl
@[simp] theorem noRetO_next (v : Value) (s : St) : noRetO (.error (.next v), s) = (.error (.next v), s) := rfl
@[simp] theorem noRetO_brk (v : Value) (s : St) : noRetO (.error (.brk v), s) = (.error (.brk v), s) := rfl
@[simp] theorem noRetO_brkOut (d : Nat) (v : Value) (s : St) :
    noRetO (.error (.brkOut d v), s) = (.error (.brkOut d v), s) := rfl

/-! ## proc の `return` の行き先（docs/decisions/2026-12-01-proc-return-home.md）

proc（lambda でない Proc）の本体の `return v` は、Ruby では proc を作ったメソッド（か lambda）から戻る。作った呼び出しがもう
終わっていれば LocalJumpError（`unexpected return`）、トップレベルで作った proc ならプログラムを終える。

本体に `return` を含む proc を書いたメソッド（`Expr.hasProcRet`）を呼ぶたびに、ヒープに印 `HeapObj.home` を置き、その番地を
ローカル変数 `homeKey` に入れる（`withHomeO`）。Proc はそれを環境に写す（`procEnv`）。proc の本体の `return v` は、印 `k` があれば
`retHome k v` になり（`procRetErr`）、印 `k` の呼び出しが値 v で戻る（`catchHomeO`）。そうでないメソッドの呼び出しは、
それまでと同じ（ヒープも環境も変えない）。 -/

mutual
/-- 式が `return` を含むか（入れ子の Proc の本体の中も数える）。 -/
def Expr.hasRet : Expr → Bool
  | .int _ | .bool _ | .nil | .var _ | .str _ | .self | .ivar _ | .float _ _ | .blockGiven | .cvar _ | .sym _ | .const _ => false
  | .assign _ e | .neg e | .ivarSet _ e | .next e | .brk e | .cassign _ e | .notOp e | .constSet _ e => e.hasRet
  | .binop _ a b | .opCall _ a b | .seq a b | .whileLoop a b | .doWhile a b | .andOp a b | .orOp a b | .range a b _ => a.hasRet || b.hasRet
  | .ite c t e => c.hasRet || t.hasRet || e.hasRet
  | .call _ args | .puts args | .interp args | .new _ args | .arr args | .yield args | .hash args | .pOut args | .printOut args
  | .masgn _ args => Expr.hasRetList args
  | .send r _ args => r.hasRet || Expr.hasRetList args
  | .sendBlock r _ args _ _ body => r.hasRet || Expr.hasRetList args || body.hasRet
  | .callBlock _ args _ _ body => Expr.hasRetList args || body.hasRet
  | .procLit _ _ _ body => body.hasRet
  | .callProc _ args pe => Expr.hasRetList args || pe.hasRet
  | .sendProc r _ args pe => r.hasRet || Expr.hasRetList args || pe.hasRet
  | .caseWhen sub _ bodies => sub.hasRet || Expr.hasRetList bodies
  | .ret _ => true
  | .isA e _ | .raiseC _ e | .raiseV e => e.hasRet
  | .rescue b _ hs => b.hasRet || Expr.hasRetList hs
  | .ensure b e => b.hasRet || e.hasRet
  | .rescueEx b _ hs e _ => b.hasRet || Expr.hasRetList hs || e.hasRet
  | .retry => false

def Expr.hasRetList : List Expr → Bool
  | [] => false
  | e :: es => e.hasRet || Expr.hasRetList es
end

mutual
/-- 式が、本体に `return` を含む proc（lambda でない `procLit`。`&blk` に渡すブロックを含む）を含むか。
入れ子の Proc の本体の中も数える。 -/
def Expr.hasProcRet : Expr → Bool
  | .int _ | .bool _ | .nil | .var _ | .str _ | .self | .ivar _ | .float _ _ | .blockGiven | .cvar _ | .sym _ | .const _ => false
  | .assign _ e | .neg e | .ivarSet _ e | .next e | .brk e | .cassign _ e | .notOp e | .ret e | .constSet _ e => e.hasProcRet
  | .binop _ a b | .opCall _ a b | .seq a b | .whileLoop a b | .doWhile a b | .andOp a b | .orOp a b | .range a b _ =>
    a.hasProcRet || b.hasProcRet
  | .ite c t e => c.hasProcRet || t.hasProcRet || e.hasProcRet
  | .call _ args | .puts args | .interp args | .new _ args | .arr args | .yield args | .hash args | .pOut args | .printOut args
  | .masgn _ args => Expr.hasProcRetList args
  | .send r _ args => r.hasProcRet || Expr.hasProcRetList args
  | .sendBlock r _ args _ _ body => r.hasProcRet || Expr.hasProcRetList args || body.hasProcRet
  | .callBlock _ args _ _ body => Expr.hasProcRetList args || body.hasProcRet
  | .procLit lam _ _ body => (!lam && body.hasRet) || body.hasProcRet
  | .callProc _ args pe => Expr.hasProcRetList args || pe.hasProcRet
  | .sendProc r _ args pe => r.hasProcRet || Expr.hasProcRetList args || pe.hasProcRet
  | .caseWhen sub _ bodies => sub.hasProcRet || Expr.hasProcRetList bodies
  | .isA e _ | .raiseC _ e | .raiseV e => e.hasProcRet
  | .rescue b _ hs => b.hasProcRet || Expr.hasProcRetList hs
  | .ensure b e => b.hasProcRet || e.hasProcRet
  | .rescueEx b _ hs e _ => b.hasProcRet || Expr.hasProcRetList hs || e.hasProcRet
  | .retry => false

def Expr.hasProcRetList : List Expr → Bool
  | [] => false
  | e :: es => e.hasProcRet || Expr.hasProcRetList es
end

/-- 呼び出しの結果 `x` で、印 `k` の呼び出しへの proc の `return v`（`retHome k v`）が伝わってきたら値 v で正常に終える。 -/
def catchHomeO (k : Nat) (x : Outcome Value) : Outcome Value :=
  match x with
  | (.error (.retHome j v), s) => if j = k then (.ok v, s) else (.error (.retHome j v), s)
  | x => x

/-- メソッド（か lambda）の本体 `k` を、ローカル変数 `env` で始める。`b`（本体に `return` を含む proc を書いたか）が true なら、
ヒープに呼び出しの印を置いて `homeKey` に入れ、その印への proc の `return` を受け止める。false なら何もしない。 -/
def withHomeO (b : Bool) (env : Env) (st : St) (k : St → Outcome Value) : Outcome Value :=
  match b with
  | false => k { st with env := env }
  | true =>
    catchHomeO st.heap.length
      (k { st with env := (homeKey, .ref homeClass st.heap.length) :: env, heap := st.heap ++ [.home] })

@[simp] theorem withHomeO_false (env : Env) (st : St) (k : St → Outcome Value) :
    withHomeO false env st k = k { st with env := env } := rfl

/-- 番地 `a` の proc（作った時点の環境 `env`）の本体の `return v` を伝える失敗。作った呼び出しの印があれば `retHome`、
なければ（トップレベルで作った proc）`retProc`。 -/
def procRetErr (env : Env) (a : Nat) (v : Value) : Error :=
  match List.lookup homeKey env with
  | some (.ref _ k) => .retHome k v
  | _ => .retProc a v

/-- Spinel モードで意味論の対象外にする、Proc の本体の中で作る proc の `return`。
CRuby では proc を作ったメソッド（か lambda）から戻るが、Spinel は proc と lambda の本体の中で作った proc の `return` を
その proc から戻るだけにする（`reports/` に下書き）。 -/
def nestedProcRetSpinel : Error :=
  .outOfModel "return in a proc made inside a proc or lambda body (Spinel returns only from the inner proc)"

/-- `invokeBlockO` の、可変長引数のないメソッドを呼ぶ部分（可変長引数のあるメソッドを `MethodDef.restDef` にしてから呼ぶ）。 -/
def invokeBlockN (run : MethodDef → St → Outcome Value) (m : MethodDef) (vs : List Value) (st : St) : Outcome Value :=
  if m.params.length = vs.length then
    match withHomeO m.body.hasProcRet ((blockMarker, .bool true) :: m.params.zip vs) st (fun s => catchRetO (run m s)) with
    | (.ok v, st2) => (.ok v, { st2 with env := st.env })
    | (.error e, st2) => (.error e, st2)
  else if m.optOk vs.length then
    -- 既定引数
    match withHomeO (m.withDefaults vs.length).body.hasProcRet ((blockMarker, .bool true) :: m.params.zip vs) st
        (fun s => catchRetO (run (m.withDefaults vs.length) s)) with
    | (.ok v, st2) => (.ok v, { st2 with env := st.env })
    | (.error e, st2) => (.error e, st2)
  else
    (.error (arityError m vs), st)

/-- ブロックを渡してメソッド `g` を呼ぶ。本体のローカル変数に `blockMarker` を足し、呼び出しの後は
ローカル変数だけを元に戻す（呼び出し元の変数を積んだ `frames` は、`callBlockO` が戻す）。 -/
def invokeBlockO (mode : IntMode) (ms : Methods) (run : MethodDef → St → Outcome Value) (g : String) (vs : List Value)
    (st : St) : Outcome Value :=
  match ms.find? g with
  | none => (.error (missingMethod mode g), st)
  | some m =>
    match m.rest with
    | some r =>
      -- 可変長引数は `invokeDefO` と同じく新しい配列にまとめる
      if m.params.length ≤ vs.length then
        invokeBlockN run (m.restDef r) (vs.take m.params.length ++ [.ref "Array" st.heap.length])
          { st with heap := st.heap ++ [.arr (vs.drop m.params.length)] }
      else invokeBlockN run (m.restDef r) vs st
    | none =>
      if m.params.length = vs.length then
        match withHomeO m.body.hasProcRet ((blockMarker, .bool true) :: m.params.zip vs) st (fun s => catchRetO (run m s)) with
        | (.ok v, st2) => (.ok v, { st2 with env := st.env })
        | (.error e, st2) => (.error e, st2)
      else if m.optOk vs.length then
        -- 既定引数
        match withHomeO (m.withDefaults vs.length).body.hasProcRet ((blockMarker, .bool true) :: m.params.zip vs) st
            (fun s => catchRetO (run (m.withDefaults vs.length) s)) with
        | (.ok v, st2) => (.ok v, { st2 with env := st.env })
        | (.error e, st2) => (.error e, st2)
      else
        (.error (arityError m vs), st)

/-- Proc を呼ぶときに、呼び出し先として使う名前（`%` は Ruby のメソッド名に入らない）。
`p.call(vs)` は、この名前で `p :: vs` を引数にして呼ぶ。 -/
def procCallName : String := "%call"

/-- Proc を `&p` で渡してメソッド `g` を呼ぶときに、呼び出し先として使う名前。 -/
def procArgName (g : String) : String := g ++ "&proc"

/-- 名前 `f` が `procArgName g` の形で、`g` がメソッド表にあれば、その `g`（`blockTarget?` と同じ作り）。 -/
def procArgTarget? (ms : Methods) (f : String) : Option String :=
  (List.find? (fun (m : MethodDef) => procArgName m.name == f) ms).map (·.name)

/-- lambda の引数の数が合わないときの ArgumentError。 -/
def procArityError (ps : List String) (ws : List Value) : Error :=
  .exc "ArgumentError" s!"wrong number of arguments (given {ws.length}, expected {ps.length})"

/-- 合成・`curry` の Proc（`procComp`・`procCurry`）を呼ぶときの、引数 `i` 番目を入れる変数。`%` を含むので Ruby の変数と重ならない -/
def procArgVar (i : Nat) : String := s!"%a{i}"

/-- 値 `ws` を `procArgVar 0`, `procArgVar 1`, … に入れた環境と、それを読む式の並び。 -/
def procArgEnv (ws : List Value) : Env := (List.range ws.length).map procArgVar |>.zip ws
def procArgExprs (n : Nat) : List Expr := (List.range n).map fun i => .var (procArgVar i)

/-- 合成・`curry` の Proc の本体: 環境 `env` で式 `body`（Proc を `procCallName` で呼ぶ式）を実行し、呼び出しの後は
ローカル変数と `frames` を元に戻す。 -/
def procBodyO (run : MethodDef → St → Outcome Value) (body : Expr) (env : Env) (st : St) : Outcome Value :=
  match run { name := procCallName, params := [], body } { st with env := env } with
  | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
  | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2)

/-- `instance_exec` で Proc を呼ぶときに、引数の先頭に置く印。中身は、本体の中で self になる値（`%` を含むので Ruby のクラスと
重ならない）。 -/
def selfMark (s : Value) : Value := .obj "%self" [(selfKey, s)]

/-- Proc の環境の self を `s` に替える（作った時点の self と、作りかけのオブジェクトは見えなくなる）。 -/
def rebindSelf (s : Value) (env : Env) : Env :=
  (selfKey, s) :: env.filter (fun kv => kv.1 != selfKey && kv.1 != ctorKey)

/-- 番地 `a` の Proc（`lam`・`ps`・`body`）を、環境 `env` と引数 `ws` で呼ぶ。`invokeProcO` の本体。 -/
def procApplyO (mode : IntMode) (run : MethodDef → St → Outcome Value) (a : Nat) (lam : Bool) (ps : List String) (body : Expr)
    (env : Env) (ws : List Value) (st : St) : Outcome Value :=
  if lam && ps.length != ws.length then (.error (procArityError ps ws), st)
  else if body.hasProcRet = true ∧ mode = .spinel then (.error nestedProcRetSpinel, st)
  else
    excO (fun s => { s with env := st.env, frames := st.frames })
      (handleO (withHomeO (lam && body.hasProcRet) (bindParams env ps (if lam then ws else yieldArgs ps ws st.heap)) st
        (fun s => (if lam then catchRetO else retToO (procRetErr env a)) (run { name := procCallName, params := ps, body } s)))
      (fun v s => (.ok v, { s with env := st.env, frames := st.frames }))
      (fun v s => if lam then (.ok v, { s with env := st.env, frames := st.frames }) else (.error (.brkProc a v), s)))

/-- Proc を呼ぶ。`vs` の先頭が Proc。作った時点の環境に引数を束縛して本体を実行し、呼び出しの後はローカル変数と
`frames` を元に戻す（とらえた変数の書き換えはセルに残る）。
- proc: 引数の数が合わなければ足りない分は nil、多い分は捨てる。配列1つで引数が2つ以上なら分解する（`yieldArgs`）
- lambda: 引数の数が合わなければ ArgumentError
- 本体の `next v` は Proc の値を v にする。`break v` は lambda なら値 v で戻り、proc なら意味論の対象外
- 本体の `return v`は lambda なら値 v で戻る。proc なら、作った呼び出しの印があれば `retHome`、なければ `retProc`
  にして伝える（`procRetErr`）
- 本体が、`return` を含む proc を書いた lambda なら、呼び出しの印を置く（`withHomeO`）。Spinel モードでは、
  本体が `return` を含む proc を書いた Proc の呼び出しを意味論の対象外にする（`nestedProcRetSpinel`） -/
def invokeProcO (mode : IntMode) (run : MethodDef → St → Outcome Value) (vs : List Value) (st : St) : Outcome Value :=
  match vs with
  | .ref _ a :: ws =>
    match st.heap[a]? with
    | some (.proc lam ps body env) =>
      procApplyO mode run a lam ps body env ws st
    -- `f << g`・`f >> g`: 先の Proc `p` を引数のまま呼び、その値で後の Proc `q` を呼ぶ（CRuby の proc.c の compose）
    | some (.procComp _ p q) =>
      procBodyO run (.call procCallName [.var "%q", .call procCallName (.var "%p" :: procArgExprs ws.length)])
        ([("%p", p), ("%q", q)] ++ procArgEnv ws) st
    -- `curry`: 集めた引数が `n` 個に届かなければ、集めた引数を足した Proc を作る（CRuby の proc.c の curry）
    | some (.procCurry lam n p got) =>
      if ((got ++ ws).length : Int) < n then allocO "Proc" (.procCurry lam n p (got ++ ws)) st
      else procBodyO run (.call procCallName (.var "%p" :: procArgExprs (got ++ ws).length)) (("%p", p) :: procArgEnv (got ++ ws)) st
    | _ => (.error danglingError, st)
  -- `instance_exec`・`instance_eval`: 環境の self を替えて、同じように呼ぶ（docs/decisions/2026-12-24-instance-exec.md）
  | .obj _ [(_, slf)] :: .ref _ a :: ws =>
    match st.heap[a]? with
    | some (.proc lam ps body env0) =>
      procApplyO mode run a lam ps body (rebindSelf slf env0) ws st
    | some (.procComp ..) | some (.procCurry ..) => (.error (.outOfModel "instance_exec with a composed or curried Proc"), st)
    | _ => (.error danglingError, st)
  | _ => (.error danglingError, st)

/-- `&p` で渡すものとして意味論が扱う値: Proc か nil（`f(&nil)` はブロックなし）。 -/
def procArgOk : Value → Bool
  | .ref "Proc" _ => true
  | .nil => true
  | _ => false

/-- `invokeProcArgO` の、可変長引数のないメソッドを呼ぶ部分。`&b` の `b` に `pv` を入れる。 -/
def invokeProcArgN (run : MethodDef → St → Outcome Value) (m : MethodDef) (b : String) (pv : Value) (ws : List Value) (st : St) :
    Outcome Value :=
  if m.params.length = ws.length then
    match withHomeO m.body.hasProcRet ((b, pv) :: m.params.zip ws) st (fun s => catchRetO (run m s)) with
    | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
    | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2)
  else if m.optOk ws.length then
    -- 既定引数
    match withHomeO (m.withDefaults ws.length).body.hasProcRet ((b, pv) :: m.params.zip ws) st
        (fun s => catchRetO (run (m.withDefaults ws.length) s)) with
    | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
    | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2)
  else (.error (arityError m ws), st)

/-- Proc を `&blk` の引数に渡してメソッド `g` を呼ぶ。`vs` の先頭が渡すもの。`g` が `&blk` を受け取らないメソッド
（`yield` で呼ぶメソッド）なら意味論の対象外。 -/
def invokeProcArgO (mode : IntMode) (ms : Methods) (run : MethodDef → St → Outcome Value) (g : String) (vs : List Value)
    (st : St) : Outcome Value :=
  match ms.find? g, vs with
  | some m, pv :: ws =>
    match m.rest with
    | some r =>
      match m.blockParam with
      | some b =>
        if procArgOk pv then
          if m.params.length ≤ ws.length then
            invokeProcArgN run (m.restDef r) b pv (ws.take m.params.length ++ [.ref "Array" st.heap.length])
              { st with heap := st.heap ++ [.arr (ws.drop m.params.length)] }
          else invokeProcArgN run (m.restDef r) b pv ws st
        else (.error (.outOfModel "passing a non-Proc value with &"), st)
      | none => (.error (.outOfModel "passing a Proc with & to a method without a &block parameter"), st)
    | none =>
      match m.blockParam with
      | some b =>
        if procArgOk pv then
          if m.params.length = ws.length then
            match withHomeO m.body.hasProcRet ((b, pv) :: m.params.zip ws) st (fun s => catchRetO (run m s)) with
            | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
            | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2)
          else if m.optOk ws.length then
            -- 既定引数
            match withHomeO (m.withDefaults ws.length).body.hasProcRet ((b, pv) :: m.params.zip ws) st
                (fun s => catchRetO (run (m.withDefaults ws.length) s)) with
            | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
            | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2)
          else (.error (arityError m ws), st)
        else (.error (.outOfModel "passing a non-Proc value with &"), st)
      | none => (.error (.outOfModel "passing a Proc with & to a method without a &block parameter"), st)
  | none, _ => (.error (missingMethod mode g), st)
  | some _, [] => (.error danglingError, st)

/-- 式が `&blk` を受け取るメソッドに書いたブロック（`harness/ast.rb` が lambda でない `procLit` にして渡す）か。
`f(&proc { ... })` と書いた形は `harness/ast.rb` が読まないので、`&` の後ろの lambda でない `procLit` はいつもこれ。 -/
def Expr.isBlockLit : Expr → Bool
  | .procLit false _ _ _ => true
  | _ => false

/-- `&blk` を受け取るメソッドにブロックを書いた呼び出し（`lit`）の結果 `x` で、そのブロック（番地 `a` の Proc。`pv`）の
`break v` が伝わってきたら値 v で終え、`return v` が伝わってきたら、呼び出しを書いたメソッドの `return v` にする（
docs/decisions/2026-12-01-block-return.md）。`st` は呼び出す直前の状態（`break` のときはローカル変数と `frames` をそこに戻す）。 -/
def homeO (lit : Bool) (pv : Value) (st : St) (x : Outcome Value) : Outcome Value :=
  match lit with
  | false => x
  | true =>
    match pv with
    | .ref _ a =>
      match x with
      | (.error (.brkProc b v), s) =>
        if b = a then (.ok v, { s with env := st.env, frames := st.frames }) else (.error (.brkProc b v), s)
      | (.error (.retProc b v), s) => if b = a then (.error (.ret v), s) else (.error (.retProc b v), s)
      | x => x
    | _ => x

@[simp] theorem homeO_false (pv : Value) (st : St) (x : Outcome Value) : homeO false pv st x = x := rfl

/-! ## Comparable・Enumerable の本体（定義。組み込みのクラスにも使うため、invokeO より前に移した） -/


/-- Comparable を include したクラスの印。メソッド表に `C#%comparable` を置く（`%` を含むので Ruby からは呼べない）。 -/
def cmpMarker (c : String) : String := methodKey c "%comparable"

/-- Enumerable を include したクラスの印。継承させないため。 -/
def enumMarker (c : String) : String := methodKey c "%enumerable"

/-- 意味論の対象外にする式。`self.%oom` を呼ぶ（Ruby のメソッド名にならないので定義はなく、
ヒープのオブジェクトの中では `missingMethod` が意味論の対象外にする）。`what` は説明のためだけの名前。 -/
def outOfModelE (what : String) : Expr := .send .self ("%oom:" ++ what) []

/-! ### Comparable（docs/decisions/2026-12-02-module-comparable.md）

`include Comparable` を書いたクラス `C` には、CRuby の compar.c と同じ手順のメソッドを `C#<` などの名前で写す。
`<=>` の結果 `c` は `%c` に入れ、nil なら ArgumentError（`rb_cmperr`）、そうでなければ `rb_cmpint` で符号にして比べる。 -/

/-- Comparable のメソッドの中で `<=>` の結果を入れる変数と、引数の名前（Ruby のローカル変数の名前にならない）。 -/
def cmpVar : String := "%c"
def cmpA : String := "%a"
def cmpB : String := "%b"

/-- `rb_cmpint(c)`: Integer ならそのまま、そうでなければ `c > 0` なら 1、`c < 0` なら -1、どちらでもなければ 0
（`c > 0`・`c < 0` は c のメソッドの呼び出し）。 -/
def cmpIntE (c : Expr) : Expr :=
  .ite (.isA c "Integer") c (.ite (.opCall .gt c (.int 0)) (.int 1) (.ite (.opCall .lt c (.int 0)) (.int (-1)) (.int 0)))

/-- 値 `e` のクラスの名前（`rb_cmperr` のメッセージ用）。組み込みのクラスと、Comparable を include したクラス `own` の名前だけを作り、
ほかのクラスのオブジェクトは意味論の対象外。 -/
def cmpClassE (own : String) (e : Expr) : Expr :=
  (["Integer", "Float", "String", "Symbol", "NilClass", "TrueClass", "FalseClass", "Array", "Hash", "Range", "Proc", own]).foldr
    (fun k r => .ite (.isA e k) (.str k) r) (outOfModelE "comparison failure with an object of another class")

/-- `rb_cmperr` の相手の書き方: 即値（fixnum の範囲の Integer・Symbol・nil・true・false）と Float は `inspect`、ほかはクラスの名前。 -/
def cmpReprE (own : String) (e : Expr) : Expr :=
  .ite (.isA e "Integer")
    (.ite (.andOp (.binop .ge e (.int (-(2 ^ 62)))) (.binop .lt e (.int (2 ^ 62)))) (.send e "inspect" []) (.str "Integer"))
    (.ite (.orOp (.isA e "Float") (.orOp (.isA e "Symbol") (.orOp (.isA e "NilClass") (.orOp (.isA e "TrueClass") (.isA e "FalseClass")))))
      (.send e "inspect" []) (cmpClassE own e))

/-- `x <=> y` を `%c` に入れ、nil なら ArgumentError「comparison of X with Y failed」（X は `xcls`）、そうでなければ `k`。 -/
def cmpChkE (own : String) (x y xcls : Expr) (k : Expr) : Expr :=
  .seq (.assign cmpVar (.send x "<=>" [y]))
    (.ite (.isA (.var cmpVar) "NilClass")
      (.raiseC "ArgumentError" (.interp [.str "comparison of ", xcls, .str " with ", cmpReprE own y, .str " failed"])) k)

/-- `self <=> %a` の符号と 0 を `op` で比べる Comparable の演算子（`<`・`<=`・`>`・`>=`）。 -/
def cmpOpMethod (c : String) (f : String) (op : BinOp) : MethodDef :=
  { name := methodKey c f, params := [selfKey, cmpA],
    body := cmpChkE c .self (.var cmpA) (.str c) (.binop op (cmpIntE (.var cmpVar)) (.int 0)) }

/-- `clamp` の上側（`%b` が nil でなければ `self <=> %b` が正なら `%b`）。 -/
def clampHiE (c : String) : Expr :=
  .ite (.notOp (.isA (.var cmpB) "NilClass"))
    (cmpChkE c .self (.var cmpB) (.str c) (.ite (.binop .gt (cmpIntE (.var cmpVar)) (.int 0)) (.var cmpB) .self)) .self

/-- Comparable#==。 -/
def cmpEqMethod (c : String) : MethodDef :=
  { name := methodKey c "==", params := [selfKey, cmpA],
    body := .seq (.assign cmpVar (.send .self "<=>" [.var cmpA]))
      (.ite (.isA (.var cmpVar) "NilClass") (.bool false) (.binop .eq (cmpIntE (.var cmpVar)) (.int 0))) }

/-- Comparable#between?。 -/
def cmpBetweenMethod (c : String) : MethodDef :=
  { name := methodKey c "between?", params := [selfKey, cmpA, cmpB],
    body := cmpChkE c .self (.var cmpA) (.str c)
      (.ite (.binop .lt (cmpIntE (.var cmpVar)) (.int 0)) (.bool false)
        (cmpChkE c .self (.var cmpB) (.str c) (.notOp (.binop .gt (cmpIntE (.var cmpVar)) (.int 0))))) }

/-- Comparable#clamp。 -/
def cmpClampMethod (c : String) : MethodDef :=
  { name := methodKey c "clamp", params := [selfKey, cmpA, cmpB],
    defaults := [outOfModelE "Comparable#clamp with a Range"],
    body := .seq
      (.ite (.andOp (.notOp (.isA (.var cmpA) "NilClass")) (.notOp (.isA (.var cmpB) "NilClass")))
        (cmpChkE c (.var cmpA) (.var cmpB) (cmpClassE c (.var cmpA))
          (.ite (.binop .gt (cmpIntE (.var cmpVar)) (.int 0))
            (.raiseC "ArgumentError" (.str "min argument must be less than or equal to max argument")) .nil))
        .nil)
      (.ite (.notOp (.isA (.var cmpA) "NilClass"))
        (cmpChkE c .self (.var cmpA) (.str c)
          (.ite (.binop .eq (cmpIntE (.var cmpVar)) (.int 0)) .self
            (.ite (.binop .lt (cmpIntE (.var cmpVar)) (.int 0)) (.var cmpA) (clampHiE c))))
        (clampHiE c)) }

/-- Comparable を include したクラス `c` に写すメソッド:
- `<`・`<=`・`>`・`>=`: `self <=> o` が nil なら ArgumentError、そうでなければ符号を 0 と比べる（`cmp_lt` など）
- `==`: `self <=> o` が nil なら false、そうでなければ符号が 0 か（`cmp_equal`。同じオブジェクトなら `binopD` が先に true にする）
- `!=`: `!(self == o)`（BasicObject#!=）
- `between?(min, max)`: `self <=> min` の符号が負なら false、`self <=> max` の符号が正なら false、そうでなければ true（`cmp_between`）
- `clamp(min, max)`: 両方 nil でなく `min <=> max` の符号が正なら ArgumentError。min が nil でなく `self <=> min` が 0 なら self、
  負なら min。max が nil でなく `self <=> max` が正なら max。そうでなければ self（`cmp_clamp`）。引数1つ（Range）は意味論の対象外
- 印 `C#%comparable`（継承させないため） -/
def comparableMethods (c : String) : Methods :=
  [cmpOpMethod c "<" .lt, cmpOpMethod c "<=" .le, cmpOpMethod c ">" .gt, cmpOpMethod c ">=" .ge,
   cmpEqMethod c,
   { name := methodKey c "!=", params := [selfKey, cmpA], body := .notOp (.opCall .eq .self (.var cmpA)) },
   cmpBetweenMethod c, cmpClampMethod c,
   { name := cmpMarker c, params := [], body := .nil }]

/-! ### Enumerable（docs/decisions/2026-12-02-enumerable.md）

`include Enumerable` を書いたクラス `C`（`each` を定義する）には、CRuby の enum.c と同じ手順のメソッドを `C#map` などの名前で、
意味論の式（`Expr`）の本体で写す。どれも `self.each { |%x| ... }` で要素を1つずつ受け取り、ユーザーのブロックは `yield` で呼ぶ。
`break` で `each` を途中で止めるもの（`find`・`first`・`include?` など）は、CRuby の `rb_iter_break` と同じく `each` の呼び出しを終える。
`each` が `yield` に2つ以上の値を渡すクラスは扱わない（CRuby は値を配列にまとめるかどうかをメソッドごとに変えるため。`ClassDef.enumerableOk`）。 -/

/-- Enumerable のメソッドの中で使う変数の名前（Ruby のローカル変数の名前にならない）。 -/
def enumX : String := "%x"
def enumR : String := "%r"
def enumS : String := "%s"
def enumI : String := "%i"
def enumF : String := "%f"
def enumY : String := "%y"
/-- 省略できる引数を省略したときに true を入れる変数（既定値の式が代入する）。 -/
def enumU : String := "%u"
def enumV : String := "%v"

/-- `self.each { |%x| body }`。 -/
def enumEachE (body : Expr) : Expr := .sendBlock .self "each" [] [enumX] [enumX, enumY, cmpVar] body

/-- `r << e`。 -/
def enumPushE (r : String) (e : Expr) : Expr := .send (.var r) "<<" [e]

/-- ブロックがなければ（CRuby は Enumerator を返す）意味論の対象外。 -/
def enumNeedBlockE (f : String) (e : Expr) : Expr :=
  .ite .blockGiven e (outOfModelE s!"Enumerable#{f} without a block (an Enumerator)")

/-- 省略できる引数の既定値の式: 省略したら `%u`（2つ目は `%v`）に true を入れる。 -/
def enumOptU : Expr := .seq (.assign enumU (.bool true)) .nil
def enumOptV : Expr := .seq (.assign enumV (.bool true)) .nil

/-- 要素 `%x` を集めた新しい配列（`enum_to_a`）。 -/
def enumToAE : Expr :=
  .seq (.assign enumR (.arr [])) (.seq (enumEachE (enumPushE enumR (.var enumX))) (.var enumR))

/-- 要素ごとの条件: ブロックがあれば `yield(%x)`、なければ `%x`（`any?`・`all?`・`none?`）。 -/
def enumCondE : Expr := .ite .blockGiven (.yield [.var enumX]) (.var enumX)

/-- `%r = init; each { |%x| if cond then upd end }; %r` の形。 -/
def enumFoldE (init : Expr) (body : Expr) : Expr :=
  .seq (.assign enumR init) (.seq (enumEachE body) (.var enumR))

/-- `first(n)`・`take(n)`（`enum_take`）: n は Integer だけを扱う。負なら ArgumentError、0 なら `each` を呼ばずに空の配列、
そうでなければ n 個集めたところで `each` を止める。 -/
def enumTakeE (n : Expr) : Expr :=
  .ite (.notOp (.isA n "Integer")) (outOfModelE "Enumerable#first or #take with a non-Integer count")
    (.ite (.binop .lt n (.int 0)) (.raiseC "ArgumentError" (.str "attempt to take negative size"))
      (.ite (.binop .eq n (.int 0)) (.arr [])
        (enumFoldE (.arr []) (.seq (enumPushE enumR (.var enumX))
          (.ite (.binop .eq (.send (.var enumR) "length" []) n) (.brk .nil) .nil)))))

/-- `min`・`max`（`min_i`・`max_i`）: 最初の要素を `%r` に入れ、次からは `%x <=> %r` の符号が `op`（`<` なら負、`>` なら正）なら
入れ替える。`<=>` が nil なら ArgumentError（`rb_cmperr(%x, %r)`）。空なら nil。 -/
def enumMinMaxE (c : String) (op : BinOp) : Expr :=
  .seq (.assign enumF (.bool true)) (enumFoldE .nil
    (.ite (.var enumF) (.seq (.assign enumF (.bool false)) (.assign enumR (.var enumX)))
      (cmpChkE c (.var enumX) (.var enumR) (cmpClassE c (.var enumX))
        (.ite (.binop op (cmpIntE (.var cmpVar)) (.int 0)) (.assign enumR (.var enumX)) .nil))))

/-- `sum`（`enum_sum`）: `%r` に初期値 `%a` を入れ、要素（ブロックがあればその値）を `+` で足す。Float が絡む足し算は、CRuby が
Kahan-Babuska の加算に切り替えるので意味論の対象外（`%r` が Float か、`%r` が Integer で要素が Float のとき）。 -/
def enumSumE : Expr :=
  enumFoldE (.var cmpA)
    (.seq (.assign enumY (.ite .blockGiven (.yield [.var enumX]) (.var enumX)))
      (.ite (.orOp (.isA (.var enumR) "Float") (.andOp (.isA (.var enumY) "Float") (.isA (.var enumR) "Integer")))
        (outOfModelE "Enumerable#sum with a Float (Kahan-Babuska summation)")
        (.assign enumR (.binop .add (.var enumR) (.var enumY)))))

/-- `inject`・`reduce`（`inject_i`）: 初期値がなければ最初の要素を `%r` に入れ、次からは `%r = yield(%r, %x)`。
`inject(:+)` などの Symbol の形（ブロックなし）と、引数2つは意味論の対象外。 -/
def enumInjectE : Expr :=
  .ite (.notOp (.var enumV)) (outOfModelE "Enumerable#inject with an initial value and a Symbol")
    (enumNeedBlockE "inject"
      (.ite (.var enumU)
        (.seq (.assign enumF (.bool true)) (enumFoldE .nil
          (.ite (.var enumF) (.seq (.assign enumF (.bool false)) (.assign enumR (.var enumX)))
            (.assign enumR (.yield [.var enumR, .var enumX])))))
        (enumFoldE (.var cmpA) (.assign enumR (.yield [.var enumR, .var enumX])))))

/-- `find_index` の本体（Array#index と共有するために名前をつけた。中身は前のまま）。 -/
def enumFindIndexE : Expr :=
  .seq (.assign enumI (.int 0)) (.ite (.var enumU)
     (enumNeedBlockE "find_index" (enumFoldE .nil
       (.ite (.yield [.var enumX]) (.seq (.assign enumR (.var enumI)) (.brk .nil)) (.assign enumI (.binop .add (.var enumI) (.int 1))))))
     (.ite .blockGiven (outOfModelE "Enumerable#find_index with both a value and a block") (enumFoldE .nil
       (.ite (.opCall .eq (.var enumX) (.var cmpA)) (.seq (.assign enumR (.var enumI)) (.brk .nil))
         (.assign enumI (.binop .add (.var enumI) (.int 1)))))))

/-- `uniq` の本体（Array#uniq と共有するために名前をつけた。中身は前のまま）: ブロックの値（なければ要素）を Hash の
キーにして、はじめて出たものだけを集める。 -/
def enumUniqE : Expr :=
  .seq (.assign enumS (.hash [.nil])) (enumFoldE (.arr [])
     (.seq (.assign enumY (.ite .blockGiven (.yield [.var enumX]) (.var enumX)))
       (.ite (.send (.var enumS) "key?" [.var enumY]) .nil
         (.seq (.send (.var enumS) "[]=" [.var enumY, .bool true]) (enumPushE enumR (.var enumX))))))

/-- Hash#uniq。ブロックつきは Enumerable#uniq と同じ本体。ブロックなしは組の配列 `[k, v]` をキーにする（CRuby の
`enum_uniq` の `uniq_iter`）が、Hash のキーは `eql?` でどれも違うので、組の配列もどれも `eql?` で違い、結果は `to_a` と同じ
（組の新しい配列を順に並べる）。組の配列をキーにする Hash は意味論にないので、その結果を直接作る。 -/
def hashUniqE : Expr := .ite .blockGiven enumUniqE enumToAE

/-- Enumerable のメソッドの本体（名前ごと）。引数は `%a`・`%b`、省略できる引数は `enumOptU`・`enumOptV` を既定値にする。 -/
def enumMethod (c : String) (f : String) (ps : List String) (ds : List Expr) (body : Expr) : MethodDef :=
  { name := methodKey c f, params := selfKey :: ps, defaults := ds, body := body }

/-- `sum`・`count`・`min`・`max` のメソッド（仕様の補題 `EnumerableLemmas.lean` が名前で指す）。 -/
def enumSumM (c : String) : MethodDef := enumMethod c "sum" [cmpA] [.int 0] enumSumE
def enumCountM (c : String) : MethodDef :=
  enumMethod c "count" [cmpA] [enumOptU] (.ite (.var enumU)
     (enumFoldE (.int 0) (.ite (.ite .blockGiven (.yield [.var enumX]) (.bool true)) (.assign enumR (.binop .add (.var enumR) (.int 1))) .nil))
     (.ite .blockGiven (outOfModelE "Enumerable#count with both a value and a block")
       (enumFoldE (.int 0) (.ite (.opCall .eq (.var enumX) (.var cmpA)) (.assign enumR (.binop .add (.var enumR) (.int 1))) .nil))))
/-- ブロックつきの `min`・`max`（`min_ii`・`max_ii`。docs/decisions/2026-12-15-enumerator-lazy-two.md）: 最初の要素を `%r` に入れ、
次からは `yield(%x, %r)` の符号が `op` なら入れ替える。ブロックの値が nil なら ArgumentError（`rb_cmpint` の `rb_cmperr`）。
n つきは、要素を集めた配列（`toA` が `%r` に入れる）をブロックで比べる Array#sort で並べた先頭（`max` は末尾から）n 個
（`rb_nmin_run` は比べる順が違うが、`sortBlockO` はブロックが副作用を持たず全前順序で、等しい組が同じ値のときだけ扱う）。 -/
def enumMinMaxBlkE (c f : String) (op : BinOp) (toA : Expr) : Expr :=
  .ite (.var enumU)
    (.seq (.assign enumF (.bool true)) (enumFoldE .nil
      (.ite (.var enumF) (.seq (.assign enumF (.bool false)) (.assign enumR (.var enumX)))
        (.seq (.assign cmpVar (.yield [.var enumX, .var enumR]))
          (.ite (.isA (.var cmpVar) "NilClass")
            (.raiseC "ArgumentError" (.interp [.str "comparison of ", cmpClassE c (.var enumX), .str " with ",
              cmpReprE c (.var enumR), .str " failed"]))
            (.ite (.binop op (cmpIntE (.var cmpVar)) (.int 0)) (.assign enumR (.var enumX)) .nil))))))
    (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE s!"{c}#{f} with a non-Integer count and a block")
      (.ite (.binop .lt (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.interp [.str "negative size (", .send (.var cmpA) "inspect" [], .str ")"]))
        (.seq toA (.seq (.assign enumR (.sendBlock (.var enumR) "sort" [] [enumX, enumY] [enumX, enumY, cmpVar] (.yield [.var enumX, .var enumY])))
          (.send (if f == "max" then .send (.var enumR) "reverse" [] else .var enumR) "take" [.var cmpA])))))

def enumMinM (c : String) : MethodDef :=
  enumMethod c "min" [cmpA] [enumOptU] (.ite (.andOp (.var enumU) (.notOp .blockGiven)) (enumMinMaxE c .lt)
     (.ite (.andOp (.notOp (.var enumU)) (.notOp .blockGiven)) (.send enumToAE "min" [.var cmpA])
       (enumMinMaxBlkE c "min" .lt enumToAE)))
def enumMaxM (c : String) : MethodDef :=
  enumMethod c "max" [cmpA] [enumOptU] (.ite (.andOp (.var enumU) (.notOp .blockGiven)) (enumMinMaxE c .gt)
     (.ite (.andOp (.notOp (.var enumU)) (.notOp .blockGiven)) (.send enumToAE "max" [.var cmpA])
       (enumMinMaxBlkE c "max" .gt enumToAE)))

/-- `find`・`detect`: ブロックが真になった最初の要素で `each` を止める（名前をつけた。仕様の補題 `enum_find_call` が指す）。 -/
def enumFindM (c f : String) : MethodDef :=
  enumMethod c f [cmpA] [enumOptU] (.ite (.var enumU)
    (enumNeedBlockE f (enumFoldE .nil (.ite (.yield [.var enumX]) (.seq (.assign enumR (.var enumX)) (.brk .nil)) .nil)))
    -- 見つからなければ、nil でない引数の `call` の値（`enum_find` の `rb_funcallv(if_none, id_call, 0, 0)`）
    (enumNeedBlockE f (.seq (.assign enumF (.bool false)) (.seq (.assign enumR .nil)
      (.seq (enumEachE (.ite (.yield [.var enumX])
        (.seq (.assign enumF (.bool true)) (.seq (.assign enumR (.var enumX)) (.brk .nil))) .nil))
        (.ite (.orOp (.var enumF) (.isA (.var cmpA) "NilClass")) (.var enumR) (.send (.var cmpA) "call" [])))))))

/-- `first`（名前をつけた。仕様の補題 `enum_first_call` が指す）: 引数がなければ最初の要素で `each` を止める。 -/
def enumFirstM (c f : String) : MethodDef :=
  enumMethod c f [cmpA] [enumOptU] (.ite (.var enumU)
    (enumFoldE .nil (.seq (.assign enumR (.var enumX)) (.brk .nil))) (enumTakeE (.var cmpA)))

/-- パターン `%a` を `===` で当てるブロックをつけて、自分の `f` を呼び直す（`all?(pat)` は `all? { |x| pat === x }` と同じ順に
`===` を呼ぶ。`ENUMFUNC` の `*_eqq`）。CRuby はパターンとブロックの両方があればブロックを使わない（警告を出す）。
レシーバは `self` の入ったローカル変数で書く（`Expr.eachTo`・`Expr.assocEach` が `self.each` の形だけを書き換えるので、
名前 `f` を決めなくても書き換えの対象でないとわかるように）。 -/
def enumPatCallE (f : String) : Expr :=
  .sendBlock (.var selfKey) f [] [enumX] [enumX] (.send (.var cmpA) "===" [.var enumX])

/-- `any?`・`all?`・`none?` の形（名前をつけた）: パターンの引数は `enumPatCallE`（docs/decisions/2026-12-12-range-methods.md）。 -/
def enumPredM (c f : String) (pre body : Expr) : MethodDef :=
  enumMethod c f [cmpA] [enumOptU] (.ite (.var enumU) (enumFoldE pre body) (enumPatCallE f))

/-- `include?`・`member?`（名前をつけた。仕様の補題 `enum_include_call` が指す）: `%x == obj` が真になったら止める。 -/
def enumIncludeM (c f : String) : MethodDef :=
  enumMethod c f [cmpA] []
    (enumFoldE (.bool false) (.ite (.opCall .eq (.var enumX) (.var cmpA)) (.seq (.assign enumR (.bool true)) (.brk .nil)) .nil))

/-- `any?`（名前をつけた。仕様の補題 `enum_any_call` が指す）: 条件が真になったところで `each` を止めて true。 -/
def enumAnyM (c : String) : MethodDef :=
  enumPredM c "any?" (.bool false) (.ite enumCondE (.seq (.assign enumR (.bool true)) (.brk .nil)) .nil)

/-- `include Enumerable` したクラスと Struct に写す、残りの Enumerable のメソッド（docs/decisions/2026-12-13-struct-enumerable.md）:
- `compact`: nil でない要素を集めた新しい配列（`enum_compact`）
- `drop(n)`: n は Integer だけを扱う。負なら ArgumentError、そうでなければ先頭の n 個を飛ばして集める（`enum_drop`）
- `each_entry`: 要素ごとに `yield(%x)` を呼び、self を返す（`each` が値を1つずつ渡すクラスでは `each` と同じ順。ブロックなしは対象外）
- `one?`: 条件が真の要素がちょうど1つか。2つ目が見つかったら `each` を止めて false（`one_i`）。パターンの引数は `enumPatCallE` -/
def enumCompactM (c : String) : MethodDef :=
  enumMethod c "compact" [] [] (enumFoldE (.arr []) (.ite (.isA (.var enumX) "NilClass") .nil (enumPushE enumR (.var enumX))))

def enumExtraMethods (c : String) : Methods :=
  [enumCompactM c,
   enumMethod c "drop" [cmpA] []
     (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "Enumerable#drop with a non-Integer count")
       (.ite (.binop .lt (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.str "attempt to drop negative size"))
         (.seq (.assign enumI (.int 0)) (enumFoldE (.arr [])
           (.ite (.binop .lt (.var enumI) (.var cmpA)) (.assign enumI (.binop .add (.var enumI) (.int 1)))
             (enumPushE enumR (.var enumX))))))),
   enumMethod c "each_entry" [] [] (enumNeedBlockE "each_entry" (.seq (enumEachE (.yield [.var enumX])) .self)),
   enumPredM c "one?" (.seq (.assign enumF (.bool false)) (.bool false))
     (.ite enumCondE
       (.ite (.var enumF) (.seq (.assign enumR (.bool false)) (.brk .nil)) (.seq (.assign enumF (.bool true)) (.assign enumR (.bool true))))
       .nil)]

/-- `drop_while` の本体（CRuby 4.0.4 の enum.c の `drop_while_i`）: 印 `%f` が立つまではブロックを呼び、値が truthy で
なければ印を立てる。印が立っていれば要素を集める（印が立ったあとはブロックを呼ばない）。 -/
def enumDropWhileBody : Expr :=
  enumNeedBlockE "drop_while" (.seq (.assign enumF (.bool false)) (enumFoldE (.arr [])
    (.ite (.var enumF) (enumPushE enumR (.var enumX))
      (.ite (.yield [.var enumX]) .nil (.seq (.assign enumF (.bool true)) (enumPushE enumR (.var enumX)))))))

/-- ブロックつきの `sort`（CRuby 4.0.4 の `enum_sort`: `rb_ary_sort_bang(enum_to_a(...))` に同じブロックを渡す）: 要素を集めた新しい
配列 `%r` を、ブロックで比べる Array#sort で並べる（docs/decisions/2026-12-14-builtin-enum-rest.md）。集める式を `seq` の先頭に置くので、
`Expr.eachTo`・`Expr.assocEach` が中の `each` を書き換える。 -/
def enumSortBlkE : Expr :=
  .seq enumToAE (.sendBlock (.var enumR) "sort" [] [enumX, enumY] [enumX, enumY] (.yield [.var enumX, .var enumY]))

/-- Enumerable を include したクラス `c` に写すメソッド（docs/decisions/2026-12-02-enumerable.md）:
- `to_a`・`entries`: 要素を集めた新しい配列。`sort`: その配列の `sort`（`enum_sort`。ブロックつきは意味論の対象外）
- `map`・`collect`: `yield(%x)` の値を集める。`select`・`filter`・`find_all`・`reject`・`filter_map`・`partition`・`take_while`
- `find`・`detect`（`ifnone` は意味論の対象外）・`find_index`（ブロックか値）: 見つけたら `each` を止める
- `include?`・`member?`: `%x == obj` が真になったら止める（`rb_equal`）。`count`: 全部・ブロックが真・`%x == obj` の数
- `sum`（Float が絡むものは意味論の対象外）・`min`・`max`（引数とブロックは意味論の対象外）・`inject`・`reduce`
- `sort`: ブロックなしは `to_a.sort`、ブロックつきは `enumSortBlkE`
- `each_with_index`（`yield(%x, i)`、self を返す）・`each_with_object(memo)`（`yield(%x, memo)`、memo を返す）
- `first`・`first(n)`・`take(n)`、`any?`・`all?`・`none?`（パターンの引数は意味論の対象外）
- 印 `C#%enumerable`
ブロックが要るメソッドをブロックなしで呼ぶと（CRuby は Enumerator を返す）意味論の対象外。 -/
def enumerableMethods (c : String) : Methods :=
  let toA := fun f => enumMethod c f [] [] enumToAE
  let mapM := fun f => enumMethod c f [] [] (enumNeedBlockE f (enumFoldE (.arr []) (enumPushE enumR (.yield [.var enumX]))))
  let selM := fun f => enumMethod c f [] [] (enumNeedBlockE f
    (enumFoldE (.arr []) (.ite (.yield [.var enumX]) (enumPushE enumR (.var enumX)) .nil)))
  let findM := fun f => enumFindM c f
  let inclM := fun f => enumIncludeM c f
  let injM := fun f => enumMethod c f [cmpA, cmpB] [enumOptU, enumOptV] enumInjectE
  let firstM := fun f => enumFirstM c f
  let predM := fun f (pre : Expr) (body : Expr) => enumPredM c f pre body
  [toA "to_a", toA "entries",
   mapM "map", mapM "collect",
   selM "select", selM "filter", selM "find_all",
   enumMethod c "reject" [] [] (enumNeedBlockE "reject"
     (enumFoldE (.arr []) (.ite (.yield [.var enumX]) .nil (enumPushE enumR (.var enumX))))),
   enumMethod c "filter_map" [] [] (enumNeedBlockE "filter_map"
     (enumFoldE (.arr []) (.seq (.assign enumY (.yield [.var enumX])) (.ite (.var enumY) (enumPushE enumR (.var enumY)) .nil)))),
   enumMethod c "partition" [] [] (enumNeedBlockE "partition"
     (.seq (.assign enumS (.arr [])) (.seq (enumFoldE (.arr [])
       (.ite (.yield [.var enumX]) (enumPushE enumR (.var enumX)) (enumPushE enumS (.var enumX))))
       (.arr [.var enumR, .var enumS])))),
   enumMethod c "take_while" [] [] (enumNeedBlockE "take_while"
     (enumFoldE (.arr []) (.ite (.yield [.var enumX]) (enumPushE enumR (.var enumX)) (.brk .nil)))),
   -- `drop_while`（`drop_while_i`）: ブロックの値が truthy でない要素が来たら印 `%f` を立て、それから後ろは全部集める
   enumMethod c "drop_while" [] [] enumDropWhileBody,
   findM "find", findM "detect",
   enumMethod c "find_index" [cmpA] [enumOptU] enumFindIndexE,
   inclM "include?", inclM "member?",
   enumCountM c, enumSumM c, enumMinM c, enumMaxM c,
   enumMethod c "sort" [] [] (.ite .blockGiven enumSortBlkE (.send enumToAE "sort" [])),
   injM "inject", injM "reduce",
   enumMethod c "each_with_index" [] [] (enumNeedBlockE "each_with_index"
     (.seq (.assign enumI (.int 0)) (.seq (enumEachE (.seq (.yield [.var enumX, .var enumI])
       (.assign enumI (.binop .add (.var enumI) (.int 1))))) .self))),
   enumMethod c "each_with_object" [cmpA] [] (enumNeedBlockE "each_with_object"
     (.seq (enumEachE (.yield [.var enumX, .var cmpA])) (.var cmpA))),
   firstM "first",
   enumMethod c "take" [cmpA] [] (enumTakeE (.var cmpA)),
   enumAnyM c,
   predM "all?" (.bool true) (.ite enumCondE .nil (.seq (.assign enumR (.bool false)) (.brk .nil))),
   predM "none?" (.bool true) (.ite enumCondE (.seq (.assign enumR (.bool false)) (.brk .nil)) .nil),
   { name := enumMarker c, params := [], body := .nil }]

/-! ### 残りの Enumerable（docs/decisions/2026-12-02-enum-more.md）

前と同じく、CRuby 4.0.4 の enum.c と同じ手順を意味論の式で書く。 -/

def enumK : String := "%k"
def enumW : String := "%w"
def enumJ : String := "%j"

/-- `min_by`・`max_by` の本体（`min_by_i`・`max_by_i`）: 最初の要素とそのキー（ブロックの値）を取り、次からはキー `%y` と
いまのキー `%k` の `<=>` の符号が `op`（`<` なら負、`>` なら正）なら入れ替える。`<=>` が nil なら ArgumentError（`rb_cmperr(%y, %k)`）。
空なら nil。 -/
def enumByE (c : String) (op : BinOp) : Expr :=
  .seq (.assign enumF (.bool true)) (enumFoldE .nil
    (.seq (.assign enumY (.yield [.var enumX]))
      (.ite (.var enumF) (.seq (.assign enumF (.bool false)) (.seq (.assign enumK (.var enumY)) (.assign enumR (.var enumX))))
        (cmpChkE c (.var enumY) (.var enumK) (cmpClassE c (.var enumY))
          (.ite (.binop op (cmpIntE (.var cmpVar)) (.int 0)) (.seq (.assign enumK (.var enumY)) (.assign enumR (.var enumX))) .nil)))))

/-- `min_by(n)`・`max_by(n)` の n の検査（CRuby 4.0.4 の `rb_nmin_run` が要素を回す前に調べる順）: Integer でないか大きい
（`NUM2LONG` の丸め・`too big size`、n の4倍の組を入れる場所を先に取るので、大きな n は NoMemoryError になりうる）なら意味論の対象外、負なら ArgumentError `negative size (n)`、0 なら空の配列。そうでなければ `k`。 -/
def enumNminArgE (f : String) (k : Expr) : Expr :=
  .ite (.orOp (.notOp (.isA (.var cmpA) "Integer")) (.binop .ge (.var cmpA) (.int (2 ^ 16))))
    (outOfModelE s!"Enumerable#{f} with a count that is not a small Integer")
    (.ite (.binop .lt (.var cmpA) (.int 0))
      (.raiseC "ArgumentError" (.interp [.str "negative size (", .var cmpA, .str ")"]))
      (.ite (.binop .eq (.var cmpA) (.int 0)) (.arr []) k))

/-- `min_by(n)`・`max_by(n)`（docs/decisions/2026-12-15-enumerator-lazy.md）: 要素を前から回してキー（ブロックの値）を集め、
キーの小さい順（`max_by` は大きい順）に並べた最初の n 個。CRuby の `rb_nmin_run` は途中で `nmin_filter` を挟み、最後に
`ruby_qsort` で並べるので、キーが等しい要素の順は決まらない。キーがどれも違う Integer か、どれも違う String のとき
（`sort_by` と同じ `sortByKeys`）だけ扱い、ほかは意味論の対象外。 -/
def enumByNE (f : String) (max : Bool) : Expr :=
  enumNminArgE f (.seq (.assign enumS (.arr [])) (.seq (.assign enumR (.arr []))
    (.seq (enumEachE (.seq (enumPushE enumS (.yield [.var enumX])) (enumPushE enumR (.var enumX))))
      (.send (if max then .send (.send (.var enumR) sortByName [.var enumS]) "reverse" []
        else .send (.var enumR) sortByName [.var enumS]) "first" [.var cmpA]))))

/-- `min_by`・`max_by`。数の引数（nil でないもの）は `enumByNE`。 -/
def enumByM (c f : String) (op : BinOp) : MethodDef :=
  enumMethod c f [cmpA] [enumOptU] (enumNeedBlockE f
    (.ite (.orOp (.var enumU) (.isA (.var cmpA) "NilClass")) (enumByE c op) (enumByNE f (op == .gt))))

/-- `dst` に、配列 `src` の `start` 番目から後ろの要素を並べた新しい配列を入れる（`%j` で数える）。 -/
def enumCopyE (dst src : String) (start : Int) : Expr :=
  .seq (.assign dst (.arr [])) (.seq (.assign enumJ (.int start))
    (.whileLoop (.binop .lt (.var enumJ) (.send (.var src) "length" []))
      (.seq (enumPushE dst (.send (.var src) "[]" [.var enumJ])) (.assign enumJ (.binop .add (.var enumJ) (.int 1))))))

/-- 配列 `r` の後ろに配列 `y` の要素を足す（`rb_ary_concat`。`%j` で数える）。 -/
def enumConcatE (r y : String) : Expr :=
  .seq (.assign enumJ (.int 0))
    (.whileLoop (.binop .lt (.var enumJ) (.send (.var y) "length" []))
      (.seq (enumPushE r (.send (.var y) "[]" [.var enumJ])) (.assign enumJ (.binop .add (.var enumJ) (.int 1)))))

/-- `each_slice(n)`・`each_cons(n)` の n の検査: Integer でないか、大きすぎる（CRuby の `NUM2LONG` が RangeError にしうる）なら
意味論の対象外。0 以下なら ArgumentError `msg`。 -/
def enumSizeArgE (f msg : String) (k : Expr) : Expr :=
  .ite (.orOp (.notOp (.isA (.var cmpA) "Integer")) (.binop .ge (.var cmpA) (.int (2 ^ 62))))
    (outOfModelE s!"Enumerable#{f} with a size that is not a small Integer")
    (.ite (.binop .le (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.str msg)) k)

/-- `rb_builtin_class_name`（`to_h` のメッセージ用）: nil・true・false はその名前、ほかはクラスの名前。 -/
def builtinClassNameE (own : String) (e : Expr) : Expr :=
  .ite (.isA e "NilClass") (.str "nil") (.ite (.isA e "TrueClass") (.str "true") (.ite (.isA e "FalseClass") (.str "false")
    (cmpClassE own e)))

/-- Hash の `each_slice(n)` の区切りの大きさ（CRuby の `limit_by_enum_size`）: 受け手の `size` が `n` より小さく 0 より大きければ、
区切りの大きさをその数にする。区切りが1つだけのとき、それは Hash を回している最中（`each` の中）に満ちて渡されるので、ブロックが
新しいキーを足すと RuntimeError になる（docs/decisions/2026-12-10-hash-slice-cons-inner-add.md）。ほかの組み込みの受け手
（Array は組み込みの `each_slice` の `sliceCap`、Range は書き換えられない）では見分けがつかないので Hash にだけ使う。 -/
def hashSliceLimitE : Expr :=
  .seq (.assign enumS (.send .self "size" []))
    (.assign cmpA (.ite (.binop .lt (.var enumS) (.var cmpA))
      (.ite (.binop .lt (.int 0) (.var enumS)) (.var enumS) (.var cmpA)) (.var cmpA)))

/-- `size` を定義するクラスの `each_slice(n)`・`each_cons(n)` が呼ぶ `size`（CRuby 4.0.4 の `limit_by_enum_size`・`enum_size_over_p`。
docs/decisions/2026-12-16-struct-regexp-string-rest.md）: `self.size` を `%w` に入れ、それが Fixnum（0 以上 2^62 未満。負の Fixnum は
`FIX2ULONG` で大きな数になる）で n（`%a`）より小さければ `over`、そうでなければ `rest`。 -/
def enumSizeLimitE (over rest : Expr) : Expr :=
  .seq (.assign enumW (.send .self "size" []))
    (.ite (.andOp (.isA (.var enumW) "Integer") (.andOp (.binop .le (.int 0) (.var enumW))
        (.andOp (.binop .lt (.var enumW) (.int (2 ^ 62))) (.binop .lt (.var enumW) (.var cmpA)))))
      over rest)

/-- 足した Enumerable のメソッド（docs/decisions/2026-12-02-enum-more.md）。`sized` はクラスが `size` を定義するか
（CRuby の `each_slice` は `size` が n より小さければ区切りの数を `size` にし、`each_cons` は `size` が n より小さければ回さずに self を返す）:
- `min_by`・`max_by`: キーが最小・最大の最初の要素（`<=>` で比べる。空なら nil）
- `sort_by`: キーの小さい順（キーがどれも違う Integer か、どれも違う String のときだけ。`sortByKeys`）
- `group_by`: キーごとに要素を集めた新しい Hash（キーの順は最初に出た順）。`tally`: 要素ごとの数の新しい Hash（引数の Hash は対象外）
- `uniq`（ブロックがあればその値で比べる）: 最初に出た要素だけを並べた新しい配列（Hash のキーと同じ比べ方）
- `to_h`（ブロックがあればその値）: 要素（2つの要素の配列）を組にした新しい Hash。配列でなければ TypeError、長さが 2 でなければ ArgumentError
- `each_slice(n)`・`each_cons(n)`: n 個ずつ・n 個の窓を新しい配列で渡す。self を返す
- `flat_map`・`collect_concat`: ブロックの値が配列なら要素を、そうでなければその値を足す（spinelean の Ruby のクラスは `to_ary` を定義できない）
- `reverse_each`: 要素を集めた配列を後ろから渡す。self を返す
ブロックが要るメソッドをブロックなしで呼ぶと（CRuby は Enumerator を返す）意味論の対象外。 -/
def enumMoreMethods (c : String) (sized : Bool) : Methods :=
  let flatM := fun f => enumMethod c f [] [] (enumNeedBlockE f (enumFoldE (.arr [])
    (.seq (.assign enumY (.yield [.var enumX]))
      (.ite (.isA (.var enumY) "Array") (enumConcatE enumR enumY) (enumPushE enumR (.var enumY))))))
  [enumByM c "min_by" .lt, enumByM c "max_by" .gt,
   enumMethod c "sort_by" [] [] (enumNeedBlockE "sort_by"
     (.seq (.assign enumS (.arr [])) (.seq (.assign enumR (.arr []))
       (.seq (enumEachE (.seq (enumPushE enumS (.yield [.var enumX])) (enumPushE enumR (.var enumX))))
         (.send (.var enumR) sortByName [.var enumS]))))),
   enumMethod c "group_by" [] [] (enumNeedBlockE "group_by" (enumFoldE (.hash [.nil])
     (.seq (.assign enumY (.yield [.var enumX]))
       (.seq (.assign enumW (.send (.var enumR) "[]" [.var enumY]))
         (.ite (.isA (.var enumW) "Array") (enumPushE enumW (.var enumX))
           (.send (.var enumR) "[]=" [.var enumY, .arr [.var enumX]])))))),
   enumMethod c "tally" [cmpA] [enumOptU] (.ite (.var enumU)
     (enumFoldE (.hash [.nil])
       (.send (.var enumR) "[]=" [.var enumX, .binop .add (.send (.var enumR) "fetch" [.var enumX, .int 0]) (.int 1)]))
     -- `tally(h)` は h に足して h を返す（値は Integer だけ。CRuby の `tally_up`）
     (.ite (.notOp (.isA (.var cmpA) "Hash")) (outOfModelE "Enumerable#tally with an argument that is not a Hash")
       (.seq (enumEachE (.seq (.assign enumW (.send (.var cmpA) "fetch" [.var enumX, .int 0]))
           (.ite (.isA (.var enumW) "Integer") (.send (.var cmpA) "[]=" [.var enumX, .binop .add (.var enumW) (.int 1)])
             (outOfModelE "Enumerable#tally with a Hash whose value is not an Integer"))))
         (.var cmpA)))),
   enumMethod c "uniq" [] [] (if c = "Hash" then hashUniqE else enumUniqE),
   enumMethod c "to_h" [] [] (enumFoldE (.hash [.nil])
     (.seq (.assign enumY (.ite .blockGiven (.yield [.var enumX]) (.var enumX)))
       (.ite (.notOp (.isA (.var enumY) "Array"))
         (.raiseC "TypeError" (.interp [.str "wrong element type ", builtinClassNameE c (.var enumY), .str " (expected array)"]))
         (.ite (.binop .ne (.send (.var enumY) "length" []) (.int 2))
           (.raiseC "ArgumentError"
             (.interp [.str "element has wrong array length (expected 2, was ", .send (.var enumY) "length" [], .str ")"]))
           (.send (.var enumR) "[]=" [.send (.var enumY) "[]" [.int 0], .send (.var enumY) "[]" [.int 1]]))))),
   enumMethod c "each_slice" [cmpA] [] (enumSizeArgE "each_slice" "invalid slice size" (enumNeedBlockE "each_slice"
     (let core : Expr := .seq (.assign enumR (.arr []))
       (.seq (enumEachE (.seq (enumPushE enumR (.var enumX))
           (.ite (.binop .eq (.send (.var enumR) "length" []) (.var cmpA))
             (.seq (.yield [.var enumR]) (.assign enumR (.arr []))) .nil)))
         (.seq (.ite (.binop .gt (.send (.var enumR) "length" []) (.int 0)) (.yield [.var enumR]) .nil) .self))
     if sized then .seq (enumSizeLimitE (.assign cmpA (.var enumW)) .nil) core else
     if c = "Hash" then .seq hashSliceLimitE core else core))),
   enumMethod c "each_cons" [cmpA] [] (enumSizeArgE "each_cons" "invalid size" (enumNeedBlockE "each_cons"
     (let core : Expr := (.seq (.assign enumR (.arr []))
       (.seq (enumEachE
           (.seq (.ite (.binop .eq (.send (.var enumR) "length" []) (.var cmpA))
               (.seq (enumCopyE enumW enumR 1) (.assign enumR (.var enumW))) .nil)
             (.seq (enumPushE enumR (.var enumX))
               (.ite (.binop .eq (.send (.var enumR) "length" []) (.var cmpA))
                 (.seq (enumCopyE enumW enumR 0) (.yield [.var enumW])) .nil))))
         .self))
     if sized then enumSizeLimitE .self core else core))),
   flatM "flat_map", flatM "collect_concat",
   enumMethod c "reverse_each" [] [] (enumNeedBlockE "reverse_each"
     (.seq enumToAE (.seq (.assign enumJ (.send (.var enumR) "length" []))
       (.seq (.whileLoop (.binop .gt (.var enumJ) (.int 0))
           (.seq (.assign enumJ (.binop .sub (.var enumJ) (.int 1))) (.yield [.send (.var enumR) "[]" [.var enumJ]])))
         .self))))]


/-! ### zip・minmax（docs/decisions/2026-12-02-zip-minmax.md） -/

def enumE3 : String := "%e"
def enumU3 : String := "%g"
def enumN : String := "%n"
def enumL : String := "%l"
def enumH : String := "%h"
def enumMn : String := "%m"
def enumMx : String := "%o"

/-- 式の並び（右に畳む）。 -/
def enumSeqs : List Expr → Expr
  | [] => .nil
  | [e] => e
  | e :: es => .seq e (enumSeqs es)

/-- 3つ目の省略できる引数の既定値の式: 省略したら `%g` に true を入れる。 -/
def enumOptU3 : Expr := .seq (.assign enumU3 (.bool true)) .nil

/-- `zip` の引数 `e` を、配列でなければ意味論の対象外にし、配列なら `%s` に足す。`snap` なら（Array#zip の `take_items`）
はじめの長さ `%n` までの写しを足す（`rb_ary_subseq(e, 0, n)`）。 -/
def zipArgE (snap : Bool) (e : String) : Expr :=
  .ite (.notOp (.isA (.var e) "Array")) (outOfModelE "zip with an argument that is not an Array")
    (if snap then
      .seq (.assign enumW (.arr [])) (.seq (.assign enumJ (.int 0))
        (.seq (.whileLoop (.andOp (.binop .lt (.var enumJ) (.send (.var e) "length" [])) (.binop .lt (.var enumJ) (.var enumN)))
            (.seq (enumPushE enumW (.send (.var e) "[]" [.var enumJ])) (.assign enumJ (.binop .add (.var enumJ) (.int 1)))))
          (enumPushE enumS (.var enumW))))
    else enumPushE enumS (.var e))

/-- `zip(a, b, c)`（引数は 0〜3 個の配列）。`snap` は Array#zip（`rb_ary_zip`）か Enumerable#zip（`enum_zip` と `zip_ary`）か:
- 引数を `%s` に集める（Array#zip は、はじめの長さまでの写し。Enumerable#zip は配列そのもの）
- `each` の要素 `%x` ごとに、`[%x, a[i], b[i], ...]`（`i` は何番目の要素か。引数の配列が短ければ nil）を作る
- ブロックがあればそれを渡し（Enumerable#zip は引数がなければ要素そのものを渡す。`enum_yield_array`）、nil を返す。
  なければ集めた配列を返す
Array#zip の繰り返しは、ブロックがあれば毎回いまの長さを読み直す（`Array#each` と同じ）。 -/
def enumZipE (snap : Bool) : Expr :=
  enumSeqs [
    .assign enumN (.send .self "length" []),
    .assign enumS (.arr []),
    .ite (.var enumU) .nil (enumSeqs [zipArgE snap cmpA,
      .ite (.var enumV) .nil (enumSeqs [zipArgE snap cmpB, .ite (.var enumU3) .nil (zipArgE snap enumE3)])]),
    .assign enumR (.ite .blockGiven .nil (.arr [])),
    .assign enumI (.int 0),
    enumEachE (enumSeqs [
      .assign enumW (.arr [.var enumX]),
      .assign enumJ (.int 0),
      .whileLoop (.binop .lt (.var enumJ) (.send (.var enumS) "length" []))
        (enumSeqs [enumPushE enumW (.send (.send (.var enumS) "[]" [.var enumJ]) "[]" [.var enumI]),
          .assign enumJ (.binop .add (.var enumJ) (.int 1))]),
      .ite .blockGiven
        (if snap then .yield [.var enumW]
         else .ite (.binop .eq (.send (.var enumS) "length" []) (.int 0)) (.yield [.var enumX]) (.yield [.var enumW]))
        (enumPushE enumR (.var enumW)),
      .assign enumI (.binop .add (.var enumI) (.int 1))]),
    .var enumR]

/-- `zip` のメソッド。`snap` は上の `enumZipE`。Array#zip でない（Enumerable#zip の）ときは、`%n` を使わないので
`self.length` を呼ばない。 -/
def enumZipM (c : String) (snap : Bool) : MethodDef :=
  { enumMethod c "zip" [cmpA, cmpB, enumE3] [enumOptU, enumOptV, enumOptU3]
      (if snap then enumZipE true else
        match enumZipE false with
        | .seq _ rest => rest
        | e => e) with arityMsg := some variadicArityTag }

/-- `minmax_i_update(i, j)`: まだなければ min を `i`、max を `j` にする。あれば `i <=> min` が負なら min を `i`、
`j <=> max` が正なら max を `j` にする（`OPTIMIZED_CMP`。nil なら ArgumentError）。 -/
def minmaxUpdE (c : String) (i j : Expr) : Expr :=
  .ite (.var enumF) (.seq (.assign enumF (.bool false)) (.seq (.assign enumMn i) (.assign enumMx j)))
    (cmpChkE c i (.var enumMn) (cmpClassE c i)
      (.seq (.ite (.binop .lt (cmpIntE (.var cmpVar)) (.int 0)) (.assign enumMn i) .nil)
        (cmpChkE c j (.var enumMx) (cmpClassE c j)
          (.ite (.binop .gt (cmpIntE (.var cmpVar)) (.int 0)) (.assign enumMx j) .nil))))

/-- Enumerable#minmax（ブロックなし。`enum_minmax` と `minmax_i`）: 要素を2つずつ組にし、組の中で比べて（`last <=> %x`）、
小さい方を min と、大きい方を max と比べる。最後に1つ残れば、それを min とも max とも比べる。空なら `[nil, nil]`。 -/
def enumMinmaxE (c : String) : Expr :=
  enumSeqs [
    .assign enumF (.bool true), .assign enumMn .nil, .assign enumMx .nil, .assign enumH (.bool false),
    enumEachE
      (.ite (.notOp (.var enumH)) (enumSeqs [.assign enumL (.var enumX), .assign enumH (.bool true)])
        (enumSeqs [.assign enumH (.bool false), .assign enumY (.var enumL),
          cmpChkE c (.var enumY) (.var enumX) (cmpClassE c (.var enumY))
            (enumSeqs [
              .ite (.binop .eq (cmpIntE (.var cmpVar)) (.int 0)) (.assign enumX (.var enumY))
                (.ite (.binop .lt (cmpIntE (.var cmpVar)) (.int 0))
                  (enumSeqs [.assign enumW (.var enumX), .assign enumX (.var enumY), .assign enumY (.var enumW)]) .nil),
              minmaxUpdE c (.var enumX) (.var enumY)])])),
    .ite (.var enumH) (minmaxUpdE c (.var enumL) (.var enumL)) .nil,
    .arr [.var enumMn, .var enumMx]]

/-- `minmax` のメソッド。`own` なら Array#minmax・Range#minmax（`rb_ary_minmax`・`range_minmax`）で、
ブロックがなければ `[self.min, self.max]`。ブロックつき（CRuby は Enumerable#minmax を呼ぶ）と、Enumerable#minmax の
ブロックつきは意味論の対象外。 -/
def enumMinmaxM (c : String) (own : Bool) : MethodDef :=
  enumMethod c "minmax" [] [] (.ite .blockGiven (outOfModelE "Enumerable#minmax with a block")
    (if own then .arr [.send .self "min" [], .send .self "max" []] else enumMinmaxE c))

def enumQ : String := "%q"
def enumP : String := "%p"
def enumT : String := "%t"

/-- `minmax_by_i_update(v1, v2, i1, i2)`: まだなければ min のキーと要素を `v1`・`i1`、max を `v2`・`i2` にする。あれば
`v1 <=> min のキー` が負なら min を、`v2 <=> max のキー` が正なら max を入れ替える。 -/
def minmaxByUpdE (c : String) (v1 v2 i1 i2 : Expr) : Expr :=
  .ite (.var enumF) (enumSeqs [.assign enumF (.bool false), .assign enumP v1, .assign enumT v2, .assign enumMn i1, .assign enumMx i2])
    (cmpChkE c v1 (.var enumP) (cmpClassE c v1)
      (.seq (.ite (.binop .lt (cmpIntE (.var cmpVar)) (.int 0)) (.seq (.assign enumP v1) (.assign enumMn i1)) .nil)
        (cmpChkE c v2 (.var enumT) (cmpClassE c v2)
          (.ite (.binop .gt (cmpIntE (.var cmpVar)) (.int 0)) (.seq (.assign enumT v2) (.assign enumMx i2)) .nil))))

/-- Enumerable#minmax_by（`enum_minmax_by` と `minmax_by_i`）: `minmax` と同じく2つずつ組にして、キー（ブロックの値）で比べる。
組の中ではキーが等しければ前の要素を両方に使う。空なら `[nil, nil]`。 -/
def enumMinmaxByE (c : String) : Expr :=
  enumSeqs [
    .assign enumF (.bool true), .assign enumMn .nil, .assign enumMx .nil, .assign enumH (.bool false),
    enumEachE (enumSeqs [
      .assign enumY (.yield [.var enumX]),
      .ite (.notOp (.var enumH)) (enumSeqs [.assign enumL (.var enumX), .assign enumQ (.var enumY), .assign enumH (.bool true)])
        (enumSeqs [.assign enumH (.bool false), .assign enumW (.var enumL), .assign enumK (.var enumQ),
          cmpChkE c (.var enumK) (.var enumY) (cmpClassE c (.var enumK))
            (enumSeqs [
              .ite (.binop .eq (cmpIntE (.var cmpVar)) (.int 0)) (.seq (.assign enumX (.var enumW)) (.assign enumY (.var enumK)))
                (.ite (.binop .lt (cmpIntE (.var cmpVar)) (.int 0))
                  (enumSeqs [.assign enumJ (.var enumX), .assign enumX (.var enumW), .assign enumW (.var enumJ),
                    .assign enumJ (.var enumY), .assign enumY (.var enumK), .assign enumK (.var enumJ)]) .nil),
              minmaxByUpdE c (.var enumY) (.var enumK) (.var enumX) (.var enumW)])])]),
    .ite (.var enumH) (minmaxByUpdE c (.var enumQ) (.var enumQ) (.var enumL) (.var enumL)) .nil,
    .arr [.var enumMn, .var enumMx]]

def enumMinmaxByM (c : String) : MethodDef :=
  enumMethod c "minmax_by" [] [] (enumNeedBlockE "minmax_by" (enumMinmaxByE c))

/-- 足した Enumerable のメソッド（`include Enumerable` したクラスと Hash）: `zip`・`minmax`。 -/
def enumZipMinmaxMethods (c : String) : Methods := [enumZipM c false, enumMinmaxM c false, enumMinmaxByM c]

/-! ### chunk_while・slice_when（docs/decisions/2026-12-03-block-splat.md）

CRuby の `chunk_while`・`slice_when` は Enumerator を返し、`to_a` などで回したときにブロックを呼ぶ。意味論は Enumerator を持たないので、
`harness/ast.rb` が `x.chunk_while { |a, b| ... }.to_a` の形だけを、内部のメソッド `x.%chunk_while { |a, b| ... }` に読み替える
（`to_a` はすぐに全部を回すので、ブロックを呼ぶ順は CRuby と同じ）。 -/

/-- `chunk_while` の内部のメソッドの名前（`%` を含むので Ruby からは呼べない）。 -/
def chunkWhileName : String := "%chunk_while"
/-- `slice_when` の内部のメソッドの名前。 -/
def sliceWhenName : String := "%slice_when"

/-- `slicewhen_ii` と `slicewhen_i`（enum.c）: 最初の要素で `%s = [x]`。次からは `yield(前の要素, x)` の値（`inverted` なら
`chunk_while` で、真偽を逆にする）が真なら、`%s` を結果に足して `%s = [x]`、偽なら `%s` に x を足す。最後に `%s` が nil でなければ
結果に足す。ブロックには値を2つ渡す（ブロックの引数が1つなら前の要素だけを受ける）。 -/
def enumSliceWhenE (inverted : Bool) : Expr :=
  .seq (.assign enumS .nil) (.seq (.assign enumR (.arr []))
    (.seq (enumEachE
        (.ite (.isA (.var enumS) "NilClass")
          (.seq (.assign enumW (.var enumX)) (.assign enumS (.arr [.var enumX])))
          (.seq (.assign enumY (.yield [.var enumW, .var enumX]))
            (.seq (.ite (if inverted then .notOp (.var enumY) else .var enumY)
                (.seq (enumPushE enumR (.var enumS)) (.assign enumS (.arr [.var enumX])))
                (enumPushE enumS (.var enumX)))
              (.assign enumW (.var enumX))))))
      (.seq (.ite (.isA (.var enumS) "NilClass") .nil (enumPushE enumR (.var enumS))) (.var enumR))))

/-- `chunk` の内部のメソッドの名前（`x.chunk { ... }.to_a` を `harness/ast.rb` がこの名前に読む）。 -/
def chunkName : String := "%chunk"

/-- `e` が Symbol の `name` か。 -/
def symIsE (e : Expr) (name : String) : Expr := .andOp (.isA e "Symbol") (.binop .eq e (.sym name))

/-- `chunk_ii`（enum.c）: 要素ごとに `%y = yield(%x)` でキーを求める。
- `:_alone` なら、ためている区切り（`%s`）があれば `[%w, %s]` を結果に足し、`[:_alone, [%x]]` を足す
- nil か `:_separator` なら、ためている区切りがあれば結果に足して捨てる（要素は捨てる）
- ほかの `_` で始まる Symbol は RuntimeError
- ためている区切りがなければ `%w = %y`・`%s = [%x]`。あれば `%w == %y`（`rb_equal`）なら `%s` に足し、違えば結果に足して新しく始める
最後にためている区切りがあれば足す。 -/
def enumChunkE : Expr :=
  let flush := .ite (.isA (.var enumS) "NilClass") .nil (enumPushE enumR (.arr [.var enumW, .var enumS]))
  enumSeqs [.assign enumS .nil, .assign enumW .nil, .assign enumR (.arr []),
    enumEachE (.seq (.assign enumY (.yield [.var enumX]))
      (.ite (symIsE (.var enumY) "_alone")
        (enumSeqs [flush, enumPushE enumR (.arr [.sym "_alone", .arr [.var enumX]]), .assign enumS .nil])
        (.ite (.orOp (.isA (.var enumY) "NilClass") (symIsE (.var enumY) "_separator"))
          (.seq flush (.assign enumS .nil))
          (.ite (.andOp (.isA (.var enumY) "Symbol") (.binop .eq (.send (.send (.var enumY) "to_s" []) "[]" [.int 0]) (.str "_")))
            (.raiseC "RuntimeError" (.str "symbols beginning with an underscore are reserved"))
            (.ite (.isA (.var enumS) "NilClass") (.seq (.assign enumW (.var enumY)) (.assign enumS (.arr [.var enumX])))
              (.ite (.opCall .eq (.var enumW) (.var enumY)) (enumPushE enumS (.var enumX))
                (enumSeqs [flush, .assign enumW (.var enumY), .assign enumS (.arr [.var enumX])]))))))),
    flush, .var enumR]

/-! #### ブロックを覚える `chunk`・`chunk_while`・`slice_when` の Enumerator（docs/decisions/2026-12-03-chunk-each.md）

CRuby の `x.chunk { |e| ... }`（`.to_a` をすぐにつけない形）は、ブロックを Proc にして覚えた Enumerator を返す（`enum_chunk` は
`rb_block_proc()` を `chunk_categorize` に入れる）。その Enumerator を `each { |k, v| ... }` で回すと、`chunk_i` が `x.each` を回し、
要素ごとに覚えた Proc を `call` し（`chunk_ii`）、区切りが決まるたびに外のブロックに `[キー, 要素の配列]` を1つ渡す。中のブロックと
外のブロックの呼び出しは交互になり、`each` の値は nil（`chunk_i` が nil を返す）。`chunk_while`・`slice_when` も同じ（`slicewhen_i`）。

意味論では `harness/ast.rb` が `x.chunk { |e| ... }` をブロックを Proc にした呼び出し `x.%chunk_e(proc { |e| ... })` に読む。

- `%chunk_e(pr)` は、組の配列 `[x, pr]` を受け手にし、`%chunk_y` を覚えた Enumerator を作る（`Enumerator#each` は覚えたメソッドを
  受け手に呼ぶので、組の配列のメソッド `Array#%chunk_y` が `x.%chunk_p(pr) { |e| yield e }` を呼ぶ）
- `%chunk_p(pr)` は`chunk`（`enumChunkE`）と同じ手順で、`yield(%x)` を `pr.call(%x)` に、結果に足すところを
  `yield([キー, 要素の配列])` にしたもの。値は nil
- 受け手を組の配列にするのは、外部イテレータ（`next`・`peek`）を意味論の対象外にするため（`enumrNextOkE` の配列の枝が
  覚えたメソッドの名前で断る）。`next` は `%each_pack` を回し直すので、覚えた Proc を何度も呼んでしまう -/

/-- 組の配列のメソッドの名前（Enumerator が覚えるメソッド）。 -/
def chunkYName : String := "%chunk_y"
def chunkWhileYName : String := "%chunk_while_y"
def sliceWhenYName : String := "%slice_when_y"
/-- Proc を受けて区切りを yield する本体の名前。 -/
def chunkPName : String := "%chunk_p"
def chunkWhilePName : String := "%chunk_while_p"
def sliceWhenPName : String := "%slice_when_p"
/-- Enumerator を作るメソッドの名前（`harness/ast.rb` が `x.chunk { ... }` をこの名前の呼び出しに読む）。 -/
def chunkEName : String := "%chunk_e"
def chunkWhileEName : String := "%chunk_while_e"
def sliceWhenEName : String := "%slice_when_e"

/-- `pr.call(args)`（`%a` に入れた Proc を呼ぶ）。 -/
def enumProcCallE (args : List Expr) : Expr := .send (.var cmpA) "call" args

/-- `chunk_i`・`chunk_ii`（Proc を呼ぶ形）: `enumChunkE` の `yield(%x)` を `%a.call(%x)` に、結果に足すところを `yield` にしたもの。値は nil。 -/
def enumChunkPE : Expr :=
  let flush := .ite (.isA (.var enumS) "NilClass") .nil (.yield [.arr [.var enumW, .var enumS]])
  enumSeqs [.assign enumS .nil, .assign enumW .nil,
    enumEachE (.seq (.assign enumY (enumProcCallE [.var enumX]))
      (.ite (symIsE (.var enumY) "_alone")
        (enumSeqs [flush, .yield [.arr [.sym "_alone", .arr [.var enumX]]], .assign enumS .nil])
        (.ite (.orOp (.isA (.var enumY) "NilClass") (symIsE (.var enumY) "_separator"))
          (.seq flush (.assign enumS .nil))
          (.ite (.andOp (.isA (.var enumY) "Symbol") (.binop .eq (.send (.send (.var enumY) "to_s" []) "[]" [.int 0]) (.str "_")))
            (.raiseC "RuntimeError" (.str "symbols beginning with an underscore are reserved"))
            (.ite (.isA (.var enumS) "NilClass") (.seq (.assign enumW (.var enumY)) (.assign enumS (.arr [.var enumX])))
              (.ite (.opCall .eq (.var enumW) (.var enumY)) (enumPushE enumS (.var enumX))
                (enumSeqs [flush, .assign enumW (.var enumY), .assign enumS (.arr [.var enumX])]))))))),
    flush, .nil]

/-- `slicewhen_i`・`slicewhen_ii`（Proc を呼ぶ形）: `enumSliceWhenE` の `yield(前, x)` を `%a.call(前, x)` に、結果に足すところを
`yield` にしたもの。値は nil。 -/
def enumSliceWhenPE (inverted : Bool) : Expr :=
  .seq (.assign enumS .nil)
    (.seq (enumEachE
        (.ite (.isA (.var enumS) "NilClass")
          (.seq (.assign enumW (.var enumX)) (.assign enumS (.arr [.var enumX])))
          (.seq (.assign enumY (enumProcCallE [.var enumW, .var enumX]))
            (.seq (.ite (if inverted then .notOp (.var enumY) else .var enumY)
                (.seq (.yield [.var enumS]) (.assign enumS (.arr [.var enumX])))
                (enumPushE enumS (.var enumX)))
              (.assign enumW (.var enumX))))))
      (.seq (.ite (.isA (.var enumS) "NilClass") .nil (.yield [.var enumS])) .nil))

/-- `%chunk_e(pr)` など: 組の配列 `[self, pr]` を受け手にし、`g`（`%chunk_y` など）を覚えた Enumerator を作る。 -/
def enumChunkEnumrE (g : String) : Expr := .new "Enumerator" [.arr [.self, .var cmpA], .sym g, .nil]

/-- 組の配列 `[x, pr]` のメソッド `%chunk_y` など: `x.f(pr) { |e| yield e }`。 -/
def enumChunkFwdE (f : String) : Expr :=
  .sendBlock (.send .self "[]" [.int 0]) f [.send .self "[]" [.int 1]] [enumX] [enumX] (.yield [.var enumX])

/-- Proc を受けて区切りを yield する本体と、Enumerator を作るメソッド（どのクラスにも写す）。 -/
def enumChunkProcMethods (c : String) : Methods :=
  [enumMethod c chunkPName [cmpA] [] enumChunkPE,
   enumMethod c chunkWhilePName [cmpA] [] (enumSliceWhenPE true),
   enumMethod c sliceWhenPName [cmpA] [] (enumSliceWhenPE false),
   enumMethod c chunkEName [cmpA] [] (enumChunkEnumrE chunkYName),
   enumMethod c chunkWhileEName [cmpA] [] (enumChunkEnumrE chunkWhileYName),
   enumMethod c sliceWhenEName [cmpA] [] (enumChunkEnumrE sliceWhenYName)]

/-- 組の配列（Array）のメソッド `%chunk_y` など。 -/
def enumChunkFwdMethods : Methods :=
  [enumMethod "Array" chunkYName [] [] (enumChunkFwdE chunkPName),
   enumMethod "Array" chunkWhileYName [] [] (enumChunkFwdE chunkWhilePName),
   enumMethod "Array" sliceWhenYName [] [] (enumChunkFwdE sliceWhenPName)]

/-! #### Enumerator::Lazy と `min_by(n).to_a`（docs/decisions/2026-12-15-enumerator-lazy.md）

CRuby の `x.lazy` は `Enumerator::Lazy` を返し、`map { }`・`select { }`・`take(n)` などは新しい段を足した Lazy を返す。`first(n)`・
`to_a`・`force` などで回すと、要素を1つずつ全部の段に通す（ブロックは Proc にして覚える）。`harness/ast.rb` は、`lazy` から
始まる段の並びを、すぐにその場で回す形（`first`・`to_a` など）のときだけ読み、段ごとに内部の配列 `[前の段, :段の名前, 引数]` の
`%lazy_e` にする（`lazy` そのものは `[x, nil, nil].%lazy_e`、ブロックは Proc にして引数に）。

- `%lazy_e` は引数を調べて（`take`・`drop` の負の数は ArgumentError）、`%lazy_y` を覚えた Enumerator を作る
- 内部の配列の `%lazy_y { |v| ... }` は前の段を `each` で回し、段の名前どおりに覚えた Proc を呼んで次へ渡す（`lazyYE`）
- 値を2つ渡す段（元が `each_with_index` などの Enumerator のときと、Proc のない `with_index`）は `%lazy_y2` にする。段のあいだは
  2つの値を配列1つにまとめて渡し、Proc には段ごとに1つか2つで渡す（docs/decisions/2026-12-15-enumerator-lazy-two.md）
- `eager` は `%lazy_eager` を覚えたふつうの Enumerator にする（値はまとめた配列1つ） -/

def lazyEName : String := "%lazy_e"
def lazyYName : String := "%lazy_y"
/-- 値を2つ渡す段の `%lazy_y`（docs/decisions/2026-12-15-enumerator-lazy-two.md）。本体は `%lazy_y` と同じで、次へ渡すときに
まとめた配列を2つの値に分けて `yield` する。 -/
def lazyY2Name : String := "%lazy_y2"
/-- `Enumerator::Lazy#eager` の Enumerator が覚えるメソッド（Lazy の段の Enumerator の `%each_pack` を回す）。 -/
def lazyEagerName : String := "%lazy_eager"

/-- 前の段を回すブロック（`%s` が前の段、`%a` が覚えた引数）。前の段が値を2つ渡すなら（`%t`）、`%each_pack` で配列1つにまとめて受ける
（CRuby の Lazy は段のあいだを `rb_enum_values_pack` でまとめた値で渡す）。 -/
def lazyEachE (body : Expr) : Expr :=
  .ite (.var enumT) (.sendBlock (.var enumS) "%each_pack" [] [enumX] [enumX, enumY, enumW] body)
    (.sendBlock (.var enumS) "each" [] [enumX] [enumX, enumY, enumW] body)

/-- 覚えた Proc に今の値を1つで渡す（`lazyenum_yield`。`select`・`reject`・`uniq`・`grep` のブロック）。 -/
def lazyCallE : Expr := .send (.var cmpA) "call" [.var enumX]

/-- 覚えた Proc に今の値を渡す（`lazyenum_yield_values`。`map`・`filter_map`・`flat_map`・`take_while`・`drop_while`）。前の段が値を2つ
渡すなら2つに分けて渡す。`&:sym` の Proc（`harness/ast.rb` が lambda にする）は CRuby では引数が多すぎて ArgumentError になるが、
メッセージが違うので意味論の対象外にする。 -/
def lazyCallVE : Expr :=
  .ite (.var enumT)
    (.ite (.send (.var cmpA) "lambda?" []) (outOfModelE "Enumerator::Lazy with &:sym on a stage that receives two values")
      (.send (.var cmpA) "call" [.send (.var enumX) "[]" [.int 0], .send (.var enumX) "[]" [.int 1]]))
    lazyCallE

/-- 次の段へ値を渡す。`two` なら（`%lazy_y2`）まとめた配列を2つの値に分けて渡す。 -/
def lazyOutE (two : Bool) (v : Expr) : Expr :=
  if two then .yield [.send v "[]" [.int 0], .send v "[]" [.int 1]] else .yield [v]

/-- 段の名前と、`%lazy_y` の本体の、その段の枝（`lazy_map_proc` などと同じ順に Proc を呼び、次の段へ渡す）。段の値は nil。
`with_index`・`grep`・`grep_v` の引数は `[引数, Proc か nil]`（`%q` と `%p` に入れる）。 -/
def lazyOps (two : Bool) : List (String × Expr) :=
  let out := lazyOutE two
  [("map", .seq (lazyEachE (out lazyCallVE)) .nil),
   ("select", .seq (lazyEachE (.ite lazyCallE (out (.var enumX)) .nil)) .nil),
   ("reject", .seq (lazyEachE (.ite lazyCallE .nil (out (.var enumX)))) .nil),
   ("filter_map", .seq (lazyEachE (.seq (.assign enumY lazyCallVE) (.ite (.var enumY) (out (.var enumY)) .nil))) .nil),
   -- `lazy_take_while_proc`: 偽になったら回すのをやめる
   ("take_while", .seq (lazyEachE (.ite lazyCallVE (out (.var enumX)) (.brk .nil))) .nil),
   -- `lazy_drop_while_proc`: 偽になってからは Proc を呼ばない
   ("drop_while", .seq (.assign enumF (.bool true))
     (.seq (lazyEachE (.ite (.andOp (.var enumF) lazyCallVE) .nil (.seq (.assign enumF (.bool false)) (out (.var enumX))))) .nil)),
   -- `lazy_take`: 0 なら前の段を回さない。n 個目を渡したところで止める
   ("take", .ite (.binop .eq (.var cmpA) (.int 0)) .nil
     (.seq (.assign enumJ (.int 0)) (.seq (lazyEachE (.seq (out (.var enumX))
       (.seq (.assign enumJ (.binop .add (.var enumJ) (.int 1))) (.ite (.binop .ge (.var enumJ) (.var cmpA)) (.brk .nil) .nil)))) .nil))),
   ("drop", .seq (.assign enumJ (.int 0)) (.seq (lazyEachE (.ite (.binop .lt (.var enumJ) (.var cmpA))
     (.assign enumJ (.binop .add (.var enumJ) (.int 1))) (out (.var enumX)))) .nil)),
   ("compact", .seq (lazyEachE (.ite (.isA (.var enumX) "NilClass") .nil (out (.var enumX)))) .nil),
   -- `lazy_flat_map_proc`: 配列なら要素を1つずつ渡す。`force` と `each` を持つもの（Lazy）は意味論の対象外にする
   -- （意味論の Enumerator と見分けない）。ほかはその値を渡す（spinelean の Ruby のクラスは `to_ary` を定義できない）
   ("flat_map", .seq (lazyEachE (.seq (.assign enumY lazyCallVE)
     (.ite (.isA (.var enumY) "Array") (.sendBlock (.var enumY) "each" [] [enumW] [enumW] (out (.var enumW)))
       (.ite (.isA (.var enumY) "Enumerator") (outOfModelE "Enumerator::Lazy#flat_map with a block that returns an Enumerator")
         (out (.var enumY)))))) .nil),
   -- `lazy_with_index_proc`: 番号は `%j`。Proc がなければ `[値, 番号]` を2つの値で渡し、あれば Proc に（値, 番号）を渡して値をそのまま渡す
   ("with_index", enumSeqs [.assign enumP (.send (.var cmpA) "[]" [.int 1]), .assign enumJ (.send (.var cmpA) "[]" [.int 0]),
     .ite (.isA (.var enumJ) "NilClass") (.assign enumJ (.int 0)) .nil,
     lazyEachE (.seq
       (.ite (.isA (.var enumP) "NilClass") (out (.arr [.var enumX, .var enumJ]))
         (.seq (.send (.var enumP) "call" [.var enumX, .var enumJ]) (out (.var enumX))))
       (.assign enumJ (.binop .add (.var enumJ) (.int 1)))), .nil]),
   -- `lazy_uniq_proc`・`lazy_uniq_iter_proc`: 値（Proc があればその値）を Hash のキーにして、はじめて出たものだけを渡す
   ("uniq", enumSeqs [.assign enumQ (.hash [.nil]),
     lazyEachE (.seq (.assign enumY (.ite (.isA (.var cmpA) "NilClass") (.var enumX) lazyCallE))
       (.ite (.send (.var enumQ) "key?" [.var enumY]) .nil
         (.seq (.send (.var enumQ) "[]=" [.var enumY, .bool true]) (out (.var enumX))))), .nil]),
   -- `lazy_grep_proc`・`lazy_grep_iter_proc`（`grep_v` は否定）: `パターン === 値` で選び、Proc があればその値を渡す
   ("grep", enumSeqs [.assign enumP (.send (.var cmpA) "[]" [.int 1]), .assign enumQ (.send (.var cmpA) "[]" [.int 0]),
     lazyEachE (.ite (.send (.var enumQ) "===" [.var enumX])
       (.ite (.isA (.var enumP) "NilClass") (out (.var enumX)) (out (.send (.var enumP) "call" [.var enumX]))) .nil), .nil]),
   ("grep_v", enumSeqs [.assign enumP (.send (.var cmpA) "[]" [.int 1]), .assign enumQ (.send (.var cmpA) "[]" [.int 0]),
     lazyEachE (.ite (.send (.var enumQ) "===" [.var enumX]) .nil
       (.ite (.isA (.var enumP) "NilClass") (out (.var enumX)) (out (.send (.var enumP) "call" [.var enumX])))), .nil])]

/-- `%lazy_y`（受け手は `[前の段, :段の名前, 引数]`。`two` なら `%lazy_y2`）: 段の名前で分ける。名前が nil なら `lazy` の元（`each` の値を
返す）。`%t` は前の段が値を2つ渡すか。 -/
def lazyYE (two : Bool) : Expr :=
  enumSeqs [.assign enumS (.send .self "[]" [.int 0]), .assign cmpA (.send .self "[]" [.int 2]),
    .assign enumT (.andOp (.isA (.var enumS) "Enumerator") (.send (.var enumS) "%two" [])),
    .caseWhen (.send .self "[]" [.int 1]) ((lazyOps two).map (fun o => [CasePat.sym o.1]))
      ((lazyOps two).map (·.2) ++ [lazyEachE (lazyOutE two (.var enumX))])]

/-- `take(n)`・`drop(n)` の n の検査（`lazy_take`・`lazy_drop` は段を作るときに調べる）。 -/
def lazyCountArgE (f : String) (k : Expr) : Expr :=
  .ite (.orOp (.notOp (.isA (.var cmpA) "Integer")) (.binop .ge (.var cmpA) (.int (2 ^ 62))))
    (outOfModelE s!"Enumerator::Lazy#{f} with a size that is not a small Integer")
    (.ite (.binop .lt (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.str s!"attempt to {f} negative size")) k)

/-- 段の Enumerator を作る（`two` が真なら値を2つ渡す `%lazy_y2`）。 -/
def lazyMkE (two : Expr) : Expr :=
  .ite two (.new "Enumerator" [.self, .sym lazyY2Name, .nil]) (.new "Enumerator" [.self, .sym lazyYName, .nil])

/-- `%lazy_e`: 段を調べて `%lazy_y`（値を2つ渡す段なら `%lazy_y2`）を覚えた Enumerator を作る。`lazy` の元は Array・Range・Hash・
Set・Struct・Enumerator だけ。値を2つ渡すかは CRuby 4.0.4 で実測した（docs/decisions/2026-12-15-enumerator-lazy-two.md）:
元が値を2つ渡す Enumerator なら2つ。`map`・`filter_map`・`flat_map` と Proc つきの `with_index`・`grep`・`grep_v` の段は1つ、
Proc のない `with_index` は2つ（`[値, 番号]`）、ほかの段は前の段と同じ。 -/
def lazyEE : Expr :=
  let mk : Expr := .new "Enumerator" [.self, .sym lazyYName, .nil]
  let prevTwo : Expr := .send (.send .self "[]" [.int 0]) "%two" []
  .seq (.assign cmpA (.send .self "[]" [.int 2]))
    (.caseWhen (.send .self "[]" [.int 1])
      [[CasePat.sym "take"], [CasePat.sym "drop"], [CasePat.sym "map", CasePat.sym "filter_map", CasePat.sym "flat_map"],
       [CasePat.sym "with_index"], [CasePat.sym "grep", CasePat.sym "grep_v"]]
      [lazyCountArgE "take" (lazyMkE prevTwo), lazyCountArgE "drop" (lazyMkE prevTwo), mk,
       -- `lazy_with_index`: 番号の始まりは nil なら 0、ほかは Integer だけ（CRuby は Float も受けて番号が Float になる）
       .seq (.assign enumQ (.send (.var cmpA) "[]" [.int 0]))
         (.ite (.isA (.var enumQ) "NilClass") (lazyMkE (.isA (.send (.var cmpA) "[]" [.int 1]) "NilClass"))
           (.ite (.orOp (.notOp (.isA (.var enumQ) "Integer"))
               (.orOp (.binop .ge (.var enumQ) (.int (2 ^ 62))) (.binop .lt (.var enumQ) (.int (-(2 ^ 62))))))
             (outOfModelE "Enumerator::Lazy#with_index with an offset that is not a small Integer")
             (lazyMkE (.isA (.send (.var cmpA) "[]" [.int 1]) "NilClass")))),
       lazyMkE (.andOp (.isA (.send (.var cmpA) "[]" [.int 1]) "NilClass") prevTwo),
       .ite (.isA (.send .self "[]" [.int 1]) "NilClass")
         (.seq (.assign enumS (.send .self "[]" [.int 0]))
           (.ite (.isA (.var enumS) "Enumerator")
             (.ite (.send (.var enumS) "%gsub_bang" []) (outOfModelE "lazy on the Enumerator of String#gsub!")
               (lazyMkE (.send (.var enumS) "%two" [])))
             (.ite (.orOp (.isA (.var enumS) "Array") (.orOp (.isA (.var enumS) "Range") (.orOp (.isA (.var enumS) "Hash") (.orOp (.isA (.var enumS) "Set") (.orOp (.isA (.var enumS) "Struct") (.isA (.var enumS) "StringIO")))))) mk
               (outOfModelE "lazy on a receiver other than an Array, a Range, a Hash, a Set, a Struct, a StringIO or an Enumerator"))))
         (lazyMkE prevTwo)])

/-- `x.min_by(n).to_a`（`max_by` も）を `harness/ast.rb` が読む内部の配列 `[x, n, nil].%by_n_to_a`（`max_by` は `[x, n, :max_by]`）。
CRuby の `to_a` は `min_by(n)` の Enumerator を回し、ブロックの値（nil）を比べる結果は捨てて、`x` の要素を集める。n の検査は
`min_by(n)` と同じ（0 なら回さない）。`x` が Enumerator なら値をまとめて（`%each_pack`）集める。先にブロックなしの `x.min_by(n)` を
呼んで、`min_by` を持たない受け手を CRuby と同じ NoMethodError に、Enumerator にしない受け手（ユーザーのクラス）を意味論の対象外にする。 -/
def byNToAE : Expr :=
  enumSeqs [.assign enumS (.send .self "[]" [.int 0]), .assign cmpA (.send .self "[]" [.int 1]),
    .ite (.isA (.send .self "[]" [.int 2]) "NilClass") (.send (.var enumS) "min_by" [.var cmpA])
      (.send (.var enumS) "max_by" [.var cmpA]),
    enumNminArgE "min_by" (.seq (.assign enumR (.arr []))
      (.seq (.ite (.isA (.var enumS) "Enumerator")
          (.sendBlock (.var enumS) "%each_pack" [] [enumX] [enumX] (enumPushE enumR (.var enumX)))
          (.sendBlock (.var enumS) "each" [] [enumX] [enumX] (enumPushE enumR (.var enumX))))
        (.var enumR)))]

def byNToAName : String := "%by_n_to_a"

/-- 内部の配列のメソッド `%lazy_e`・`%lazy_y`・`%lazy_y2`・`%by_n_to_a`（Array だけ）。 -/
def lazyMethods : Methods :=
  [enumMethod "Array" lazyEName [] [] lazyEE,
   enumMethod "Array" lazyYName [] [] (lazyYE false),
   enumMethod "Array" lazyY2Name [] [] (lazyYE true),
   enumMethod "Array" byNToAName [] [] byNToAE]

/-! #### slice_before・slice_after（docs/decisions/2026-12-15-range-cycle-slice.md）

`chunk_while`・`slice_when` と同じく、CRuby は Enumerator を返して `to_a` などで回したときに区切りを決める。`harness/ast.rb` が
`x.slice_before(pat).to_a`・`x.slice_before { |e| ... }.to_a`（`slice_after` も）の形だけを内部のメソッド `x.%slice_before(pat)`・
`x.%slice_before { |e| ... }` に読む。区切りの条件は、パターンがあれば `pat === x`（`rb_funcall(sep_pat, id_eqq, 1, i)`）、
なければブロック。 -/

/-- `slice_before` の内部のメソッドの名前。 -/
def sliceBeforeName : String := "%slice_before"
/-- `slice_after` の内部のメソッドの名前。 -/
def sliceAfterName : String := "%slice_after"

/-- 区切りの条件: パターンを省いた（ブロックの形）なら `yield(%x)`、あれば `%a === %x`。 -/
def enumSliceCondE : Expr := .ite (.var enumU) (.yield [.var enumX]) (.send (.var cmpA) "===" [.var enumX])

/-- ためている区切り `%s` があれば結果 `%r` に足す。 -/
def enumSliceFlushE : Expr := .ite (.isA (.var enumS) "NilClass") .nil (enumPushE enumR (.var enumS))

/-- `slicebefore_ii`（CRuby 4.0.4 の enum.c）: 条件が真なら、ためている区切りを結果に足して `%s = [x]`。偽なら `%s` に x を足す
（なければ `[x]`）。最後にためている区切りを足す。パターンに nil を渡すと CRuby はブロックの代わりに nil の `call` を呼んで
NoMethodError なので、意味論の対象外。 -/
def enumSliceBeforeE : Expr :=
  .ite (.andOp (.notOp (.var enumU)) (.isA (.var cmpA) "NilClass"))
    (outOfModelE "Enumerable#slice_before with nil (CRuby calls nil.call)")
    (enumSeqs [.assign enumS .nil, .assign enumR (.arr []),
      enumEachE (.ite enumSliceCondE
        (.seq enumSliceFlushE (.assign enumS (.arr [.var enumX])))
        (.ite (.isA (.var enumS) "NilClass") (.assign enumS (.arr [.var enumX])) (enumPushE enumS (.var enumX)))),
      enumSliceFlushE, .var enumR])

/-- `sliceafter_ii`: x を `%s` に足して（なければ `[x]`）から条件を調べ、真なら `%s` を結果に足して捨てる。最後にためている
区切りを足す。 -/
def enumSliceAfterE : Expr :=
  enumSeqs [.assign enumS .nil, .assign enumR (.arr []),
    enumEachE (.seq (.ite (.isA (.var enumS) "NilClass") (.assign enumS (.arr [.var enumX])) (enumPushE enumS (.var enumX)))
      (.ite enumSliceCondE (.seq (enumPushE enumR (.var enumS)) (.assign enumS .nil)) .nil)),
    enumSliceFlushE, .var enumR]

/-- 足した Enumerable のメソッド: `chunk_while`・`slice_when`（`to_a` まで。内部の名前）。`chunk` を足した。
ブロックを覚える Enumerator の本体（`enumChunkProcMethods`）を足した。 -/
def enumSliceWhenMethods (c : String) : Methods :=
  [enumMethod c chunkWhileName [] [] (enumNeedBlockE "chunk_while" (enumSliceWhenE true)),
   enumMethod c sliceWhenName [] [] (enumNeedBlockE "slice_when" (enumSliceWhenE false)),
   enumMethod c chunkName [] [] (enumNeedBlockE "chunk" enumChunkE),
   enumMethod c sliceBeforeName [cmpA] [enumOptU] enumSliceBeforeE,
   enumMethod c sliceAfterName [cmpA] [enumOptU] enumSliceAfterE] ++ enumChunkProcMethods c

/-! ### Enumerator（docs/decisions/2026-12-03-enumerator-chunk.md）

CRuby は、ブロックが要るメソッドをブロックなしで呼ぶと Enumerator を返す（`RETURN_SIZED_ENUMERATOR`）。Enumerator は
レシーバとメソッドの名前と引数を覚えておき、`each { ... }` でそのメソッドにブロックを渡して呼ぶ（`enumerator_each`）。
`map`・`to_a` などは Enumerable の本体が `each` を呼んで動き、`with_index`・`each_with_index` は元のメソッドに渡すブロックの中で
添字を足す（`enumerator_with_index`。ブロックの値は元のメソッドに返るので、`map.with_index { ... }` は値を集めた配列になる）。

意味論では、Enumerator をヒープのオブジェクト（クラス `Enumerator`、インスタンス変数 `@%recv`・`@%meth`・`@%arg`）にし、
メソッドは組み込みのクラスの Enumerable の本体と同じ表（`builtinEnumTable`）に意味論の式で書く。新しい評価の規則は要らない。

- 作るのは、ブロックが要る組み込みのメソッドをブロックなしで呼んだとき（`enumrKinds` の名前。引数は 0 個か 1 個）。
  Hash の `each` は、Enumerable の本体と同じく組の配列を1つ渡す `%each_assoc` を覚える
- `each` は覚えたメソッドに、受けた値をそのまま `yield` するブロックを渡す（値が2つのもの、`each_with_index` などは2つのまま）
- Enumerable の本体からは、値が2つのものを配列1つにまとめて渡す `%each_pack` を呼ぶ（CRuby の `rb_enum_values_pack`）
- `size`、`Enumerator.new { |y| ... }`、`inspect` は意味論の対象外。`next`・`peek`・`rewind`（外部イテレータ）は足した -/

/-- Enumerator のインスタンス変数の名前（`%` を含むので Ruby からは書けない）。 -/
def enumrRecv : String := "@%recv"
def enumrMeth : String := "@%meth"
def enumrArg : String := "@%arg"

/-- Enumerator が覚えられるメソッド: 名前、引数を1つとるか、ブロックに値を2つ渡すか。 -/
def enumrKinds : List (String × Bool × Bool) :=
  [("each", false, false), ("map", false, false), ("collect", false, false), ("select", false, false),
   ("filter", false, false), ("find_all", false, false), ("reject", false, false), ("filter_map", false, false),
   ("flat_map", false, false), ("each_with_index", false, true), ("each_slice", true, false), ("each_cons", true, false),
   ("each_with_object", true, true), ("times", false, false), ("upto", true, false), ("downto", true, false),
   ("each_char", false, false), ("with_index", true, true), ("%each_assoc", false, false),
   -- ブロックを覚える chunk・chunk_while・slice_when（受け手は組の配列 `[x, pr]`）
   ("%chunk_y", false, false), ("%chunk_while_y", false, false), ("%slice_when_y", false, false),
   -- ArithmeticSequence（受け手は内部の配列 `[元のレシーバ, 始まり, 終わり, 幅, 端を含まないか]`）
   (aseqName, false, false),
   -- ブロックなしの `reverse_each`（Array・Range・Hash）
   ("reverse_each", false, false),
   -- String の Range のブロックなしの `step(s)`・`% s`（`strStepEnumrM`）
   ("step", true, false),
   -- Range のブロックなしの `cycle`・`cycle(n)`（`enumCycleE`。引数を省いたら nil を覚え、`cycle(nil)` と同じく終わらない）
   ("cycle", true, false),
   -- ブロックなしの `min_by`・`max_by`（n を覚える。省けば nil）と、`Enumerator::Lazy` の段（受け手は内部の配列
   -- `[元, 段の名前, 引数]`。`lazyYE`）。docs/decisions/2026-12-15-enumerator-lazy.md
   ("min_by", true, false), ("max_by", true, false), ("%lazy_y", false, false),
   -- 値を2つ渡す Lazy の段と、`Enumerator::Lazy#eager`（docs/decisions/2026-12-15-enumerator-lazy-two.md）
   ("%lazy_y2", false, true), ("%lazy_eager", false, false),
   -- Array のブロックなしの `combination(n)`・`permutation(n)`・`repeated_combination(n)`・`repeated_permutation(n)`
   -- （docs/decisions/2026-12-15-array-cycle-combination.md。`permutation` の引数を省いたら nil を覚える）
   ("combination", true, false), ("permutation", true, false), ("repeated_combination", true, false),
   ("repeated_permutation", true, false),
   -- String のブロックなしの `each_line(sep)`（`strEachLineEnumrM`。docs/decisions/2026-12-16-struct-regexp-string-rest.md）
   ("each_line", true, false),
   -- String のブロックなしの `gsub(pat)`（`strGsubEnumrM`。docs/decisions/2026-12-16-string-to-c-sub-block.md）
   ("gsub", true, false),
   -- 書き換えできる String のブロックなしの `gsub!(pat)`（`strGsubBangEnumrM`。docs/decisions/2026-12-22-string-block-more.md）
   ("gsub!", true, false),
   -- StringIO のブロックなしの `each_byte`・`each_codepoint`（docs/decisions/2026-12-21-stringio-unget-enumerator.md。`each_char`・`each_line` は上）
   ("each_byte", false, false), ("each_codepoint", false, false),
   -- StringIO のブロックなしの `each_line(sep, limit)`（組 `[sep, limit]` を覚える。docs/decisions/2026-12-22-stringio-close-sides.md）
   ("%sio_lines", true, false),
   -- StringIO のブロックなしの `each_entry`・`reverse_each`（`(sep, limit)` があってもなくても組 `[sep, limit]` を覚える）
   ("%sio_entry", true, false), ("%sio_rev", true, false),
   -- String のブロックなしの `upto(e, x)`（組 `[e, x]` を覚える。docs/decisions/2026-12-22-sort-enumerator-rest.md）
   ("%upto_x", true, false),
   -- Array のブロックなしの `each_index` と、Array・Range・Hash のブロックなしの `each_entry`（docs/decisions/2026-12-24-out-of-model.md）
   ("each_index", false, false), ("each_entry", false, false)]

/-- `Enumerator.new(recv, meth, arg)` の式（意味論の中だけで使う。`harness/ast.rb` は Ruby の `Enumerator.new` を読まない）。 -/
def enumrNewE (f : String) (arg : Expr) : Expr := .new "Enumerator" [.self, .sym f, arg]

/-- Enumerator の initialize: オブジェクトをヒープに移し、レシーバ・メソッドの名前・引数を覚える。 -/
def enumrInitM : MethodDef :=
  { name := ctorName "Enumerator", params := [ctorKey, cmpA, cmpB, enumE3],
    body := .seq (.assign ctorKey (.send (.var ctorKey) "%alloc" []))
      (.seq (.ivarSet enumrRecv (.var cmpA)) (.seq (.ivarSet enumrMeth (.var cmpB))
        (.seq (.ivarSet enumrArg (.var enumE3)) (.var ctorKey)))) }

/-- docs/decisions/2026-12-08-enumerator-values.md: 受けた値をそのまま次へ渡すメソッド（CRuby の `map`・`flat_map`・`filter_map` は、
レシーバが `yield` した値をいくつでもそのまま利用者のブロックに渡す）。これらを覚えた Enumerator は、元のレシーバが値を2つ渡す
Enumerator なら、自分も値を2つ渡す（`enumrTwoE`）。`each` も同じだが、Enumerator の `each` はブロックなしなら自分を返すので、
`each` を覚えた Enumerator の元のレシーバは Enumerator にならない。 -/
def enumrFwdNames : List String := ["map", "collect", "flat_map", "filter_map"]

/-- この Enumerator がブロックに値を2つ渡すか（`%two`）: `enumrKinds` の3つ目が true のものか、`enumrFwdNames` のもので
元のレシーバの Enumerator が値を2つ渡すもの。 -/
def enumrTwoE : Expr :=
  .caseWhen (.ivar enumrMeth)
    [[CasePat.sym "each_with_index", CasePat.sym "with_index", CasePat.sym "each_with_object",
     CasePat.sym "%lazy_y2"],
     enumrFwdNames.map CasePat.sym]
    [.bool true,
     .ite (.isA (.ivar enumrRecv) "Enumerator") (.send (.ivar enumrRecv) "%two" []) (.bool false),
     .bool false]

/-- 覚えたメソッドを、受けた値を `yield` するブロックをつけて呼ぶ式（`pack` なら2つの値を配列にまとめる）。 -/
def enumrCallE (pack : Bool) : String × Bool × Bool → Expr
  | (f, a, two) =>
    -- `with_index(offset)` の Enumerator の `each { ... }` は、その Enumerator の `with_index(offset) { ... }` と同じ
    -- （`%with_index_each`）。覚えたメソッドがブロックの値を使うもの（`map` など）でも同じ（ブロックの値は
    -- `with_index` の本体を通って元のメソッドに返る。`harness/ast.rb` が `each` のブロックの値を読むようにした）
    if !pack && f = "with_index" then
      .sendBlock (.ivar enumrRecv) "%with_index_each" [.ivar enumrArg] [enumX, enumY] [enumX, enumY]
        (.yield [.var enumX, .var enumY]) else
    let args : List Expr := if a then [.ivar enumrArg] else []
    let callTwo : Expr := .sendBlock (.ivar enumrRecv) f args [enumX, enumY] [enumX, enumY]
      (if pack then .yield [.arr [.var enumX, .var enumY]] else .yield [.var enumX, .var enumY])
    let callOne : Expr := .sendBlock (.ivar enumrRecv) f args [enumX] [enumX, enumY] (.yield [.var enumX])
    -- `enumrFwdNames` のものは、元のレシーバが値を2つ渡す Enumerator なら値を2つ受ける（simp が場合を計算できるように名前を並べる）
    let call : Expr := if two then callTwo else
      if f = "map" ∨ f = "collect" ∨ f = "flat_map" ∨ f = "filter_map" then
        .ite (.isA (.ivar enumrRecv) "Enumerator") (.ite (.send (.ivar enumrRecv) "%two" []) callTwo callOne) callOne
      else callOne
    -- ArithmeticSequence の `each` は自分を返す（`arith_seq_each`）。`%each_pack`（`each_with_index` などが使う）は
    -- Enumerator の `each` と同じく、元のレシーバの `step` の値（元のレシーバ）を返す
    if !pack && f = aseqName then .seq call .self else
    -- `gsub!` はブロックの値を受け手に書き戻す。`%each_pack` のブロックの値は、`with_index` では利用者のブロックの値だが、
    -- `map`・`to_a` などでは CRuby が nil を返して一致したところを消す。どちらかは `%gsub_pack!` が呼び出し元の変数で決める
    if pack && f = "gsub!" then .sendBlock (.ivar enumrRecv) "%gsub_pack!" args [enumX] [enumX, enumY] (.yield [.var enumX]) else
    -- 2引数の `upto` は、覚えた組 `[終わり, 端を含まないか]` を2つの引数に戻す
    if f = "%upto_x" then
      .sendBlock (.ivar enumrRecv) "upto" [.send (.ivar enumrArg) "[]" [.int 0], .send (.ivar enumrArg) "[]" [.int 1]]
        [enumX] [enumX, enumY] (.yield [.var enumX])
    else call

/-- `Enumerator#inspect`: `p` と同じ文字列（`inspectV?` の Enumerator の場合。`enumrShow?`）を、`[self].inspect` の
両端の `[`・`]` を除いて作る（配列は新しいので、表示の途中の番地は同じ結果になる）。 -/
def enumrInspectE : Expr :=
  .seq (.assign enumS (.send (.arr [.self]) "inspect" []))
    (.send (.var enumS) "[]" [.int 1, .binop .sub (.send (.var enumS) "length" []) (.int 2)])

/-- `Enumerator#each`（`pack` なら `%each_pack`）: 覚えたメソッドの名前で分ける。ブロックがなければ self。 -/
def enumrEachE (pack : Bool) : Expr :=
  .ite .blockGiven
    (.caseWhen (.ivar enumrMeth) (enumrKinds.map (fun k => [CasePat.sym k.1]))
      (enumrKinds.map (enumrCallE pack) ++ [outOfModelE "Enumerator of this method"]))
    .self

/-! #### 値を分けて渡すメソッド（docs/decisions/2026-12-08-enumerator-values.md）

CRuby の Enumerable のメソッドは、`each` が値を2つ渡すとき（`each_with_index` の Enumerator など）、利用者のブロックへの渡し方が
メソッドごとに違う。`map`・`flat_map`・`filter_map`・`count`・`all?`・`any?`・`none?`・`take_while`・`find_index`・`uniq`・`to_h` は
2つの値をそのまま渡し（`{ |x| }` の x は1つ目）、`select`・`reject`・`find`・`partition`・`sort_by`・`group_by` などは
配列1つにまとめて渡す（x は `[値, 添字]`）。集めるのはどちらも配列1つにまとめたもの。

分けて渡すメソッドの Enumerator の本体は、覚えたメソッドの名前で分ける（`enumrValsE`）。値を2つ渡す Enumerator なら、
`%each_pack` がまとめた新しい配列 `[x, y]` を、本体の `yield(%x)` で `yield(%x[0], %x[1])` に分けて渡す（`Expr.splitYield`）。
ほかの Enumerator は今までの本体のまま。 -/

/-- 分けて渡すメソッドの名前。 -/
def enumValsNames : List String :=
  ["map", "collect", "flat_map", "collect_concat", "filter_map", "count", "all?", "any?", "none?", "take_while",
   "find_index", "uniq", "to_h"]

/-- 本体の `yield(%x)` を `yield(%x[0], %x[1])` にする。 -/
def Expr.splitYield : Expr → Expr
  | .yield [.var x] => if x = enumX then .yield [.send (.var enumX) "[]" [.int 0], .send (.var enumX) "[]" [.int 1]]
      else .yield [.var x]
  | .seq a b => .seq a.splitYield b.splitYield
  | .ite c t e => .ite c.splitYield t.splitYield e.splitYield
  | .assign x e => .assign x e.splitYield
  | .send r f [a] => .send r.splitYield f [a.splitYield]
  | .sendBlock r f args ps ls body => .sendBlock r f args ps ls body.splitYield
  | e => e

/-- 分けて渡すメソッドの Enumerator の本体: 値を2つ渡す Enumerator（`enumrTwoE` と同じ分け方）なら `body.splitYield`、ほかは `body`。 -/
def enumrValsE (body : Expr) : Expr :=
  .caseWhen (.ivar enumrMeth)
    [[CasePat.sym "each_with_index", CasePat.sym "with_index", CasePat.sym "each_with_object",
     CasePat.sym "%lazy_y2"],
     enumrFwdNames.map CasePat.sym]
    [body.splitYield,
     .ite (.isA (.ivar enumrRecv) "Enumerator") (.ite (.send (.ivar enumrRecv) "%two" []) body.splitYield body) body,
     body]

/-- Enumerable の本体の `self.each { ... }` を `self.g { ... }` に置き換える（`Expr.assocEach` を名前で一般にしたもの）。 -/
def Expr.eachTo (g : String) : Expr → Expr
  | .sendBlock .self "each" args ps ls body => .sendBlock .self g args ps ls body
  | .seq a b => .seq (a.eachTo g) (b.eachTo g)
  | .ite c t e => .ite c (t.eachTo g) (e.eachTo g)
  | .send r f args => .send (r.eachTo g) f args
  | e => e

/-- `with_index(offset)`・`each_with_index`（`enumerator_with_index`）: 添字 `%i` を offset から数え、`yield(値, 添字)` の値を
元のメソッドに返す。ブロックがなければ `with_index` の Enumerator。offset は Integer だけ（nil や Float は意味論の対象外）。 -/
def enumrWithIndexE (off : Expr) : Expr :=
  .ite (.notOp (.isA off "Integer")) (outOfModelE "Enumerator#with_index with a non-Integer offset")
    (.seq (.assign enumI off)
      (.ite .blockGiven
        (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
          (.seq (.assign enumY (.yield [.var enumX, .var enumI]))
            (.seq (.assign enumI (.binop .add (.var enumI) (.int 1))) (.var enumY))))
        (.new "Enumerator" [.self, .sym "with_index", .var enumI])))

/-! #### 外部イテレータ（docs/decisions/2026-12-03-enumerator-next.md）

CRuby の `next` は Fiber の中で `each` を回し、値を1つ渡すたびに止まる。意味論は Fiber を持たないので、`next` のたびに
`%each_pack` を最初から回し直し、`@%pos` 番目（0 から）に渡された値で止める（`break`）。回し直しても同じ値になるのは、
回す本体に副作用がなく（組み込みのメソッドだけ）、配列の `each` 系は「i 番目に渡すのは、そのときの配列の i 番目」なので、
`next` のあいだに配列が変わっても Fiber と同じ値になるから。そうならないものは意味論の対象外にする（`enumrNextOkE`）:
Hash を回すもの（CRuby は回しているあいだの Hash にキーを足すと RuntimeError）と、配列の `each_slice`・`each_cons`
（Fiber の中の組み立てかけの塊が、そのときの配列と食い違いうる）。

- `peek` は値を `@%peek` に覚え（`@%has_peek`）、続く `next` は同じ値（同じオブジェクト）を返す（CRuby の `lookahead`）
- 最後まで回ると StopIteration（"iteration reached an end"）。そのあとは `rewind` まで StopIteration のまま（`@%done`。CRuby の
  Fiber は終わっていて、配列が伸びても値を渡さない）
- `rewind` は位置を 0 に戻し、覚えた値と終わった印を消して self を返す -/

def enumrPos : String := "@%pos"
def enumrDone : String := "@%done"
def enumrPeek : String := "@%peek"
def enumrHasPeek : String := "@%has_peek"
/-- `next` が回し直すときに止める位置を入れる変数。 -/
def enumrK : String := "%k"

/-- StopIteration を起こす式（`result` は nil。は Enumerator は `stopIterRE` を使う）。 -/
def stopIterE : Expr := .raiseC "StopIteration" (.str "iteration reached an end")

/-- `each` を最後まで回した値（StopIteration#result）を覚えるインスタンス変数。 -/
def enumrResult : String := "@%result"
/-- `next` が回し直した `%each_pack` の値を入れる変数。 -/
def enumrRes : String := "%res"

/-- `result` が `r` の StopIteration を起こす式（CRuby の `next` が Fiber の終わりで起こすもの。`result` は `each` の値）。 -/
def stopIterRE (r : Expr) : Expr :=
  .send (.str "iteration reached an end") "%stop_iteration" [r]

/-- 配列の `reverse_each` の Enumerator の、Fiber の中の添字（最後に渡した要素の添字）を覚えるインスタンス変数。 -/
def enumrRevIdx : String := "@%rj"

/-- docs/decisions/2026-12-06-reverse-each-next.md: 配列の `reverse_each` の Enumerator の `next`・`peek` の前に、
CRuby の Fiber の中の `rb_ary_reverse_each` を1歩進めた添字を求め、回し直しの位置 `@%pos` をその添字に合わせる。

CRuby の Fiber は、最初の `next` で `len = RARRAY_LEN(ary)` から始め、`len--` してから `ary[len]` を渡して止まる。次の `next` で
再開すると、いまの長さ `nlen` が `len` より短ければ `len = nlen` とし、また `len--` して渡す（`len` が 0 なら `each` が終わり、
`ary` を返す）。そこで、最後に渡した添字 `p` を `@%rj` に覚え、次に渡す添字を `q = min(p, いまの長さ L) - 1`（最初は `p = L`）とする。
回し直しの `%each_pack` は、いまの配列を後ろから `L - 1 - pos` 番目まで回すので、`@%pos` を `L - 1 - q` にすれば `ary[q]` で止まる。
`q < 0` なら `@%pos` を `L` にして、回し直しが最後まで回る（StopIteration。`result` は `reverse_each` の値の配列）ようにする。

- 位置 `@%pos` が 0（または nil）で `peek` で覚えた値がなければ、Fiber はまだ始まっていない（作った直後か `rewind` の直後。`next` の
  あとの位置は 1 以上で、`peek` は `@%has_peek` を立てる）
- 終わった（`@%done`）か `peek` で覚えた値があれば、Fiber は進めない（`enumrFetchE` もそのときは回し直さない）
- 値は true（`nil` 以外）を返す。`enumrNextOkE` の Enumerator の枝は、これを見て、この Enumerator を回す別の Enumerator
  （`a.reverse_each.with_index` など）の `next` を意味論の対象外にする（外側の回し直しは、内側の配列をいまの長さから回してしまう） -/
def enumrRevSyncE : Expr :=
  .ite (.orOp (.ivar enumrDone) (.ivar enumrHasPeek)) (.bool true)
    (.seq (.assign enumL (.send (.ivar enumrRecv) "length" []))
    (.seq (.assign enumP (.ite (.binop .eq (.orOp (.ivar enumrPos) (.int 0)) (.int 0)) (.var enumL) (.ivar enumrRevIdx)))
    (.seq (.assign enumQ (.binop .sub (.ite (.binop .lt (.var enumL) (.var enumP)) (.var enumL) (.var enumP)) (.int 1)))
    (.seq (.ite (.binop .lt (.var enumQ) (.int 0)) (.ivarSet enumrPos (.var enumL))
        (.seq (.ivarSet enumrRevIdx (.var enumQ))
          (.ivarSet enumrPos (.binop .sub (.binop .sub (.var enumL) (.int 1)) (.var enumQ)))))
      (.bool true)))))

/-- この Enumerator を回すと、元をたどった受け手が書き換えられない値（Integer・Range・ArithmeticSequence の内部の配列）を
回すだけか（`%restartable`）。受け手が Enumerator ならその Enumerator に聞く。そうなら、`next` のたびに最初から回し直しても、CRuby の
Fiber が途中で止めて続きから回すのと同じ値の列になる。配列・Hash・String・ブロックを覚えた `chunk` などの組の配列は false。 -/
def enumrRestartableE : Expr :=
  .ite (.isA (.ivar enumrRecv) "Enumerator") (.send (.ivar enumrRecv) "%restartable" [])
    (.ite (.isA (.ivar enumrRecv) "Integer") (.bool true)
      (.ite (.isA (.ivar enumrRecv) "Range") (.bool true) (.binop .eq (.ivar enumrMeth) (.sym aseqName))))

/-- `x.m(&:sym)` の読み替え（`harness/ast.rb` の `sym_block_call`。docs/decisions/2026-12-08-symbol-block.md）が、レシーバの Enumerator に
確かめる（`%sym_ok`）。ブロックに値を2つ渡すもの（`each_with_index`・`with_index`・`each_with_object`）か、それを元をたどった受け手に持つ
ものは、Enumerable の本体に2つの値を配列1つにまとめて渡す（`%each_pack`）ので、`{ |x| x.sym }` に読んだブロックは CRuby の `&:sym`
（2つの値を sym のレシーバと引数に分ける）と違う。意味論の対象外にする。ほかは自分を返す。 -/
def enumrSymOkE : Expr :=
  .caseWhen (.ivar enumrMeth) [[CasePat.sym "each_with_index", CasePat.sym "with_index", CasePat.sym "each_with_object",
     CasePat.sym "%lazy_y2"]]
    [outOfModelE "&:sym to an Enumerator whose block gets two values",
     .ite (.isA (.ivar enumrRecv) "Enumerator") (.seq (.send (.ivar enumrRecv) "%sym_ok" []) .self) .self]

/-- 書き換えできる String の Enumerator の `next`・`peek` を意味論で扱えるか（docs/decisions/2026-12-22-string-block-more.md）。
CRuby の Fiber は、`each_char`・`each_line`・`upto` なら始めたときの中身の複製を読み続けるが、意味論は回し直すたびにいまの中身を読む。
最初に聞かれたときの中身を `@%snap` に覚え（`rewind` が消す）、その後に中身が変わっていれば意味論の対象外にする。
`gsub`・`gsub!` は途中で書き換えたかを値から決められないので、いつも意味論の対象外。書き換えのない String は nil。 -/
def enumrSnap : String := "@%snap"

def enumrStrNextOkE : Expr :=
  .ite (.send (.ivar enumrRecv) "%mut" [])
    (.caseWhen (.ivar enumrMeth) [[CasePat.sym "gsub", CasePat.sym "gsub!"]]
      [outOfModelE "Enumerator#next on gsub or gsub! of a mutable String",
       .ite (.ivar enumrSnap)
         (.ite (.binop .eq (.ivar enumrSnap) (.ivar enumrRecv)) .nil
           (outOfModelE "Enumerator#next on a String modified after the first next (the Fiber keeps reading the old contents)"))
         (.seq (.ivarSet enumrSnap (.binop .add (.str "") (.ivar enumrRecv))) .nil)])
    .nil

/-- 配列を回す Enumerator の `next` の回し直しで、最初に聞かれたときの配列の写しを `@%snap` に覚え、その後に配列が変わっていれば
意味論の対象外にする（docs/decisions/2026-12-23-enumerator-next-result.md）。止めた値を後で使うもの（`reject` の結果など）と、
始めに配列を写して回すもの（`combination` など）では、いまの配列を最初から回し直すと CRuby の Fiber と違う値になるため。
終わったか、`peek` で覚えた値があれば回し直さないので調べない。 -/
def enumrArrSnapE : Expr :=
  .ite (.orOp (.ivar enumrDone) (.ivar enumrHasPeek)) .nil
    (.ite (.ivar enumrSnap)
      (.ite (.send .nil "%conv" [.str "%same_elems", .ivar enumrSnap, .ivar enumrRecv]) .nil
        (outOfModelE "Enumerator#next on an Array modified after the first next (the result depends on the values already yielded)"))
      (.seq (.ivarSet enumrSnap (.send (.ivar enumrRecv) "dup" [])) .nil))

/-- 前の `next` のときの配列の長さを覚えるインスタンス変数。 -/
def enumrSnapLen : String := "@%snap_len"

/-- `enumrArrSnapE` の、`map` などを重ねた Enumerator の版。結果は渡した値の数だけで決まるので、前の `next` から配列が
短くなっていなければよい（短くなっていなければ、いまの長さは渡した数以上）。 -/
def enumrArrLenE : Expr :=
  .ite (.orOp (.ivar enumrDone) (.ivar enumrHasPeek)) .nil
    (.ite (.andOp (.ivar enumrSnapLen) (.binop .lt (.send (.ivar enumrRecv) "length" []) (.ivar enumrSnapLen)))
      (outOfModelE "Enumerator#next on a nested map of an Array that got shorter after the first next")
      (.seq (.ivarSet enumrSnapLen (.send (.ivar enumrRecv) "length" [])) .nil))

/-- `%snap_ok(len)`: 元をたどった受け手が配列なら、`len` が真なら `enumrArrLenE`、偽なら `enumrArrSnapE` で調べる
（Enumerator を受け手にした `map`・`reject` など）。 -/
def enumrSnapOkE : Expr :=
  .ite (.isA (.ivar enumrRecv) "Enumerator") (.send (.ivar enumrRecv) "%snap_ok" [.var cmpA])
    (.ite (.isA (.ivar enumrRecv) "Array") (.ite (.var cmpA) enumrArrLenE enumrArrSnapE) .nil)

/-- 配列の `map`・`collect`・`flat_map` の Enumerator の `next` の前に、配列が渡した数 `@%pos` より短くなっていれば、終わりにして
`[nil] * @%pos` を StopIteration の `result` にする。CRuby の Fiber の `map` は、渡した値ごとにブロックの値（`next` では nil）を
1つ集めているが、いまの配列を回し直すと残っている要素の分しか集まらない。
位置が 0 のときは、これから始めるか、外側の Enumerator（`map.with_index` など。位置は外側が持つ）から聞かれているので、
`enumrArrLenE` で調べる。 -/
def enumrMapEndE : Expr :=
  .ite (.binop .eq (.orOp (.ivar enumrPos) (.int 0)) (.int 0)) enumrArrLenE
    (.ite (.orOp (.ivar enumrDone) (.ivar enumrHasPeek)) .nil
      (.ite (.binop .lt (.send (.ivar enumrRecv) "length" []) (.ivar enumrPos))
        (.seq (.ivarSet enumrResult (.binop .mul (.arr [.nil]) (.ivar enumrPos))) (.seq (.ivarSet enumrDone (.bool true)) .nil))
        .nil))

/-- 集めた結果が、渡した値の数（`map` など）か渡した値そのもの（`reject` など）で決まるメソッド。 -/
@[simp] def enumrCollectNames : List String := ["map", "collect", "flat_map"]
@[simp] def enumrKeepNames : List String := ["reject", "min_by", "max_by"]
/-- 配列を始めに写してから回すメソッド。 -/
@[simp] def enumrCopyNames : List String := ["combination", "permutation", "repeated_combination", "repeated_permutation"]

/-- `next`・`peek` を意味論で扱えるか（扱えなければ意味論の対象外）。レシーバが Enumerator（`with_index` など）ならその Enumerator に聞く
（自分が `each_slice`・`each_cons`・`reverse_each` なら意味論の対象外。ただし元をたどった受け手が書き換えられない値
なら（`enumrRestartableE`）扱う）。
配列の `reverse_each` の Enumerator は、扱えるときに Fiber の添字を進めて true を返す（`enumrRevSyncE`）。ほかは nil を返す。
レシーバの Enumerator が true を返したら（配列の `reverse_each` を外側から回す形）、意味論の対象外。 -/
def enumrNextOkE : Expr :=
  .ite (.isA (.ivar enumrRecv) "Enumerator")
    (.ite (.send (.ivar enumrRecv) "%next_ok" [])
      (outOfModelE "Enumerator#next on an Enumerator over reverse_each of an Array (the outer Fiber restarts the inner one)")
      -- Enumerator を受け手にした `each_slice`・`each_cons`・`reverse_each` は、配列の `each_slice` などと同じく Fiber の中に
      -- 組み立てかけの塊（`reverse_each` は `to_a` した配列）を持つので、回し直すとそのときの配列と食い違いうる
      (.caseWhen (.ivar enumrMeth) [[CasePat.sym "each_slice", CasePat.sym "each_cons", CasePat.sym "reverse_each"],
          enumrCollectNames.map CasePat.sym, enumrKeepNames.map CasePat.sym]
        [.ite (.send (.ivar enumrRecv) "%restartable" []) .nil
          (outOfModelE "Enumerator#next on each_slice/each_cons/reverse_each of an Enumerator over an Array, a Hash or a String"),
         .send (.ivar enumrRecv) "%snap_ok" [.bool true], .send (.ivar enumrRecv) "%snap_ok" [.bool false],
         .nil]))
    (.ite (.isA (.ivar enumrRecv) "Hash") (outOfModelE "Enumerator#next on a Hash (adding a key while a Fiber iterates it)")
      (.ite (.isA (.ivar enumrRecv) "Array")
        (.caseWhen (.ivar enumrMeth) [[CasePat.sym "each_slice", CasePat.sym "each_cons", CasePat.sym "%chunk_y",
            CasePat.sym "%chunk_while_y", CasePat.sym "%slice_when_y", CasePat.sym "reverse_each"],
            enumrCollectNames.map CasePat.sym, (enumrKeepNames ++ enumrCopyNames).map CasePat.sym]
          -- 以前は配列の `reverse_each` の `next` を対象外にした（回し直すといまの長さから数え直す）。Fiber の添字を
          -- 覚えて回し直しの位置を合わせるようにした（`enumrRevSyncE`）。同じ組に置いたまま枝の中で分ける
          [.caseWhen (.ivar enumrMeth) [[CasePat.sym "reverse_each"]]
            [enumrRevSyncE,
             outOfModelE "Enumerator#next on each_slice/each_cons of an Array, or on chunk/chunk_while/slice_when with a stored block"],
           enumrMapEndE, enumrArrSnapE, .nil])
        -- StringIO は回し直すたびにいまの位置から読むので、覚えた番号の値とずれる（CRuby の Fiber は読みかけの位置から続ける。
        -- docs/decisions/2026-12-21-stringio-unget-enumerator.md）
        (.ite (.isA (.ivar enumrRecv) "StringIO")
          (outOfModelE "Enumerator#next on an Enumerator over a StringIO (next would restart reading from the current position)")
          (.ite (.isA (.ivar enumrRecv) "String") enumrStrNextOkE .nil))))

/-- 受け手をたどって、もとが StringIO なら true（`enumrLazyEagerE` が使う）。受け手は StringIO・前の段の Enumerator か、
Lazy の段と chunk・chunk_while・slice_when では `[もと, ...]` の配列（docs/decisions/2026-12-21-stringio-unget-enumerator.md で
Lazy の段から広げた）。 -/
def enumrSioSrcE : Expr :=
  .seq (.assign enumS (.ivar enumrRecv))
    (.seq (.caseWhen (.ivar enumrMeth) [[CasePat.sym lazyYName, CasePat.sym "%lazy_y2", CasePat.sym lazyEagerName,
          CasePat.sym "%chunk_y", CasePat.sym "%chunk_while_y", CasePat.sym "%slice_when_y"]]
        [.ite (.isA (.var enumS) "Array") (.assign enumS (.send (.var enumS) "[]" [.int 0])) .nil, .nil])
      (.ite (.isA (.var enumS) "StringIO") (.bool true)
        (.ite (.isA (.var enumS) "Enumerator") (.send (.var enumS) "%sio_src" []) (.bool false))))

/-- 次の値（`@%pos` 番目）。`peek` で覚えた値があればそれ。なければ回し直して探し、`@%peek` に覚える。
最後まで回ったら `@%done` を立てて StopIteration。回し直すブロックは、止めないときは nil を返し（CRuby の Fiber の
`yield` は nil を返す）、最後まで回った `%each_pack` の値を `@%result` に覚えて StopIteration の `result` にする。
終わったあとの StopIteration も同じ `result`（CRuby は覚えた例外をもう一度起こす）。 -/
def enumrFetchE : Expr :=
  .seq (.send .self "%next_ok" [])
  (.ite (.ivar enumrDone) (stopIterRE (.ivar enumrResult))
    (.ite (.ivar enumrHasPeek) (.ivar enumrPeek)
      (.seq (.assign enumrK (.orOp (.ivar enumrPos) (.int 0)))
      (.seq (.assign enumI (.int 0))
      (.seq (.assign enumF (.bool false))
      (.seq (.assign enumR .nil)
      (.seq (.assign enumrRes (.sendBlock .self "%each_pack" [] [enumX] [enumX, enumY, cmpVar]
              (.ite (.binop .eq (.var enumI) (.var enumrK))
                (.seq (.assign enumR (.var enumX)) (.seq (.assign enumF (.bool true)) (.brk .nil)))
                (.seq (.assign enumI (.binop .add (.var enumI) (.int 1))) .nil))))
        (.ite (.var enumF)
          (.seq (.ivarSet enumrHasPeek (.bool true)) (.ivarSet enumrPeek (.var enumR)))
          (.seq (.ivarSet enumrDone (.bool true))
            (.seq (.ivarSet enumrResult (.var enumrRes)) (stopIterRE (.ivar enumrResult))))))))))))

/-- `next`: 次の値を返し、位置を1つ進める。 -/
def enumrNextE : Expr :=
  .seq (.assign enumV enumrFetchE)
    (.seq (.ivarSet enumrHasPeek (.bool false))
      (.seq (.ivarSet enumrPos (.binop .add (.orOp (.ivar enumrPos) (.int 0)) (.int 1))) (.var enumV)))

/-! `feed`（docs/decisions/2026-12-22-sort-enumerator-rest.md）

CRuby の `e.feed(v)` は、`next` の Fiber の中で止まっている `yield` の値を v にする。v は次に Fiber を動かしたときに使われて消え、
使われる前にもう一度 `feed` すると TypeError。ブロックの値を使わない繰り返し（`each`・`times` など）では v は結果に出ないので、
意味論は「まだ使われていないか」だけを覚える。ブロックの値を使うもの（`map` など。StopIteration の `result` に v が出る）と、
`next` の位置を数え直す配列の `reverse_each` は意味論の対象外。 -/

/-- `feed` したときに Fiber が渡し終えていた値の数（まだ動いていなければ 1。最初の値を渡すまでは `yield` に戻らない）と、
そのとき終わっていたか。 -/
def enumrFeedAt : String := "@%feed_at"
def enumrFeedDone : String := "@%feed_done"

/-- `feed` してよい Enumerator か: 覚えたメソッドがブロックの値を使わない。`with_index`・`each_with_object` などを重ねたものは、
ブロックの値を元の Enumerator に渡すので、元も確かめる。 -/
def enumrFeedOkE : Expr :=
  .ite (.isA (.ivar enumrRecv) "Enumerator") (.send (.ivar enumrRecv) "%feed_ok" [])
    (.caseWhen (.ivar enumrMeth) [["each", "%each_assoc", "each_with_index", "each_with_object", "each_slice", "each_cons",
        "times", "upto", "downto", "%upto_x", "step", "each_char", "each_line", aseqName, "cycle", "combination", "permutation",
        "repeated_combination", "repeated_permutation"].map CasePat.sym]
      [.nil, outOfModelE "Enumerator#feed on an Enumerator that uses the value of the block"])

/-- Fiber が渡し終えた値の数（`peek` で覚えた値も渡し終えている）。 -/
def enumrFedCountE : Expr := .binop .add (.orOp (.ivar enumrPos) (.int 0)) (.ite (.ivar enumrHasPeek) (.int 1) (.int 0))

/-- `Enumerator#feed`（`enumerator_feed`）: 前の `feed` の値がまだ使われていなければ TypeError。nil を返す。 -/
def enumrFeedE : Expr :=
  .seq (.send .self "%feed_ok" []) <|
  .seq (.assign enumK enumrFedCountE) <|
  .ite (.andOp (.ivar enumrFeedAt) (.andOp (.binop .le (.var enumK) (.ivar enumrFeedAt))
      (.binop .eq (.ivar enumrFeedDone) (.orOp (.ivar enumrDone) (.bool false)))))
    (.raiseC "TypeError" (.str "feed value already set"))
    (.seq (.ivarSet enumrFeedAt (.ite (.binop .lt (.var enumK) (.int 1)) (.int 1) (.var enumK)))
      (.seq (.ivarSet enumrFeedDone (.orOp (.ivar enumrDone) (.bool false))) .nil))

/-- `rewind`: 位置・覚えた値・終わった印を消して self を返す。CRuby の `enumerator_rewind` は受け手が `rewind` を持てばそれも呼ぶ
（docs/decisions/2026-12-21-stringio-unget-enumerator.md）: 受け手が Enumerator なら先にその `rewind` を呼ぶ（Spinel は呼ばない。下書き
reports/2026-12-21-enumerator-rewind-receiver.md）。StringIO なら位置が 0 に戻るが、Spinel は戻さないので意味論の対象外。 -/
def enumrRewindE : Expr :=
  .ite (.isA (.ivar enumrRecv) "StringIO")
    (outOfModelE "Enumerator#rewind over a StringIO (CRuby also rewinds the StringIO, Spinel does not)") <|
  .seq (.ite (.isA (.ivar enumrRecv) "Enumerator") (.send (.ivar enumrRecv) "rewind" [])
    -- `enumrStrNextOkE`・`enumrArrSnapE` が覚えた中身を消す
    (.ite (.orOp (.isA (.ivar enumrRecv) "String") (.isA (.ivar enumrRecv) "Array"))
      (.seq (.ivarSet enumrSnap .nil) (.ivarSet enumrSnapLen .nil)) .nil)) <|
  .seq (.ivarSet enumrFeedAt .nil) <|
  .seq (.ivarSet enumrPos (.int 0))
    (.seq (.ivarSet enumrHasPeek (.bool false)) (.seq (.ivarSet enumrPeek .nil) (.seq (.ivarSet enumrDone (.bool false)) .self)))

/-! #### ArithmeticSequence のメソッド（docs/decisions/2026-12-04-arith-seq.md）

CRuby の Enumerator::ArithmeticSequence は Enumerator の子クラスで、`each`・`size`・`first`・`last`・`begin`・`end`・`step`・
`exclude_end?`・`==` を自分で定義する（enumerator.c の `arith_seq_*`）。意味論では、Enumerator のメソッドが覚えたメソッドの名前で
ArithmeticSequence かを見分け、そうなら内部の配列のメソッド `%aseq_size` などを呼ぶ。そうでない Enumerator では、これまでどおり
意味論の対象外（CRuby の Enumerator は `size` を持ち、`last` などは NoMethodError だが、メッセージの形を決めない）。 -/

/-- 覚えたメソッドが ArithmeticSequence の `%aseq_y` か。 -/
def aseqP : Expr := .binop .eq (.ivar enumrMeth) (.sym aseqName)

/-- ArithmeticSequence なら `e`、そうでなければ意味論の対象外。 -/
def aseqOrE (f : String) (e : Expr) : Expr := .ite aseqP e (outOfModelE s!"Enumerator#{f} of an Enumerator that is not an ArithmeticSequence")

/-- 内部の配列の `i` 番目（0: 元のレシーバ、1: 始まり、2: 終わり、3: 幅、4: 端を含まないか）。 -/
def aseqAt (i : Nat) : Expr := .send .self "[]" [.int i]

/-- 始まり・終わり・幅がどれも Integer か（`last` と `size` の式の場合分け。どれかが Float なら CRuby は Float の式で計算する）。 -/
def aseqAllIntE : Expr :=
  .andOp (.isA (aseqAt 1) "Integer") (.andOp (.isA (aseqAt 2) "Integer") (.isA (aseqAt 3) "Integer"))

def aseqLenV : String := "%len"
def aseqLastV : String := "%last"
def aseqAdjV : String := "%adj"
def aseqCurV : String := "%cur"

/-- `%len = (終わり - 始まり) / 幅`（Integer の割り算は Ruby と同じく負の無限大の向きに丸める。`len_1`）。 -/
def aseqLen1E : Expr := .assign aseqLenV (.binop .div (.binop .sub (aseqAt 2) (aseqAt 1)) (aseqAt 3))

/-- `%aseq_y`: 元のレシーバの `step` に、受けた値を `yield` するブロックをつけて呼ぶ（Range なら `step(幅)`、数なら
`step(終わり, 幅)`。値は元のレシーバ）。 -/
def aseqEachE : Expr :=
  .ite (.isA (aseqAt 0) "Range")
    (.sendBlock (aseqAt 0) "step" [aseqAt 3] [enumX] [enumX, enumY] (.yield [.var enumX]))
    (.sendBlock (aseqAt 0) "step" [aseqAt 2, aseqAt 3] [enumX] [enumX, enumY] (.yield [.var enumX]))

/-- `%aseq_size`（`arith_seq_size`）: どれも Integer なら `len_1 < 0` で 0、端を含まずに `始まり + 幅 * len_1` が終わりなら
`len_1`、ほかは `len_1 + 1`。Float が絡むなら `ruby_float_step_size`、これは `each` が渡す値の数と同じなので数えて返す。 -/
def aseqSizeE : Expr :=
  -- 終わりのない列は Float の Infinity（`arith_seq_size`。Float が絡んでも、幅が負でも Infinity）
  .ite (.isA (aseqAt 2) "NilClass") (.binop .div (.float 1 0) (.int 0)) <| .ite aseqAllIntE
    (.seq aseqLen1E
      (.ite (.binop .lt (.var aseqLenV) (.int 0)) (.int 0)
        (.ite (.andOp (aseqAt 4) (.binop .eq (.binop .add (aseqAt 1) (.binop .mul (aseqAt 3) (.var aseqLenV))) (aseqAt 2)))
          (.var aseqLenV) (.binop .add (.var aseqLenV) (.int 1)))))
    (.seq (.assign aseqLenV (.int 0))
      (.seq (.sendBlock .self aseqName [] [enumX] [enumX, enumY] (.assign aseqLenV (.binop .add (.var aseqLenV) (.int 1))))
        (.var aseqLenV)))

/-- `%aseq_first`（`arith_seq_first` の引数なし）: 幅が正で始まりが終わりより大きいか、幅が負で始まりが終わりより小さいなら nil、
ほかは始まり（Float の列でも、始まりが Integer なら Integer のまま。端を含まない `(1...1)` でも 1）。 -/
def aseqFirstE : Expr :=
  -- 終わりのない列は始まり
  .ite (.isA (aseqAt 2) "NilClass") (aseqAt 1) <| .ite (.orOp (.andOp (.binop .gt (aseqAt 3) (.int 0)) (.binop .gt (aseqAt 1) (aseqAt 2)))
              (.andOp (.binop .lt (aseqAt 3) (.int 0)) (.binop .lt (aseqAt 1) (aseqAt 2))))
    .nil (aseqAt 1)

/-- `%aseq_last(n)`（`arith_seq_last`。引数がなければ `%u`）。Float が絡むものは CRuby が Float の式で計算し、`each` の値と
食い違うことがある（`-1.step(-11.87, -4).last` は -9）ので意味論の対象外にする。どれも Integer なら:
`len_1 < 0` なら nil か `[]`。`last = 始まり + 幅 * len_1`、端を含まずに終わりと等しければ幅を1つ戻す（`(-16...-16).step(5).last` は
-21 になる。CRuby のとおり）。`n` は長さ（戻したなら `len_1`、ほかは `len_1 + 1`）で頭打ちにし、負なら ArgumentError。
値は `last - 幅 * n` から幅ずつ足した `n` 個。 -/
def aseqLastE : Expr :=
  -- 終わりのない列は RangeError（`arith_seq_last` の最初の検査）
  .ite (.isA (aseqAt 2) "NilClass") (.raiseC "RangeError" (.str "cannot get the last element of endless arithmetic sequence")) <|
  .ite (.notOp aseqAllIntE) (outOfModelE "ArithmeticSequence#last of a sequence with a Float")
    (.seq aseqLen1E
      (.ite (.binop .lt (.var aseqLenV) (.int 0)) (.ite (.var enumU) .nil (.arr []))
        (.seq (.assign aseqLastV (.binop .add (aseqAt 1) (.binop .mul (aseqAt 3) (.var aseqLenV))))
          (.seq (.assign aseqAdjV (.andOp (aseqAt 4) (.binop .eq (.var aseqLastV) (aseqAt 2))))
            (.seq (.ite (.var aseqAdjV) (.assign aseqLastV (.binop .sub (.var aseqLastV) (aseqAt 3))) .nil)
              (.ite (.var enumU) (.var aseqLastV)
                (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "ArithmeticSequence#last with a count that is not an Integer")
                  (.seq (.ite (.binop .gt (.var cmpA) (.ite (.var aseqAdjV) (.var aseqLenV) (.binop .add (.var aseqLenV) (.int 1))))
                          (.assign cmpA (.ite (.var aseqAdjV) (.var aseqLenV) (.binop .add (.var aseqLenV) (.int 1)))) .nil)
                    (.ite (.binop .lt (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.str "negative array size"))
                      (.seq (.assign enumR (.arr []))
                        (.seq (.assign aseqCurV (.binop .sub (.var aseqLastV) (.binop .mul (aseqAt 3) (.var cmpA))))
                          (.seq (.whileLoop (.binop .gt (.var cmpA) (.int 0))
                              (.seq (.assign aseqCurV (.binop .add (.var aseqCurV) (aseqAt 3)))
                                (.seq (enumPushE enumR (.var aseqCurV)) (.assign cmpA (.binop .sub (.var cmpA) (.int 1))))))
                            (.var enumR)))))))))))))

/-! ArithmeticSequence の `inspect`（docs/decisions/2026-12-21-aseq-inspect.md）

CRuby の `arith_seq_inspect` は、作ったときのメソッドの名前と、書いた引数をそのまま出す（`(1.step(10))`・`((1..5).%(2))`・
`(1.step(by: 2))`）。内部の配列は省いた引数を埋めた値なので、作るときに書き方の印（`@%form` の Symbol）を Enumerator に残す。 -/

/-- 書き方の印を Enumerator に残す内部のメソッドの名前と、印を入れるインスタンス変数。 -/
def aseqFormName : String := "%aseq_form"
def aseqFormIvar : String := "@%form"

/-- ArithmeticSequence を作る式（`num_step`・`range_step` のブロックなし）: 幅が数でなければ（NaN も）意味論の対象外、0（`0.0`・
`-0.0` を含む）なら ArgumentError「step can't be 0」、ほかは内部の配列を受け手にした Enumerator に書き方の印 `form` を残したもの。 -/
def aseqMakeE (b e s x form : Expr) : Expr :=
  .ite (.notOp (.orOp (.isA s "Integer") (.isA s "Float"))) (outOfModelE "step with a step that is not a number")
    (.ite (.binop .ne s s) (outOfModelE "step with a NaN step")
      (.ite (.binop .eq s (.int 0)) (.raiseC "ArgumentError" (.str "step can't be 0"))
        (.send (.new "Enumerator" [.arr [.self, b, e, s, x], .sym aseqName, .nil]) aseqFormName [form])))

/-- Integer・Float の `step` の2つ目の引数の既定値: 省いたら `%v` に true を入れて 1。 -/
def aseqOptStep : Expr := .seq (.assign enumV (.bool true)) (.int 1)

/-- Integer・Float の `step` の書き方の印（終わりを省いたか、幅を省いたか）。 -/
def aseqNumFormE : Expr := .ite (.var enumU) (.sym "step") (.ite (.var enumV) (.sym "step:e") (.sym "step:es"))

/-- Integer・Float のブロックなしの `step(limit, step = 1)`。終わりがない（`1.step`・`1.step(nil)`・`1.step(nil, s)`）なら
終わりが nil の ArithmeticSequence。終わりが数でない形は意味論の対象外。キーワード引数の形（`%step_kw`）は `primSendO` が
位置の引数にしてここに来る。 -/
def aseqNumMakeE : Expr :=
  .ite (.orOp (.var enumU) (.isA (.var cmpA) "NilClass")) (aseqMakeE .self .nil (.var cmpB) (.bool false) aseqNumFormE)
    (.ite (.notOp (.orOp (.isA (.var cmpA) "Integer") (.isA (.var cmpA) "Float"))) (outOfModelE "step with a limit that is not a number")
      (aseqMakeE .self (.var cmpA) (.var cmpB) (.bool false) aseqNumFormE))

/-- Range のブロックなしの `step(s = 1)`（CRuby 3.4 から、数の Range は幅を省くと 1）。 -/
def aseqRangeMakeE : Expr :=
  .seq (.ite (.var enumU) (.assign cmpA (.int 1)) .nil)
    (aseqMakeE (.send .self "begin" []) (.send .self "end" []) (.var cmpA) (.send .self "exclude_end?" [])
      (.ite (.var enumU) (.sym "step") (.sym "step:s")))

/-- `Range#%`（`harness/ast.rb` が `r % s` を内部の名前 `%range_mod` に読む。二項演算はヒープを持たないので、左辺が Range の
リテラルのときだけ）: `step(s)` の印を `%:s` にしたもの。 -/
def rangeModName : String := "%range_mod"

/-- `%aseq_form(t)`: ArithmeticSequence なら印 `t` を残す（String の Range の `step` などの Enumerator は何もしない）。自分を返す。 -/
def aseqFormE : Expr := .seq (.ite aseqP (.ivarSet aseqFormIvar (.var cmpA)) .nil) .self

/-! キーワード引数の step（docs/decisions/2026-12-04-endless-step.md） -/

/-- キーワード引数の `step(to: e, by: s)` を読んだ内部のメソッドの名前（`harness/ast.rb` が `%step_kw` の呼び出しにする。
引数はキーの Symbol と値を書いた順に並べたもの。キーは `to`・`by` だけで、重ならない）。 -/
def stepKwName : String := "%step_kw"

/-- `%step_kw` の引数から、位置の引数の `step(終わり, 幅)` にした組。`to:` がなければ終わりは nil（終わりがない）、
`by:` がないか nil なら幅は 1（CRuby の `num_step_check_fix_args`。位置の引数の nil の幅と違い、ブロックつきでも TypeError にならない）。 -/
def stepKwArgs : List Value → Option (Value × Value)
  | [.sym "to", t] => some (t, .int 1)
  | [.sym "by", b] => some (.nil, stepKwBy b)
  | [.sym "to", t, .sym "by", b] => some (t, stepKwBy b)
  | [.sym "by", b, .sym "to", t] => some (t, stepKwBy b)
  | _ => none
where
  stepKwBy : Value → Value
    | .nil => .int 1
    | b => b

/-- ブロックなしのキーワード引数の `step`（`%step_kw`。引数はキーの Symbol と値を書いた順に2組まで）。`stepKwArgs` と同じく、
`to:` がなければ終わりは nil、`by:` がないか nil なら幅は 1 にして、位置の引数の `step(終わり, 幅)` を呼ぶ
（ブロックつきは `blockSendO` が `stepKwArgs` で読む）。 -/
def stepKwE : Expr :=
  let isKey (x : Expr) (k : String) : Expr := .binop .eq x (.sym k)
  .ite (.notOp (.orOp (isKey (.var cmpA) "to") (isKey (.var cmpA) "by")))
    (outOfModelE "step with keywords other than to: and by:")
    (.seq (.assign "%lim" (.ite (isKey (.var cmpA) "to") (.var cmpB) (.ite (isKey (.var "%kc") "to") (.var "%kd") .nil)))
      (.seq (.assign "%by" (.ite (isKey (.var cmpA) "by") (.var cmpB) (.ite (isKey (.var "%kc") "by") (.var "%kd") .nil)))
        (.send (.send .self "step" [.var "%lim", .ite (.binop .eq (.var "%by") .nil) (.int 1) (.var "%by")]) aseqFormName
          -- 書き方の印（`by: nil` は CRuby が `by: ` と出し Spinel が省くので `?`）
          [.ite (.andOp (.orOp (isKey (.var cmpA) "by") (isKey (.var "%kc") "by")) (.binop .eq (.var "%by") .nil)) (.sym "?")
            (.ite (.binop .eq (.var "%kc") .nil) (.ite (isKey (.var cmpA) "to") (.sym "step:to") (.sym "step:by"))
              (.ite (isKey (.var cmpA) "to") (.sym "step:to,by") (.sym "step:by,to")))])))

/-- ArithmeticSequence を作るメソッドと、内部の配列のメソッドの表。 -/
def aseqMethods : Methods :=
  [enumMethod "Integer" "step" [cmpA, cmpB] [enumOptU, aseqOptStep] aseqNumMakeE,
   enumMethod "Float" "step" [cmpA, cmpB] [enumOptU, aseqOptStep] aseqNumMakeE,
   enumMethod "Integer" stepKwName [cmpA, cmpB, "%kc", "%kd"] [.nil, .nil] stepKwE,
   enumMethod "Float" stepKwName [cmpA, cmpB, "%kc", "%kd"] [.nil, .nil] stepKwE,
   enumMethod "Range" "step" [cmpA] [enumOptU] aseqRangeMakeE,
   enumMethod "Range" rangeModName [cmpA] [] (.send (.send .self "step" [.var cmpA]) aseqFormName [.sym "%:s"]),
   enumMethod "Enumerator" aseqFormName [cmpA] [] aseqFormE,
   enumMethod "Array" aseqName [] [] aseqEachE,
   enumMethod "Array" "%aseq_size" [] [] aseqSizeE,
   enumMethod "Array" "%aseq_first" [] [] aseqFirstE,
   enumMethod "Array" "%aseq_last" [cmpA] [enumOptU] aseqLastE]

/-! #### ArithmeticSequence でない Enumerator の `size`（docs/decisions/2026-12-07-enumerator-size.md）

CRuby の `Enumerator#size`（`enumerator_size`）は、Enumerator を作ったメソッドが `RETURN_SIZED_ENUMERATOR` で渡した関数を、
`size` を呼んだ時点の受け手で呼ぶ（受け手を書き換えたあとなら書き換えたあとの数）。関数を渡さない Enumerator は nil。 -/

/-- 正の無限大（`Float::INFINITY`）の式。 -/
def floatInfE : Expr := .binop .div (.float 1 0) (.int 0)

/-- `enum_size`: 受け手の `size`。Enumerator の受け手は Array・Range・Hash・Enumerator だけ（ファイルで定義したクラスの
Enumerable の本体はブロックなしで Enumerator を作らない）。Array・Hash は要素の数、Range は `range_size`、Enumerator は自分の `size`。 -/
def enumrRecvSizeE : Expr :=
  .ite (.orOp (.isA (.ivar enumrRecv) "Array") (.orOp (.isA (.ivar enumrRecv) "Hash")
      (.orOp (.isA (.ivar enumrRecv) "Range") (.isA (.ivar enumrRecv) "Enumerator"))))
    (.send (.ivar enumrRecv) "size" [])
    -- StringIO: Enumerable のメソッド（`map`・`each_entry` など）は `size`（バイト数）、`RETURN_ENUMERATOR` の `each_byte`・
    -- `each_codepoint` は nil（docs/decisions/2026-12-22-stringio-close-sides.md）
    (.ite (.isA (.ivar enumrRecv) "StringIO")
      (.ite (.orOp (.binop .eq (.ivar enumrMeth) (.sym "each_byte")) (.binop .eq (.ivar enumrMeth) (.sym "each_codepoint")))
        .nil (.send (.ivar enumrRecv) "size" []))
      (outOfModelE "Enumerator#size of an Enumerator of this receiver"))

/-- `range_reverse_size`（Range の `reverse_each` の Enumerator）。終わりが nil なら TypeError、始まりが Integer で終わりが数なら
`range_size` と同じ、始まりが nil で終わりが Integer なら Infinity、始まりが Float なら TypeError（終わりのクラスの名前）、
ほか（String）は nil。 -/
def rangeRevSizeE : Expr :=
  let cant (x : Expr) : Expr :=
    .raiseC "TypeError" (.interp [.str "can't iterate from ", .ite (.isA x "Integer") (.str "Integer")
      (.ite (.isA x "Float") (.str "Float") (.ite (.isA x "NilClass") (.str "NilClass") (.str "String")))])
  .seq (.assign enumS (.send (.ivar enumrRecv) "begin" []))
    (.seq (.assign enumL (.send (.ivar enumrRecv) "end" []))
      (.ite (.isA (.var enumL) "NilClass") (cant (.var enumL))
        (.ite (.isA (.var enumS) "Integer") (.send (.ivar enumrRecv) "size" [])
          (.ite (.isA (.var enumS) "NilClass")
            (.ite (.isA (.var enumL) "Integer") floatInfE (cant (.var enumL)))
            (.ite (.isA (.var enumS) "Float") (cant (.var enumL)) .nil)))))

/-- `enum_each_slice_size`: 受け手の数 `%s` が nil なら nil、Infinity ならそのまま、Integer なら `n` で割って切り上げ。 -/
def enumrSliceSizeE : Expr :=
  .ite (.isA (.var enumS) "NilClass") .nil
    (.ite (.isA (.var enumS) "Integer")
      (.binop .div (.binop .add (.var enumS) (.binop .sub (.ivar enumrArg) (.int 1))) (.ivar enumrArg))
      (.ite (.binop .eq (.var enumS) floatInfE) (.var enumS) (outOfModelE "Enumerator#size of each_slice with a Float size")))

/-- `enum_each_cons_size`: 受け手の数 `%s` が nil なら nil、ほかは `%s + (1 - n)` を 0 で下から押さえたもの（Infinity はそのまま）。 -/
def enumrConsSizeE : Expr :=
  .ite (.isA (.var enumS) "NilClass") .nil
    (.seq (.assign enumR (.binop .add (.var enumS) (.binop .sub (.int 1) (.ivar enumrArg))))
      (.ite (.binop .lt (.var enumR) (.int 0)) (.int 0) (.var enumR)))

/-- 0 で下から押さえた `e`（`ruby_num_interval_step_size` の Integer の場合）。 -/
def nonNegE (e : Expr) : Expr := .seq (.assign enumR e) (.ite (.binop .lt (.var enumR) (.int 0)) (.int 0) (.var enumR))

/-- ArithmeticSequence でない Enumerator の `size`（覚えたメソッドの名前で分ける）。
- chunk・chunk_while・slice_when・String の Range の `step`、String の `upto`・`each_line`・`gsub`: nil（大きさの関数を渡さない）
- `times`（`int_dotimes_size`）: 負なら 0。`upto`・`downto`（`int_upto_size`・`int_downto_size`）: 端の差 + 1 を 0 で押さえたもの。
  端が Integer でない形は意味論の対象外
- `each_char`: 文字の数（StringIO なら nil）。`each_slice(n)`・`each_cons(n)`: 受け手の数から求める
- `reverse_each`: Range なら `range_reverse_size`、ほかは受け手の数
- ほか（`each`・`map`・`with_index` など）: 受け手の数（`enum_size`・`ary_enum_length`・`hash_enum_size`・`range_enum_size`・
  `enumerator_enum_size`） -/
def enumrPlainSizeE : Expr :=
  .caseWhen (.ivar enumrMeth)
    [[.sym "%chunk_y", .sym "%chunk_while_y", .sym "%slice_when_y", .sym "step", .sym "each_line", .sym "gsub",
      .sym "gsub!", .sym "%sio_lines"],
     [.sym "times"], [.sym "upto"],
     [.sym "downto"], [.sym "each_char"], [.sym "each_slice"], [.sym "each_cons"], [.sym "reverse_each"],
     [.sym "%lazy_y", .sym "%lazy_y2", .sym "%lazy_eager"]]
    [.nil,
     .ite (.binop .lt (.ivar enumrRecv) (.int 0)) (.int 0) (.ivar enumrRecv),
     .ite (.isA (.ivar enumrRecv) "String") .nil
       (.ite (.isA (.ivar enumrArg) "Integer")
         (nonNegE (.binop .add (.binop .sub (.ivar enumrArg) (.ivar enumrRecv)) (.int 1)))
         (outOfModelE "Enumerator#size of upto with a limit that is not an Integer")),
     .ite (.isA (.ivar enumrArg) "Integer")
       (nonNegE (.binop .add (.binop .sub (.ivar enumrRecv) (.ivar enumrArg)) (.int 1)))
       (outOfModelE "Enumerator#size of downto with a limit that is not an Integer"),
     .ite (.isA (.ivar enumrRecv) "StringIO") .nil (.send (.ivar enumrRecv) "length" []),
     .seq (.assign enumS enumrRecvSizeE) enumrSliceSizeE,
     .seq (.assign enumS enumrRecvSizeE) enumrConsSizeE,
     .ite (.isA (.ivar enumrRecv) "Range") rangeRevSizeE enumrRecvSizeE,
     -- Lazy の段と `eager`（CRuby は段ごとに大きさを求める。docs/decisions/2026-12-15-enumerator-lazy-two.md）
     outOfModelE "Enumerator#size of an Enumerator::Lazy or its eager",
     enumrRecvSizeE]

/-- `Enumerator#size`: ArithmeticSequence なら `%aseq_size`、ほかは `enumrPlainSizeE`（それまでは意味論の対象外）。 -/
def enumrSizeE : Expr := .ite aseqP (.send (.ivar enumrRecv) "%aseq_size" []) enumrPlainSizeE

/-- Enumerator の、ArithmeticSequence だけが持つメソッド（ほかの Enumerator では意味論の対象外。`size` はほかの Enumerator も）と `first`。 -/
def enumrAseqMethods : Methods :=
  [enumMethod "Enumerator" "size" [] [] enumrSizeE,
   -- ArithmeticSequence の引数なしの `first` は自分の式、ほかは Enumerable#first
   enumMethod "Enumerator" "first" [cmpA] [enumOptU]
     (.ite (.andOp aseqP (.var enumU)) (.send (.ivar enumrRecv) "%aseq_first" [])
       ((enumFirstM "Enumerator" "first").body.eachTo "%each_pack")),
   enumMethod "Enumerator" "last" [cmpA] [enumOptU]
     (aseqOrE "last" (.ite (.var enumU) (.send (.ivar enumrRecv) "%aseq_last" [])
       (.send (.ivar enumrRecv) "%aseq_last" [.var cmpA]))),
   enumMethod "Enumerator" "begin" [] [] (aseqOrE "begin" (.send (.ivar enumrRecv) "[]" [.int 1])),
   enumMethod "Enumerator" "end" [] [] (aseqOrE "end" (.send (.ivar enumrRecv) "[]" [.int 2])),
   enumMethod "Enumerator" "step" [] [] (aseqOrE "step" (.send (.ivar enumrRecv) "[]" [.int 3])),
   enumMethod "Enumerator" "exclude_end?" [] [] (aseqOrE "exclude_end?" (.send (.ivar enumrRecv) "[]" [.int 4])),
   enumMethod "Enumerator" "%restartable" [] [] enumrRestartableE,
   enumMethod "Enumerator" "%sym_ok" [] [] enumrSymOkE]

/-- `next_values`・`peek_values`（`enumerator_next_values`・`enumerator_peek_values`）: 値を2つ渡す Enumerator なら `next`（`peek`）の
まとめた配列の写し、ほかは値1つの配列。 -/
def enumrValuesE (f : String) : Expr :=
  .ite (.send .self "%two" []) (.send (.send .self f []) "dup" []) (.arr [.send .self f []])

/-- `Enumerator#with_object(memo)`（`enumerator_with_object`）: ブロックに値（2つならまとめた配列）と memo を渡し、memo を返す。
ブロックの値は覚えたメソッドに返るが、memo を返すので見えない。ブロックなしは `each_with_object` と同じ Enumerator。 -/
def enumrWithObjectE : Expr :=
  .ite .blockGiven
    (.seq (.sendBlock .self "%each_pack" [] [enumX] [enumX] (.yield [.var enumX, .var cmpA])) (.var cmpA))
    (enumrNewE "each_with_object" (.var cmpA))

/-- `Enumerator::Lazy#eager`（`harness/ast.rb` が Lazy の段の `eager` を `%lazy_eager` に読む）: ブロックなしは `%lazy_eager` を覚えた
Enumerator、ブロックつき（その Enumerator の `each`）は段の値を1つずつ（2つならまとめた配列で）渡す。 -/
def enumrLazyEagerE : Expr :=
  .ite .blockGiven (.sendBlock .self "%each_pack" [] [enumX] [enumX] (.yield [.var enumX]))
    -- StringIO の上の Lazy の段の Enumerator は、`next` で回し直すたびに StringIO のいまの位置から読み、覚えた番号の値とずれる
    -- （Lazy の段は作った所で使い切るので、外部イテレータになるのはこの Enumerator だけ）
    (.ite (.send .self "%sio_src" [])
      (outOfModelE "Enumerator::Lazy#eager over a StringIO (next would restart reading from the current position)")
      (enumrNewE lazyEagerName .nil))

/-- Enumerator のメソッド（Enumerable の本体の前に置き、同じ名前なら先に見つかる）。 -/
def enumrOwnMethods : Methods :=
  [enumrInitM,
   -- 外部イテレータ
   enumMethod "Enumerator" "%next_ok" [] [] enumrNextOkE,
   enumMethod "Enumerator" "%snap_ok" [cmpA] [] enumrSnapOkE,
   enumMethod "Enumerator" "next" [] [] enumrNextE,
   enumMethod "Enumerator" "peek" [] [] enumrFetchE,
   enumMethod "Enumerator" "rewind" [] [] enumrRewindE,
   enumMethod "Enumerator" "each" [] [] (enumrEachE false),
   enumMethod "Enumerator" "%each_pack" [] [] (enumrEachE true),
   enumMethod "Enumerator" "%two" [] [] enumrTwoE,
   enumMethod "Enumerator" "with_index" [cmpA] [enumOptU] (enumrWithIndexE (.ite (.var enumU) (.int 0) (.var cmpA))),
   -- 覚えたメソッドがブロックの値を使うもの（`map` など）でも、`with_index(0)` と同じ（それまでは意味論の対象外だった）
   enumMethod "Enumerator" "each_with_index" [] [] (enumrWithIndexE (.int 0)),
   -- `with_index(offset)` の Enumerator の `each { ... }` が呼ぶ（`enumrCallE`）。覚えたメソッドが
   -- ブロックの値を使うものでも同じ
   enumMethod "Enumerator" "%with_index_each" [cmpA] [] (enumrWithIndexE (.var cmpA)),
   -- docs/decisions/2026-12-15-enumerator-lazy-two.md
   enumMethod "Enumerator" "next_values" [] [] (enumrValuesE "next"),
   enumMethod "Enumerator" "peek_values" [] [] (enumrValuesE "peek"),
   enumMethod "Enumerator" "with_object" [cmpA] [] enumrWithObjectE,
   enumMethod "Enumerator" lazyEagerName [] [] enumrLazyEagerE,
   -- docs/decisions/2026-12-17-rationalize-eps.md
   enumMethod "Enumerator" "inspect" [] [] enumrInspectE,
   -- docs/decisions/2026-12-20-stringio-utf8.md
   enumMethod "Enumerator" "%sio_src" [] [] enumrSioSrcE,
   -- docs/decisions/2026-12-22-sort-enumerator-rest.md
   enumMethod "Enumerator" "feed" [cmpA] [] enumrFeedE,
   enumMethod "Enumerator" "%feed_ok" [] [] enumrFeedOkE,
   -- 覚えたメソッドが `gsub!` か（`lazyEE` が、段の値を文字列に書き戻さないように断る）
   enumMethod "Enumerator" "%gsub_bang" [] [] (.binop .eq (.ivar enumrMeth) (.sym "gsub!"))] ++
  enumrAseqMethods

/-- ブロックの要る本体の、ブロックがないときの枝を `mk`（Enumerator を作る式）にする。`enumNeedBlockE` の形と、
その前に `enumSizeArgE` の引数の検査がある形（`each_slice`・`each_cons`）をたどる。 -/
def Expr.withEnumr1 : Expr → Expr → Expr
  | .ite .blockGiven e _, mk => .ite .blockGiven e mk
  | e, _ => e

def Expr.withEnumr : Expr → Expr → Expr
  | .ite .blockGiven e _, mk => .ite .blockGiven e mk
  | .ite c t (.ite c2 t2 k), mk => .ite c t (.ite c2 t2 (k.withEnumr1 mk))
  | e, _ => e

/-- Enumerable の本体のうち、組み込みのクラスでブロックなしの呼び出しが Enumerator を返すようにするもの。 -/
def enumrWrapNames : List String :=
  ["map", "collect", "select", "filter", "find_all", "reject", "filter_map", "flat_map", "each_with_index", "each_slice",
   "each_cons", "each_with_object",
   -- Range・Hash の `reverse_each`（Array は自分の `aryReverseEachM`）
   "reverse_each",
   -- `min_by`・`max_by`（n つきも。docs/decisions/2026-12-15-enumerator-lazy.md）
   "min_by", "max_by",
   -- docs/decisions/2026-12-24-out-of-model.md
   "each_entry"]

/-- Enumerable の本体 `m`（組み込みのクラス `c` のもの）を、ブロックなしなら Enumerator を返すようにする。引数は `%a` の1つまで。 -/
def enumrWrapM (c : String) (m : MethodDef) : MethodDef :=
  match enumrWrapNames.find? (fun f => methodKey c f == m.name) with
  | some f => { m with body := m.body.withEnumr (enumrNewE f (if m.params.length ≥ 2 then .var cmpA else .nil)) }
  | none => m

/-- `cycle(n)`（CRuby 4.0.4 の `enum_cycle`。docs/decisions/2026-12-15-range-cycle-slice.md）: ブロックがなければ、`cycle` と n を覚えた
Enumerator（`RETURN_SIZED_ENUMERATOR` は引数を調べる前）。n を省くか nil なら終わらない（`%k = -1`）。n が 0 以下なら nil。
1周目は `each` の要素を `%s` にためながら `yield` し、ためた数が 0 なら nil。残りは `while (n < 0 || 0 < --n)` で `%s` を
前から `yield` する。値は nil。Integer でも nil でもない n（`NUM2LONG` の変換）は意味論の対象外。 -/
def enumCycleE : Expr :=
  .ite (.notOp .blockGiven) (enumrNewE "cycle" (.var cmpA))
    (.ite (.andOp (.notOp (.isA (.var cmpA) "NilClass")) (.notOp (.isA (.var cmpA) "Integer")))
      (outOfModelE "Enumerable#cycle with a non-Integer count")
      (.ite (.andOp (.isA (.var cmpA) "Integer") (.binop .le (.var cmpA) (.int 0))) .nil
        (enumSeqs [.assign enumK (.ite (.isA (.var cmpA) "NilClass") (.int (-1)) (.var cmpA)),
          .assign enumS (.arr []),
          enumEachE (.seq (enumPushE enumS (.var enumX)) (.yield [.var enumX])),
          .assign enumN (.send (.var enumS) "length" []),
          .ite (.binop .eq (.var enumN) (.int 0)) .nil
            (.seq (.whileLoop (.orOp (.binop .lt (.var enumK) (.int 0))
                  (.seq (.assign enumK (.binop .sub (.var enumK) (.int 1))) (.binop .lt (.int 0) (.var enumK))))
                (.seq (.assign enumI (.int 0))
                  (.whileLoop (.binop .lt (.var enumI) (.var enumN))
                    (.seq (.yield [.send (.var enumS) "[]" [.var enumI]]) (.assign enumI (.binop .add (.var enumI) (.int 1)))))))
              .nil)])))

/-- Enumerator のメソッドの表: 自分のメソッドと、`each` を `%each_pack` にした Enumerable の本体。組み込みのクラスと同じく、
ブロックの要る本体（`enumrWrapNames`）はブロックなしなら Enumerator を返す（`3.times.each_slice(2)`・`xs.each.map` など）。 -/
def enumrMethods : Methods :=
  enumrOwnMethods ++
    (enumerableMethods "Enumerator" ++ enumMoreMethods "Enumerator" false ++ enumZipMinmaxMethods "Enumerator" ++
      enumSliceWhenMethods "Enumerator" ++
      -- docs/decisions/2026-12-15-enumerator-lazy-two.md（値を2つ渡す Enumerator は `%each_pack` でまとめた配列を回す）
      [enumMethod "Enumerator" "cycle" [cmpA] [enumOptU] enumCycleE]).map (fun m =>
        let m' := enumrWrapM "Enumerator" { m with body := m.body.eachTo "%each_pack" }
        if enumValsNames.any (fun f => methodKey "Enumerator" f == m.name) then { m' with body := enumrValsE m'.body } else m')

/-- 組み込みのクラス `c` で、Enumerable の本体にない（自分で定義する）メソッドの、ブロックなしの呼び出しが作る Enumerator。
名前と覚えるメソッドの名前、引数を1つとるか。 -/
def enumrMakers : String → List (String × String × Bool)
  | "Array" => [("each", "each", false)]
  | "Range" => [("each", "each", false)]
  | "Hash" => [("each", "%each_assoc", false)]
  | "Integer" => [("times", "times", false), ("upto", "upto", true), ("downto", "downto", true)]
  | "String" => [("each_char", "each_char", false)]
  | _ => []

/-- Enumerator を作るメソッド。 -/
def enumrMakerM (c : String) : String × String × Bool → MethodDef
  | (f, g, a) => enumMethod c f (if a then [cmpA] else []) [] (enumrNewE g (if a then .var cmpA else .nil))

/-- ブロックなしの `s.upto(e)` は、`upto` を覚えた Enumerator（CRuby の `RETURN_ENUMERATOR`）。2つ目の引数（端を含まないか）を
渡す形は、引数の組を覚える `%upto_x`（docs/decisions/2026-12-22-sort-enumerator-rest.md）。 -/
def strUptoEnumrM : MethodDef :=
  enumMethod "String" "upto" [cmpA, cmpB] [enumOptU]
    (.ite (.var enumU) (enumrNewE "upto" (.var cmpA)) (enumrNewE "%upto_x" (.arr [.var cmpA, .var cmpB])))

/-- String の Range のブロックなしの `step(s)`（`harness/ast.rb` が `(r) % s` も同じ形に読む）は、`step` と幅を覚えた Enumerator
（CRuby の `range_step` の `RETURN_SIZED_ENUMERATOR`。ArithmeticSequence でない）。`dispatchO` が始まりが String の Range の `step` を
この名前で呼ぶ。幅を省いた形は意味論の対象外（Enumerator が覚える引数は1つ）。 -/
def strStepName : String := "%str_step"

def strStepEnumrM : MethodDef :=
  enumMethod "Range" strStepName [cmpA] [enumOptU]
    (.ite (.var enumU) (outOfModelE "String Range#step with no argument and no block") (enumrNewE "step" (.var cmpA)))

/-- ブロックなしの `s.each_line(sep)` は、`each_line` と区切りを覚えた Enumerator（CRuby 4.0.4 の `rb_str_each_line` の
`RETURN_SIZED_ENUMERATOR`。大きさの関数はないので `size` は nil）。区切りを省いたら `$/`（`"\n"`。spinelean の Ruby は `$/` を
書き換えない）を覚える（`each_line()` と `each_line("\n")` は同じ行に分ける）。docs/decisions/2026-12-16-struct-regexp-string-rest.md -/
def strEachLineEnumrM : MethodDef :=
  enumMethod "String" "each_line" [cmpA] [.str "\n"] (enumrNewE "each_line" (.var cmpA))

/-- ブロックなしの `s.gsub(pat)` が作る Enumerator のメソッドの名前（`strSendO` が呼ぶ。`gsub` は組み込みのメソッドなので、
表には `%` を含む別の名前で置く）。 -/
def strGsubEnumrName : String := "%gsub_enumr"

/-- ブロックなしの `s.gsub(pat)` は、`gsub` とパターンを覚えた Enumerator（CRuby 4.0.4 の `str_gsub` の `RETURN_ENUMERATOR`。
大きさの関数はないので `size` は nil）。回すと、当たったところを順にブロックに渡し、ブロックの値で置き換えた文字列を返す。
docs/decisions/2026-12-16-string-to-c-sub-block.md -/
def strGsubEnumrM : MethodDef :=
  enumMethod "String" strGsubEnumrName [cmpA] [] (enumrNewE "gsub" (.var cmpA))

/-- ブロックなしの `s.gsub!(pat)`（書き換えできる String だけ。`strRefSendO` が呼ぶ）も同じ（CRuby 4.0.4 の `rb_str_gsub_bang`）。
docs/decisions/2026-12-22-string-block-more.md -/
def strGsubBangEnumrName : String := "%gsub_bang_enumr"

def strGsubBangEnumrM : MethodDef :=
  enumMethod "String" strGsubBangEnumrName [cmpA] [] (enumrNewE "gsub!" (.var cmpA))

/-- Integer・String の Enumerator を作るメソッドの表（Array・Range・Hash は `builtinEnumMethods`）。 -/
def enumrPrimMethods : Methods :=
  (enumrMakers "Integer").map (enumrMakerM "Integer") ++ (enumrMakers "String").map (enumrMakerM "String") ++ [strUptoEnumrM,
    strEachLineEnumrM, strGsubEnumrM, strGsubBangEnumrM]

/-! ### 組み込みのクラスの Enumerable（docs/decisions/2026-12-02-builtin-enum.md）

CRuby の Array・Range・Hash は Enumerable を include していて、自分で定義しないメソッド（`sort_by`・`group_by`・`tally` など）は
Enumerable の本体が `each` を呼んで動く。`include Enumerable` したクラスに写した本体（`enumerableMethods`・
`enumMoreMethods`）を、クラス名を `Array`・`Range`・`Hash` にしてそのまま使う。組み込みの `each` を呼ぶので、
新しい評価の規則は要らない。呼び出しは `dispatchO`・`blockDispatchO` が、組み込みのメソッドが扱わない名前（`enumFallback`）のときに
`Array#sort_by` などの名前で `invokeO` に渡し、`invokeO` はメソッド表になければこの表（`builtinEnumTable`）から探す。

- Array・Range・Hash が自分で定義していて、Enumerable の本体と挙動が違うメソッドは使わない（Array の `to_a`・`to_h`・`take_while`・
  `reverse_each`・ブロックつきの `uniq`、Range の `first(n)`・`count(x)`、Hash の `to_h` など）
- Hash の `each` は、Enumerable の本体からはキーと値の組の新しい配列 `[k, v]` を1つ渡す（CRuby の `each_pair_i` が `rb_assoc_new` で
  作る）。Hash に使う本体では `self.each { ... }` を内部のメソッド `self.%each_assoc { ... }` に置き換える（`Expr.assocEach`。
  `blockSendO` の `hashAssocBlk`） -/

/-- Hash の Enumerable の本体が呼ぶ、組の配列を1つずつ渡す `each`（`%` を含むので Ruby からは呼べない）。 -/
def enumAssocEach : String := "%each_assoc"

/-- Enumerable の本体の `self.each { ... }` を `self.%each_assoc { ... }` に置き換える。本体の中の `each` の呼び出しは、
`;`（`seq`）・`if`（`ite`）・レシーバつきの呼び出しのレシーバ（`sort` の `to_a`）の中にしかないので、そこだけをたどる。 -/
def Expr.assocEach : Expr → Expr
  | .sendBlock .self "each" args ps ls body => .sendBlock .self enumAssocEach args ps ls body
  | .seq a b => .seq a.assocEach b.assocEach
  | .ite c t e => .ite c t.assocEach e.assocEach
  | .send r f args => .send r.assocEach f args
  | e => e

/-- 組み込みのクラス `c` で、ブロックつきの呼び出しを Enumerable の本体に渡すメソッドの名前。 -/
def builtinEnumBlockNames : String → List String
  | "Array" => ["collect", "find_all", "filter_map", "partition", "take_while", "drop_while", "find", "detect", "find_index", "any?", "all?", "none?",
      "min_by", "max_by", "sort_by", "group_by", "each_cons", "flat_map", "collect_concat", "zip", "minmax", "minmax_by",
      -- Array#index・ブロックつきの delete・uniq
      "index", "delete", "uniq",
      -- Array#reverse_each（`aryReverseEachM`）
      "reverse_each",
      -- Array が自分で定義するブロックをとるメソッド（`aryBlockMethods`）
      "map!", "collect!", "select!", "filter!", "keep_if", "reject!", "delete_if", "each_index", "sort_by!", "rindex", "uniq!",
      "min", "max", "bsearch", "bsearch_index", "combination", "permutation",
      -- docs/decisions/2026-12-15-array-cycle-combination.md（`aryMoreMethods`）
      "cycle", "repeated_combination", "repeated_permutation", "to_h",
      -- docs/decisions/2026-12-13-array-rest.md（`aryRestMethods`）
      "one?", "grep", "grep_v", "each_entry", "rfind", "fill",
      chunkWhileName, sliceWhenName, chunkName, "%slice_before", "%slice_after",
      -- ブロックを覚える chunk などの本体と、組の配列のメソッド
      "%chunk_p", "%chunk_while_p", "%slice_when_p", "%chunk_y", "%chunk_while_y", "%slice_when_y",
      -- ArithmeticSequence の内部の配列
      aseqName,
      -- docs/decisions/2026-12-21-aseq-inspect.md（ブロックつきの `to_set`）
      "to_set",
      -- docs/decisions/2026-12-15-enumerator-lazy.md（Lazy の段の内部の配列）
      "%lazy_y", "%lazy_y2"]
  | "Range" => ["collect", "find_all", "filter_map", "partition", "take_while", "drop_while", "find", "detect", "find_index", "any?", "all?",
      "none?", "min_by", "max_by", "sort_by", "group_by", "uniq", "to_h", "each_slice", "each_cons", "flat_map", "collect_concat",
      "reverse_each", "zip", "minmax", "minmax_by", chunkWhileName, sliceWhenName, chunkName,
      "%chunk_p", "%chunk_while_p", "%slice_when_p",
      -- docs/decisions/2026-12-12-range-methods.md（`rangeMoreMethods`）
      "one?", "grep", "grep_v", "bsearch",
      -- docs/decisions/2026-12-13-range-minmax-n.md（`rangeMinM`・`rangeMaxM`・`enumEachEntryM`）
      "min", "max", "each_entry",
      -- docs/decisions/2026-12-14-builtin-enum-rest.md（ブロックつきの `sort`）
      "sort",
      -- docs/decisions/2026-12-15-range-cycle-slice.md
      "cycle", "%slice_before", "%slice_after",
      -- docs/decisions/2026-12-21-aseq-inspect.md（ブロックつきの `to_set`）
      "to_set"]
  | "Hash" => ["collect", "find_all", "filter_map", "partition", "take_while", "drop_while", "find", "detect", "find_index", "any?", "all?",
      "none?", "min_by", "max_by", "sort_by", "group_by", "uniq", "each_slice", "each_cons", "flat_map", "collect_concat",
      "reverse_each", "each_with_index", "each_with_object", "inject", "reduce", "zip", "minmax", "minmax_by",
      chunkWhileName, sliceWhenName, chunkName, "%chunk_p", "%chunk_while_p", "%slice_when_p",
      -- docs/decisions/2026-12-13-hash-enum-methods.md（`hashMoreMethods`）
      "one?", "grep", "grep_v", "each_entry", "each_key", "each_value", "transform_values", "transform_keys",
      "transform_values!", "transform_keys!",
      -- docs/decisions/2026-12-14-builtin-enum-rest.md（ブロックつきの `sort`）
      "sort",
      -- docs/decisions/2026-12-15-range-cycle-slice.md
      "%slice_before", "%slice_after",
      -- docs/decisions/2026-12-15-hash-rest.md
      "to_h", "cycle",
      -- docs/decisions/2026-12-21-aseq-inspect.md（ブロックつきの `to_set`）
      "to_set"]
  | _ => []

/-- 組み込みのクラス `c` で、ブロックなしの呼び出しを Enumerable の本体に渡すメソッドの名前。ブロックが要るものは、
本体が意味論の対象外にする（CRuby は Enumerator を返す）。 -/
def builtinEnumPlainNames : String → List String
  | "Array" => ["entries", "member?", "tally", "uniq", "take", "any?", "all?", "none?", "find_index", "index", "take_while", "drop_while",
      "collect", "find_all", "filter_map", "partition", "find", "detect", "min_by", "max_by", "sort_by", "group_by", "each_cons",
      "flat_map", "collect_concat", "zip", "minmax", "minmax_by",
      -- ブロックなしで Enumerator を返すもの
      "each", "map", "select", "filter", "reject", "each_with_index", "each_slice", "each_with_object",
      -- ブロックを覚える chunk などの Enumerator を作る
      "%chunk_e", "%chunk_while_e", "%slice_when_e",
      -- ArithmeticSequence の内部の配列
      "%aseq_size", "%aseq_first", "%aseq_last",
      -- ブロックなしの Array#reverse_each は Enumerator
      "reverse_each",
      -- docs/decisions/2026-12-13-array-rest.md（`aryRestMethods`）
      "one?", "grep", "grep_v",
      -- docs/decisions/2026-12-14-set.md
      "to_set",
      -- docs/decisions/2026-12-15-range-cycle-slice.md（パターンの `slice_before`・`slice_after`）
      "%slice_before", "%slice_after",
      -- docs/decisions/2026-12-15-enumerator-lazy.md（内部の配列のメソッド）
      "%lazy_e", "%by_n_to_a",
      -- docs/decisions/2026-12-15-array-cycle-combination.md（ブロックなしは Enumerator か `to_h`）
      "cycle", "combination", "permutation", "repeated_combination", "repeated_permutation", "to_h",
      -- docs/decisions/2026-12-24-out-of-model.md
      "each_index", "each_entry"]
  | "Range" => ["first", "last", "to_a", "entries", "tally", "uniq", "to_h", "take", "sort", "any?", "all?", "none?", "find_index",
      -- docs/decisions/2026-12-12-range-methods.md（`rangeMoreMethods`）
      "drop", "one?", "grep", "grep_v", "bsearch",
      "collect", "find_all", "filter_map", "partition", "take_while", "drop_while", "find", "detect", "min_by", "max_by", "sort_by", "group_by",
      "each_slice", "each_cons", "flat_map", "collect_concat", "reverse_each", "zip", "minmax", "minmax_by",
      -- ブロックなしで Enumerator を返すもの
      "each", "map", "select", "filter", "reject", "each_with_index", "each_with_object",
      "%chunk_e", "%chunk_while_e", "%slice_when_e",
      -- ブロックなしの `step` は ArithmeticSequence
      "step", "to_set",
      -- docs/decisions/2026-12-15-range-cycle-slice.md
      "cycle", "%slice_before", "%slice_after",
      -- docs/decisions/2026-12-21-aseq-inspect.md
      "%range_mod", "compact", "each_entry"]
  | "Hash" => ["each_entry", "to_a", "entries", "first", "take", "any?", "all?", "none?", "find_index",
      "collect", "find_all", "filter_map", "partition", "take_while", "drop_while", "find", "detect", "min_by", "max_by", "sort_by", "group_by",
      "uniq", "each_slice", "each_cons", "flat_map", "collect_concat", "reverse_each", "each_with_index", "each_with_object", "zip", "minmax", "minmax_by",
      -- ブロックなしで Enumerator を返す
      "each", "%chunk_e", "%chunk_while_e", "%slice_when_e",
      -- docs/decisions/2026-12-13-hash-enum-methods.md（`hashMoreMethods` と Enumerable の本体の `min`・`max`）
      "drop", "one?", "grep", "grep_v", "min", "max",
      -- docs/decisions/2026-12-14-minmax-n-hash-sort.md（ブロックなしの `sort` は `to_a.sort`）
      "sort", "to_set",
      -- docs/decisions/2026-12-15-range-cycle-slice.md
      "%slice_before", "%slice_after",
      -- docs/decisions/2026-12-15-hash-rest.md（ブロックなしの `cycle` は Enumerator、`transform_keys!(map)`）
      "cycle", "transform_keys!",
      -- docs/decisions/2026-12-20-array-keys.md（組の配列 `[k, v]` を数える）
      "tally"]
  | _ => []

/-- 組み込みのクラス `c` のメソッド `f` の呼び出し（`blk` はブロックつきか）を Enumerable の本体に渡すか。 -/
def enumFallback (c f : String) (blk : Bool) : Bool :=
  (if blk then builtinEnumBlockNames c else builtinEnumPlainNames c).contains f

/-- Integer の Range のブロックなしの `min(n)`・`max(n)`（引数があるとき）を Range の本体（`rangeMinM`・`rangeMaxM`）に渡すか。
引数のない `min`・`max` は `evalSend`（`rangeMin`・`rangeMax`）のまま。 -/
@[simp] def rangeNArg (f : String) (vs : List Value) : Bool :=
  (f == "min" || f == "max") && !vs.isEmpty

/-- Float の Range のブロックなしの呼び出しを Enumerable の本体に渡すか（Integer の Range と同じ）。`minmax` も
渡すようにした（Range の `minmax` の本体は CRuby の `range_minmax` と同じ `[self.min, self.max]` で、繰り返さない）。 -/
def frangeFallback (hi : RangeEnd) (f : String) : Bool :=
  -- 終わりのない Range の `to_a`・`entries` は RangeError（`frangeSend`）
  enumFallback "Range" f false && !(hi = .nil && (f = "to_a" || f = "entries"))

/-- 端が Integer か（始まりのない Range の `reverse_each`）。 -/
def RangeEnd.isInt : RangeEnd → Bool
  | .int _ => true
  | _ => false

/-- Float の Range のブロックつきの呼び出しを Enumerable の本体に渡すか。Integer の Range と同じものに加え、始まりが
Integer で終わりが Float の Range（`1..2.5`）なら、Integer の Range が組み込みで繰り返すメソッド（`each` は除く。
`rangeIterBlockNames`）も本体に渡す。本体は `each`（`stepMoreO` の `frangeNext`）で Integer を渡す（CRuby の Range は `each`
のほかを Enumerable から受け継ぐ）。 -/
def frangeBlockFallback (lo hi : RangeEnd) (f : String) : Bool :=
  -- 始まりのない Range の終わりが Integer か、終わりのない Range の `reverse_each` は本体に渡さない（`stepMoreO`）
  !(f == "reverse_each" && (hi.isNil || (lo.isNil && hi.isInt))) &&
  (enumFallback "Range" f true ||
    -- String の Range も `each` のほかは本体に渡す（本体は `each`（`srangeEachO`）で文字列を渡す）
    (match lo with | .int _ | .str _ => f != "each" && rangeIterBlockNames.contains f | _ => false))

/-- Array の `take_while`・`drop_while` の本体（CRuby 4.0.4 の array.c の `rb_ary_take_while`・`rb_ary_drop_while`）:
先頭から順にブロックを呼び、値が truthy でない最初の添字 `%i` で止め、**最後に** いまの配列から `%take`（`0...%i`）か
`%drop`（`%i` から後ろ）で切り出す。Enumerable の本体と違い、ブロックが配列を書き換えると結果が変わる（切り出すのは最後）。 -/
def aryWhileBody (f g : String) : Expr :=
  enumNeedBlockE f (.seq (.assign enumI (.int 0))
    (.seq (enumEachE (.ite (.yield [.var enumX]) (.assign enumI (.binop .add (.var enumI) (.int 1))) (.brk .nil)))
      (.send .self g [.var enumI])))

/-- Array#index（CRuby 4.0.4 では `find_index` と同じ `rb_ary_index`）。本体は Enumerable#find_index と同じ
（`enumFindIndexE`。値を渡す形は `x == obj`、ブロックの形はブロックの値で決める）。 -/
def aryIndexM : MethodDef := enumMethod "Array" "index" [cmpA] [enumOptU] enumFindIndexE

/-- ブロックつきの Array#delete（`rb_ary_delete`）: `e == x` の要素がなければブロックに `x` を渡してその値を返す。
あればブロックを呼ばずに取り除く（ブロックなしの `delete` は `arraySendO`。比べ方は `include?` と同じ）。 -/
def aryDeleteBlkM : MethodDef :=
  enumMethod "Array" "delete" [cmpA] [] (.ite (.send .self "include?" [.var cmpA]) (.send .self "delete" [.var cmpA])
    (.yield [.var cmpA]))

/-- Array#uniq（`rb_ary_uniq`）: 長さが1以下なら（ブロックを呼ばずに）写しを返す。ほかは Enumerable#uniq と同じ本体。 -/
def aryUniqM : MethodDef :=
  enumMethod "Array" "uniq" [] [] (.ite (.binop .le (.send .self "length" []) (.int 1)) (.send .self "%drop" [.int 0]) enumUniqE)

/-- Array#reverse_each の繰り返し（CRuby 4.0.4 の `rb_ary_reverse_each`）: 添字 `%j` を長さから始め、1 減らしてから
`self[%j]` を渡す。渡したあとで配列が `%j` より短くなっていたら、`%j` を新しい長さにする（ブロックが配列を縮めても、
範囲の外を読まずに新しい終わりから続ける）。self を返す。 -/
def aryRevEachE : Expr :=
  .seq (.assign enumJ (.send .self "length" []))
    (.seq (.whileLoop (.binop .gt (.var enumJ) (.int 0))
        (.seq (.assign enumJ (.binop .sub (.var enumJ) (.int 1)))
          (.seq (.yield [.send .self "[]" [.var enumJ]])
            (.ite (.binop .lt (.send .self "length" []) (.var enumJ)) (.assign enumJ (.send .self "length" [])) .nil))))
      .self)

/-- Array#reverse_each。ブロックがなければ `reverse_each` を覚えた Enumerator。 -/
def aryReverseEachM : MethodDef :=
  enumMethod "Array" "reverse_each" [] [] (.ite .blockGiven aryRevEachE (enumrNewE "reverse_each" .nil))

/-- Array が自分で定義する `take_while`・`drop_while`。Enumerable の本体より先に置く。 -/
def aryWhileMethods : Methods :=
  [enumMethod "Array" "take_while" [] [] (aryWhileBody "take_while" "%take"),
   enumMethod "Array" "drop_while" [] [] (aryWhileBody "drop_while" "%drop"),
   aryIndexM, aryDeleteBlkM, aryUniqM, aryReverseEachM]

/-! ### Array のブロックをとるメソッドの続き（docs/decisions/2026-12-12-array-block-methods.md）

CRuby 4.0.4 の array.c と同じ手順を、添字 `%i` で配列をその都度読む繰り返しで書く（ブロックが配列を書き換えても
CRuby と同じところを読む）。ブロックなしの呼び出し（CRuby は Enumerator を返す）は意味論の対象外。 -/

/-- `x += 1`。 -/
def aryIncE (x : String) : Expr := .assign x (.binop .add (.var x) (.int 1))

/-- `self[i]`。 -/
def arySelfAtE (i : Expr) : Expr := .send .self "[]" [i]

/-- Array#map!・collect!（`rb_ary_collect_bang`）: 添字ごとに `self[i] = yield(self[i])`。self を返す。 -/
def aryMapBangE (f : String) : Expr :=
  enumNeedBlockE f (.seq (.assign enumI (.int 0))
    (.seq (.whileLoop (.binop .lt (.var enumI) (.send .self "length" []))
        (.seq (.send .self "[]=" [.var enumI, .yield [arySelfAtE (.var enumI)]]) (aryIncE enumI)))
      .self))

/-- `select!`・`reject!` の後始末（`select_bang_ensure`）: 調べた数 `%i` と残した数 `%j` から、ブロックが途中で抜けても
まだ調べていない要素（`%i` から後ろ）を `%j` の後ろに詰め、長さを `%j` ＋ 残りの数にする。 -/
def aryKeepEnsureE : Expr :=
  .seq (.assign enumN (.send .self "length" []))
    (.ite (.andOp (.binop .lt (.var enumJ) (.var enumN)) (.binop .lt (.var enumJ) (.var enumI)))
      (.ite (.binop .lt (.var enumI) (.var enumN))
        (.seq (.assign enumK (.var enumI))
          (.seq (.whileLoop (.binop .lt (.var enumK) (.var enumN))
              (.seq (.send .self "[]=" [.binop .sub (.binop .add (.var enumJ) (.var enumK)) (.var enumI), arySelfAtE (.var enumK)])
                (aryIncE enumK)))
            (.send .self "pop" [.binop .sub (.var enumI) (.var enumJ)])))
        (.send .self "pop" [.binop .sub (.var enumN) (.var enumJ)]))
      .nil)

/-- `select!`（`keep` が true）・`reject!`（false）の本体（`select_bang_i`・`reject_bang_i` と `select_bang_ensure`）:
ブロックの値が `keep` と同じ真偽の要素を前に詰めていく。何も除かなければ nil、除いたら self。 -/
def aryKeepE (f : String) (keep : Bool) : Expr :=
  let kept : Expr := .seq (.ite (.binop .ne (.var enumI) (.var enumJ)) (.send .self "[]=" [.var enumJ, .var enumX]) .nil) (aryIncE enumJ)
  enumNeedBlockE f (.seq (.assign enumI (.int 0)) (.seq (.assign enumJ (.int 0))
    (.ensure
      (.seq (.whileLoop (.binop .lt (.var enumI) (.send .self "length" []))
          (.seq (.assign enumX (arySelfAtE (.var enumI)))
            (.seq (if keep then .ite (.yield [.var enumX]) kept .nil else .ite (.yield [.var enumX]) .nil kept) (aryIncE enumI))))
        (.ite (.binop .eq (.var enumI) (.var enumJ)) .nil .self))
      aryKeepEnsureE)))

/-- Array#each_index（`rb_ary_each_index`）: 添字を渡す。self を返す。 -/
def aryEachIndexE : Expr :=
  .ite .blockGiven (.seq (.assign enumI (.int 0))
    (.seq (.whileLoop (.binop .lt (.var enumI) (.send .self "length" [])) (.seq (.yield [.var enumI]) (aryIncE enumI))) .self))
    (enumrNewE "each_index" .nil)

/-- Array#sort_by!（`rb_ary_sort_by_bang`）: 長さが 2 以上なら `sort_by` の結果で置き換える。self を返す。 -/
def arySortByBangE : Expr :=
  enumNeedBlockE "sort_by!" (.seq (.ite (.binop .gt (.send .self "length" []) (.int 1))
      (.send .self "replace" [.sendBlock .self "sort_by" [] [enumX] [enumX] (.yield [.var enumX])]) .nil) .self)

/-- ブロックつきの Array#rindex（`rb_ary_rindex`）: 後ろから渡し、真になった添字を返す。渡したあとで配列が添字より短く
なっていたら、添字を新しい長さにする。値の引数があればブロックを使わずに値で探す。 -/
def aryRindexE : Expr :=
  .ite (.var enumU)
    (.seq (.assign enumI (.send .self "length" [])) (.seq (.assign enumR .nil)
      (.seq (.whileLoop (.binop .gt (.var enumI) (.int 0))
          (.seq (.assign enumI (.binop .sub (.var enumI) (.int 1)))
            (.ite (.yield [arySelfAtE (.var enumI)]) (.seq (.assign enumR (.var enumI)) (.brk .nil))
              (.ite (.binop .gt (.var enumI) (.send .self "length" [])) (.assign enumI (.send .self "length" [])) .nil))))
        (.var enumR))))
    (.send .self "rindex" [.var cmpA])

/-- ブロックつきの Array#uniq!（`rb_ary_uniq_bang` と `ary_make_hash_by`）: 長さが1以下なら（ブロックを呼ばずに）nil。
ほかはブロックの値を Hash のキーにして最初の要素を集め、数が変わらなければ nil、変われば集めたもので置き換えて self。 -/
def aryUniqBangE : Expr :=
  .ite (.binop .le (.send .self "length" []) (.int 1)) .nil
    (.seq (.assign enumS (.hash [.nil])) (.seq (.assign enumR (.arr [])) (.seq (.assign enumI (.int 0))
      (.seq (.whileLoop (.binop .lt (.var enumI) (.send .self "length" []))
          (.seq (.assign enumX (arySelfAtE (.var enumI)))
            (.seq (.assign enumY (.yield [.var enumX]))
              (.seq (.ite (.send (.var enumS) "key?" [.var enumY]) .nil
                  (.seq (.send (.var enumS) "[]=" [.var enumY, .bool true]) (enumPushE enumR (.var enumX))))
                (aryIncE enumI)))))
        (.ite (.binop .eq (.send .self "length" []) (.send (.var enumR) "length" [])) .nil
          (.send .self "replace" [.var enumR]))))))

/-- ブロックつきの Array#min・max（`rb_ary_min`・`rb_ary_max`）: 最初の要素を `%r` に入れ、次からは `yield(x, %r)` を
`rb_cmpint` で符号にして `op` と 0 を比べ、成り立てば入れ替える。ブロックの値が nil なら ArgumentError（`rb_cmperr(x, %r)`）。
数の引数（nil でないもの）は意味論の対象外（`rb_nmin_run`）。 -/
def aryMinMaxBlkE (f : String) (op : BinOp) : Expr :=
  .ite (.notOp (.orOp (.var enumU) (.isA (.var cmpA) "NilClass"))) (outOfModelE s!"Array#{f} with a count and a block")
    (.seq (.assign enumF (.bool true)) (.seq (.assign enumR .nil) (.seq (.assign enumI (.int 0))
      (.seq (.whileLoop (.binop .lt (.var enumI) (.send .self "length" []))
          (.seq (.assign enumX (arySelfAtE (.var enumI)))
            (.seq (.ite (.var enumF) (.seq (.assign enumF (.bool false)) (.assign enumR (.var enumX)))
                (.seq (.assign cmpVar (.yield [.var enumX, .var enumR]))
                  (.ite (.isA (.var cmpVar) "NilClass")
                    (.raiseC "ArgumentError" (.interp [.str "comparison of ", cmpClassE "Array" (.var enumX), .str " with ",
                      cmpReprE "Array" (.var enumR), .str " failed"]))
                    (.ite (.binop op (cmpIntE (.var cmpVar)) (.int 0)) (.assign enumR (.var enumX)) .nil))))
              (aryIncE enumI))))
        (.var enumR)))))

/-- Array#bsearch_index の本体（`rb_ary_bsearch_index`）: `%l`〜`%n` を半分にしていく。ブロックの値が 0（Integer、または
`<=> 0` が 0 の Float）なら真ん中の添字、true なら「見つけた」印 `%f` を立てて左へ、false・nil なら右へ、Integer・Float は
符号で決める（負なら左）。Float の `<=> 0` が nil なら ArgumentError、ほかの値は TypeError。 -/
def aryBsearchIdxE : Expr :=
  let goLeft : Expr := .assign enumS (.bool true)
  let goRight : Expr := .assign enumS (.bool false)
  let found : Expr := .seq (.assign enumR (.var enumK)) (.brk .nil)
  .seq (.assign enumL (.int 0)) (.seq (.assign enumN (.send .self "length" [])) (.seq (.assign enumF (.bool false))
    (.seq (.assign enumR .nil)
      (.seq (.whileLoop (.binop .lt (.var enumL) (.var enumN))
          (.seq (.assign enumK (.binop .add (.var enumL) (.binop .div (.binop .sub (.var enumN) (.var enumL)) (.int 2))))
            (.seq (.assign enumY (.yield [arySelfAtE (.var enumK)]))
              (.seq
                (.ite (.isA (.var enumY) "Integer")
                  (.ite (.binop .eq (.var enumY) (.int 0)) found (.assign enumS (.binop .lt (.var enumY) (.int 0))))
                  (.ite (.isA (.var enumY) "TrueClass") (.seq (.assign enumF (.bool true)) goLeft)
                    (.ite (.notOp (.var enumY)) goRight
                      (.ite (.isA (.var enumY) "Float")
                        (cmpChkE "Array" (.var enumY) (.int 0) (.str "Float")
                          (.ite (.binop .eq (.var cmpVar) (.int 0)) found
                            (.ite (.binop .gt (.var cmpVar) (.int 0)) goRight goLeft)))
                        (.raiseC "TypeError" (.interp [.str "wrong argument type ", cmpClassE "Array" (.var enumY),
                          .str " (must be numeric, true, false or nil)"]))))))
                (.ite (.var enumS) (.assign enumN (.var enumK)) (.assign enumL (.binop .add (.var enumK) (.int 1))))))))
        (.ite (.notOp (.isA (.var enumR) "NilClass")) (.var enumR) (.ite (.var enumF) (.var enumL) .nil))))))

/-- Array#bsearch（`rb_ary_bsearch`）: `bsearch_index` の添字の要素。 -/
def aryBsearchE : Expr :=
  .seq (.assign enumE3 aryBsearchIdxE) (.ite (.isA (.var enumE3) "Integer") (arySelfAtE (.var enumE3)) (.var enumE3))

/-- `yield` に渡す、写し `%h` の添字の配列 `%s` の `from` 番目から `%l` 個の要素の新しい配列（`yield_indexed_values`）。 -/
def aryYieldPickedE (frm : Int) : Expr :=
  .seq (.assign enumMx (.arr [])) (.seq (.assign enumMn (.int 0))
    (.seq (.whileLoop (.binop .lt (.var enumMn) (.var enumL))
        (.seq (enumPushE enumMx (.send (.var enumH) "[]" [.send (.var enumS) "[]" [.binop .add (.var enumMn) (.int frm)]]))
          (aryIncE enumMn)))
      (.yield [.var enumMx])))

/-- `combination(n)`・`permutation(n)` で n が 0 か 1 のとき（CRuby はその場の配列を読む）。どちらでもなければ `k`。 -/
def aryPickSmallE (k : Expr) : Expr :=
  .ite (.binop .eq (.var enumL) (.int 0)) (.yield [.arr []])
    (.ite (.binop .eq (.var enumL) (.int 1))
      (.seq (.assign enumI (.int 0)) (.whileLoop (.binop .lt (.var enumI) (.send .self "length" []))
        (.seq (.yield [.arr [arySelfAtE (.var enumI)]]) (aryIncE enumI))))
      k)

/-- Array#combination(n)（`rb_ary_combination` と `combinate0`）: 写し `%h` の添字の組を辞書順に作って渡す。`%s` は
`stack`（`%s[0] = -1`）、`%k` は `lev`。n が負か長さより大きければ渡さない。self を返す。ブロックがなければ、n を覚えた
Enumerator（n が Integer でないときは先に意味論の対象外）。 -/
def aryCombinationE : Expr :=
  -- do { if (lev == 0) return; stack[lev--]++; } while (stack[lev+1]+n == len+lev+1);
  let stepDown : Expr := .ite (.binop .eq (.var enumK) (.int 0)) (.seq (.assign enumF (.bool false)) (.assign enumE3 (.bool true)))
    (enumSeqs [.send (.var enumS) "[]=" [.var enumK, .binop .add (.send (.var enumS) "[]" [.var enumK]) (.int 1)],
      .assign enumK (.binop .sub (.var enumK) (.int 1)),
      .assign enumF (.binop .eq (.binop .add (.send (.var enumS) "[]" [.binop .add (.var enumK) (.int 1)]) (.var enumL))
        (.binop .add (.binop .add (.var enumN) (.var enumK)) (.int 1)))])
  let loop : Expr := .whileLoop (.bool true) (enumSeqs [
    aryIncE enumK,
    .whileLoop (.binop .lt (.var enumK) (.var enumL))
      (.seq (.send (.var enumS) "[]=" [.binop .add (.var enumK) (.int 1), .binop .add (.send (.var enumS) "[]" [.var enumK]) (.int 1)])
        (aryIncE enumK)),
    aryYieldPickedE 1,
    .assign enumF (.bool true), .assign enumE3 (.bool false),
    .whileLoop (.var enumF) stepDown,
    .ite (.var enumE3) (.brk .nil) .nil])
  let general : Expr := enumSeqs [
    .assign enumH (.send .self "%drop" [.int 0]),
    .assign enumS (.arr [.int (-1)]), .assign enumJ (.int 0),
    .whileLoop (.binop .lt (.var enumJ) (.var enumL)) (.seq (enumPushE enumS (.int 0)) (aryIncE enumJ)),
    .assign enumK (.int 0), loop]
  -- `NUM2LONG` は Enumerator を返す前
  .ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "Array#combination with a non-Integer size")
  <| .ite (.notOp .blockGiven) (enumrNewE "combination" (.var cmpA)) (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "Array#combination with a non-Integer size")
    (enumSeqs [.assign enumL (.var cmpA), .assign enumN (.send .self "length" []),
      .ite (.orOp (.binop .lt (.var enumL) (.int 0)) (.binop .lt (.var enumN) (.var enumL))) .nil (aryPickSmallE general),
      .self]))

/-- Array#permutation・permutation(n)（`rb_ary_permutation` と `permute0`）: 写し `%h` の添字の並びを辞書順に作って渡す。
`%s` は `p`、`%w` は `used`、`%k` は `index`、`%i` は `i`。n が負か長さより大きければ渡さない。self を返す。ブロックが
なければ、n を調べる前に n（省いたら nil）を覚えた Enumerator。 -/
def aryPermutationE : Expr :=
  -- i = p[--index]; used[i] = 0; i++
  let pop : Expr := enumSeqs [.assign enumK (.binop .sub (.var enumK) (.int 1)), .assign enumI (.send (.var enumS) "[]" [.var enumK]),
    .send (.var enumW) "[]=" [.var enumI, .bool false], aryIncE enumI]
  let yieldAll : Expr := enumSeqs [.assign enumJ (.int 0),
    .whileLoop (.binop .lt (.var enumJ) (.var enumN))
      (.seq (.ite (.send (.var enumW) "[]" [.var enumJ]) .nil
          (.seq (.send (.var enumS) "[]=" [.var enumK, .var enumJ]) (aryYieldPickedE 0)))
        (aryIncE enumJ)),
    pop, .send (.var enumS) "[]=" [.var enumK, .var enumI]]
  let push : Expr := enumSeqs [.assign enumI (.var enumY), .send (.var enumS) "[]=" [.var enumK, .var enumI],
    .send (.var enumW) "[]=" [.var enumI, .bool true], aryIncE enumK,
    .ite (.binop .lt (.var enumK) (.binop .sub (.var enumL) (.int 1)))
      (.seq (.send (.var enumS) "[]=" [.var enumK, .int 0]) (.assign enumI (.int 0))) yieldAll]
  -- unused = memchr(&used[i], 0, n - i)
  let loop : Expr := .whileLoop (.bool true) (enumSeqs [.assign enumY (.var enumI),
    .whileLoop (.andOp (.binop .lt (.var enumY) (.var enumN)) (.send (.var enumW) "[]" [.var enumY])) (aryIncE enumY),
    .ite (.binop .eq (.var enumY) (.var enumN)) (.ite (.binop .eq (.var enumK) (.int 0)) (.brk .nil) pop) push])
  let general : Expr := enumSeqs [.assign enumH (.send .self "%drop" [.int 0]),
    .assign enumS (.arr []), .assign enumW (.arr []), .assign enumJ (.int 0),
    .whileLoop (.binop .lt (.var enumJ) (.var enumN)) (.seq (enumPushE enumW (.bool false)) (aryIncE enumJ)),
    .assign enumI (.int 0), .assign enumK (.int 0), loop]
  .ite (.notOp .blockGiven) (enumrNewE "permutation" (.var cmpA)) (.seq (.assign enumN (.send .self "length" []))
    (.ite (.notOp (.orOp (.var enumU) (.orOp (.isA (.var cmpA) "NilClass") (.isA (.var cmpA) "Integer"))))
      (outOfModelE "Array#permutation with a non-Integer size")
      (enumSeqs [.assign enumL (.ite (.orOp (.var enumU) (.isA (.var cmpA) "NilClass")) (.var enumN) (.var cmpA)),
        .ite (.orOp (.binop .lt (.var enumL) (.int 0)) (.binop .lt (.var enumN) (.var enumL))) .nil (aryPickSmallE general),
        .self])))

/-- Array が自分で定義するブロックをとるメソッド（docs/decisions/2026-12-12-array-block-methods.md）。 -/
def aryBlockMethods : Methods :=
  [enumMethod "Array" "map!" [] [] (aryMapBangE "map!"),
   enumMethod "Array" "collect!" [] [] (aryMapBangE "collect!"),
   enumMethod "Array" "select!" [] [] (aryKeepE "select!" true),
   enumMethod "Array" "filter!" [] [] (aryKeepE "filter!" true),
   enumMethod "Array" "keep_if" [] [] (.seq (aryKeepE "keep_if" true) .self),
   enumMethod "Array" "reject!" [] [] (aryKeepE "reject!" false),
   enumMethod "Array" "delete_if" [] [] (.seq (aryKeepE "delete_if" false) .self),
   enumMethod "Array" "each_index" [] [] aryEachIndexE,
   enumMethod "Array" "sort_by!" [] [] arySortByBangE,
   enumMethod "Array" "rindex" [cmpA] [enumOptU] aryRindexE,
   enumMethod "Array" "uniq!" [] [] aryUniqBangE,
   enumMethod "Array" "min" [cmpA] [enumOptU] (aryMinMaxBlkE "min" .lt),
   enumMethod "Array" "max" [cmpA] [enumOptU] (aryMinMaxBlkE "max" .gt),
   enumMethod "Array" "bsearch" [] [] (enumNeedBlockE "bsearch" aryBsearchE),
   enumMethod "Array" "bsearch_index" [] [] (enumNeedBlockE "bsearch_index" aryBsearchIdxE),
   enumMethod "Array" "combination" [cmpA] [] aryCombinationE,
   enumMethod "Array" "permutation" [cmpA] [enumOptU] aryPermutationE]

/-- `Range#first`（CRuby 4.0.4 の `range_first`）。始まりが nil なら RangeError。引数なしなら始まり（繰り返さない）。
引数 `n` があれば、負なら ArgumentError（`rb_ary_new2`。繰り返す前）、そうでなければ `each` で `n` 個まで集める（`first_i`。
`n` が 0 でも `each` を呼ぶので、始まりが Float なら TypeError）。Integer でない `n` と、`2^24` 以上の `n`（CRuby は先に
`n` 個ぶんの場所を取るので、大きいと NoMemoryError になりうる）は意味論の対象外。 -/
def rangeFirstM : MethodDef :=
  enumMethod "Range" "first" [cmpA] [enumOptU]
    (.seq (.assign enumR (.send .self "begin" []))
      (.ite (.isA (.var enumR) "NilClass") (.raiseC "RangeError" (.str "cannot get the first element of beginless range"))
        (.ite (.var enumU) (.var enumR)
          (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "Range#first with a non-Integer count")
            (.ite (.binop .lt (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.str "negative array size (or size too big)"))
              (.ite (.binop .ge (.var cmpA) (.int 16777216)) (outOfModelE "Range#first with a count of 2**24 or more")
                (enumFoldE (.arr [])
                  (.ite (.binop .eq (.send (.var enumR) "length" []) (.var cmpA)) (.brk .nil)
                    (.seq (enumPushE enumR (.var enumX))
                      (.ite (.binop .eq (.send (.var enumR) "length" []) (.var cmpA)) (.brk .nil) .nil))))))))))

/-- `rangeIntLastE` の最後: 終わり `%l` までの `%n` 個の Integer（`%l - %n + 1` から）を新しい配列 `%r` に集める。集める値
（`%l - (%n - 1)` から `%l - 0`）だけを計算するので、int64 の端の Range でも Spinel モードであふれない。 -/
def rangeLastCollectE : Expr :=
  .seq (.assign enumR (.arr []))
    (.seq (.whileLoop (.binop .gt (.var enumN) (.int 0))
            (.seq (.assign enumN (.binop .sub (.var enumN) (.int 1)))
              (enumPushE enumR (.binop .sub (.var enumL) (.var enumN)))))
      (.var enumR))

/-- 終わりが Integer で始まりが Integer か nil の Range の `last(n)`（CRuby 4.0.4 の `rb_int_range_last`）。`%l` は終わり、
`%s` は始まり、`%a` は `n`。端を含まない Range で始まりが終わり以上なら空の配列（終わりが int64 の最小値でも
終わりを減らさない）。端を含まなければ終わりを1つ減らし、始まりが終わりより大きければ（`n` を調べる前に）空の配列。
`n` が負なら ArgumentError。始まりがあれば `n` を長さまでに縮め、`終わり - n + 1` から終わりまでを集める。Integer でない `n`
（CRuby は `NUM2LONG` で変換する）と long に収まらない `n`、縮めたあとで `2^24` 以上の `n` は意味論の対象外。
長さを縮める比べ方は `始まり > 終わり - n`（長さ `終わり - 始まり + 1` を先に作らないので、大きい Range でも Spinel モードで
あふれない）。`終わり - n` が int64 の最小値より小さく（`終わり < n + 最小値`）、始まりが最小値以上なら、`終わり - n` を作らずに縮める。 -/
def rangeIntLastE : Expr :=
  .ite (.andOp (.notOp (.isA (.var enumS) "NilClass"))
      (.andOp (.binop .ge (.var enumS) (.var enumL)) (.send .self "exclude_end?" []))) (.arr [])
  <| .seq (.ite (.send .self "exclude_end?" []) (.assign enumL (.binop .sub (.var enumL) (.int 1))) .nil)
    (.ite (.andOp (.notOp (.isA (.var enumS) "NilClass")) (.binop .gt (.var enumS) (.var enumL))) (.arr [])
      (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "Range#last with a non-Integer count")
        (.ite (.orOp (.binop .lt (.var cmpA) (.int (-9223372036854775808))) (.binop .gt (.var cmpA) (.int 9223372036854775807)))
          (outOfModelE "Range#last with a count that is not a long")
          (.ite (.binop .lt (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.str "negative array size"))
            (.seq (.assign enumN (.var cmpA))
              (.seq (.ite (.andOp (.notOp (.isA (.var enumS) "NilClass"))
                          (.orOp (.andOp (.binop .lt (.var enumL) (.binop .add (.var enumN) (.int (-9223372036854775808))))
                                         (.binop .ge (.var enumS) (.int (-9223372036854775808))))
                                 (.binop .gt (.var enumS) (.binop .sub (.var enumL) (.var enumN)))))
                      (.assign enumN (.binop .add (.binop .sub (.var enumL) (.var enumS)) (.int 1))) .nil)
                (.ite (.binop .ge (.var enumN) (.int 16777216)) (outOfModelE "Range#last with a count of 2**24 or more")
                  rangeLastCollectE)))))))

/-- `Range#last`（CRuby 4.0.4 の `range_last`）。終わりが nil なら RangeError。引数なしなら終わり（繰り返さない。端を
含まなくても終わりそのもの）。引数 `n` があれば、終わりが Integer で始まりが Integer か nil なら `rangeIntLastE`、ほかは
`to_a` の `last(n)`（`rb_ary_last(rb_Array(range))`。始まりが Float か nil なら `to_a` が TypeError）。 -/
def rangeLastM : MethodDef :=
  enumMethod "Range" "last" [cmpA] [enumOptU]
    (.seq (.assign enumL (.send .self "end" []))
      (.ite (.isA (.var enumL) "NilClass") (.raiseC "RangeError" (.str "cannot get the last element of endless range"))
        (.ite (.var enumU) (.var enumL)
          (.seq (.assign enumS (.send .self "begin" []))
            (.ite (.andOp (.isA (.var enumL) "Integer") (.orOp (.isA (.var enumS) "NilClass") (.isA (.var enumS) "Integer")))
              rangeIntLastE
              (.send (.send .self "to_a" []) "last" [.var cmpA]))))))

/-! ### Integer の Range の Enumerable のメソッドの続き（docs/decisions/2026-12-12-range-methods.md）

CRuby 4.0.4 の enum.c・range.c と同じ手順を意味論の式で書く。Integer の Range（`range`）だけがここに来る（`builtinEnumPlainNames`）。`drop`・`one?`・`grep`・`grep_v`・ブロックつきの `each_entry` は
Hash にも使う（`hashMoreMethods`）。 -/

/-- `drop(n)`（`enum_drop`・`drop_i`）: n が負なら ArgumentError（繰り返す前）。そうでなければ `each` で、残りの数 `%i` が 0 になってから
の要素を集める。Integer でない n（CRuby は `NUM2LONG` で変換する）と long に収まらない n は意味論の対象外。 -/
def enumDropM (c : String) : MethodDef :=
  enumMethod c "drop" [cmpA] []
    (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE s!"{c}#drop with a non-Integer count")
      (.ite (.orOp (.binop .lt (.var cmpA) (.int (-9223372036854775808))) (.binop .gt (.var cmpA) (.int 9223372036854775807)))
        (outOfModelE s!"{c}#drop with a count that is not a long")
        (.ite (.binop .lt (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.str "attempt to drop negative size"))
          (.seq (.assign enumI (.var cmpA))
            (enumFoldE (.arr []) (.ite (.binop .eq (.var enumI) (.int 0)) (enumPushE enumR (.var enumX))
              (.assign enumI (.binop .sub (.var enumI) (.int 1)))))))))

/-- `one?`（`one_i`・`one_iter_i`・`one_eqq`）: 条件が真の要素が来たら `%r` を true にし、2つ目が来たら false にして `each` を止める。
条件はブロックがあればその値、なければ要素。パターンの引数のときは `pat`（Range は `enumPatCallE`、Hash は `hashPatCallE`）。 -/
def enumOneM (c : String) (pat : Expr) : MethodDef :=
  enumMethod c "one?" [cmpA] [enumOptU]
    (.ite (.var enumU)
      (enumFoldE (.bool false)
        (.ite enumCondE (.ite (.var enumR) (.seq (.assign enumR (.bool false)) (.brk .nil)) (.assign enumR (.bool true))) .nil))
      pat)

/-- `grep(pat)`・`grep_v(pat)`（`enum_grep0` の `grep_i`・`grep_iter_i`）: `pat === 要素` の真偽が `keep` と同じ要素を、ブロックが
あればその値に変えて集める（要素ごとに `===` を呼んでからブロックを呼ぶ）。`hit` は `pat === 要素`（Range は `===` を呼ぶ式、
Hash は `hashEqqE`）。 -/
def enumGrepM (c f : String) (keep : Bool) (hit : Expr) : MethodDef :=
  enumMethod c f [cmpA] []
    (enumFoldE (.arr [])
      (.ite (if keep then hit else .notOp hit)
        (enumPushE enumR (.ite .blockGiven (.yield [.var enumX]) (.var enumX))) .nil))

/-- `(%l + %n) / 2` を 0 の向きに丸めたもの（C の `/`）。 -/
def truncHalfE : Expr :=
  .ite (.binop .lt (.binop .add (.var enumL) (.var enumN)) (.int 0))
    (.neg (.binop .div (.neg (.binop .add (.var enumL) (.var enumN))) (.int 2)))
    (.binop .div (.binop .add (.var enumL) (.var enumN)) (.int 2))

/-- `BSEARCH_CHECK(val)`（CRuby 4.0.4 の range.c）: ブロックに `val` を渡す。値が 0（Integer、または `<=> 0` が 0 の Float）なら
`val` を `%r` に入れてループを抜ける。true なら `val` を `%r` に覚えて左へ（`%s` を真）、false・nil なら右へ、Integer・Float は
符号で決める（負なら左）。Float の `<=> 0` が nil なら ArgumentError、ほかの値は TypeError。 -/
def bsearchCheckE (val : Expr) : Expr :=
  let goLeft : Expr := .assign enumS (.bool true)
  let goRight : Expr := .assign enumS (.bool false)
  let found : Expr := .seq (.assign enumR val) (.brk .nil)
  .seq (.assign enumY (.yield [val]))
    (.ite (.isA (.var enumY) "Integer")
      (.ite (.binop .eq (.var enumY) (.int 0)) found (.assign enumS (.binop .lt (.var enumY) (.int 0))))
      (.ite (.isA (.var enumY) "TrueClass") (.seq (.assign enumR val) goLeft)
        (.ite (.notOp (.var enumY)) goRight
          (.ite (.isA (.var enumY) "Float")
            (cmpChkE "Range" (.var enumY) (.int 0) (.str "Float")
              (.ite (.binop .eq (.var cmpVar) (.int 0)) found
                (.ite (.binop .gt (.var cmpVar) (.int 0)) goRight goLeft)))
            (.raiseC "TypeError" (.interp [.str "wrong argument type ", cmpClassE "Range" (.var enumY),
              .str " (must be numeric, true, false or nil)"]))))))

/-- `BSEARCH`（range.c。C の long の計算）: `%l` は始まりの1つ手前、`%n` は終わりの1つ先。`%l + 1 < %n` のあいだ、真ん中 `%k`
（`%l` と `%n` の符号が同じなら `%l + (%n - %l) / 2`、違えば `(%l + %n) / 2` を 0 の向きに丸めたもの）を `conv` で値 `%x` にして
`bsearchCheckE` に渡し、左なら `%n`、右なら `%l` を `%k` にする。 -/
def bsearchLongE (conv : Expr → Expr) : Expr :=
  .whileLoop (.binop .lt (.binop .add (.var enumL) (.int 1)) (.var enumN))
    (.seq (.assign enumK
        (.ite (.binop .eq (.binop .lt (.var enumN) (.int 0)) (.binop .lt (.var enumL) (.int 0)))
          (.binop .add (.var enumL) (.binop .div (.binop .sub (.var enumN) (.var enumL)) (.int 2)))
          truncHalfE))
      (.seq (.assign enumX (conv (.var enumK)))
        (.seq (bsearchCheckE (.var enumX))
          (.ite (.var enumS) (.assign enumN (.var enumK)) (.assign enumL (.var enumK))))))

/-- `bsearch_integer_range`（range.c）: 真ん中は `(%n + %l).div(2)`、`%l < %k` のあいだ。覚えた値 `%r` は nil から。 -/
def bsearchBigE : Expr :=
  .seq (.assign enumR .nil)
    (.whileLoop
      (.seq (.assign enumK (.binop .div (.binop .add (.var enumN) (.var enumL)) (.int 2))) (.binop .lt (.var enumL) (.var enumK)))
      (.seq (bsearchCheckE (.var enumK)) (.ite (.var enumS) (.assign enumN (.var enumK)) (.assign enumL (.var enumK)))))

/-- 両端が Integer の `%l`・`%n` の探索: 両端が fixnum（`|x| < 2^62`）なら `BSEARCH_FIXNUM`、そうでなければ `bsearch_integer_range`。
どちらも、終わりを含むなら `%n` に 1 を足し、`%l` から 1 を引いてから探す。 -/
def bsearchIntE (excl : Expr) : Expr :=
  let fix (e : Expr) : Expr := .andOp (.binop .ge e (.int (-(2 ^ 62)))) (.binop .lt e (.int (2 ^ 62)))
  .seq (.assign enumW (.andOp (fix (.var enumL)) (fix (.var enumN))))
    (.seq (.ite excl .nil (.assign enumN (.binop .add (.var enumN) (.int 1))))
      (.seq (.assign enumL (.binop .sub (.var enumL) (.int 1)))
        (.ite (.var enumW) (bsearchLongE id) bsearchBigE)))

/-- 終わりのない Integer の Range（`%l` が始まり）: `%l + %j`（`%j` は 1, 2, 4, …）を調べ、左へ進むことになったら
`%l`〜そこ（含む）を `bsearchIntE` で探す。そうでなければ `%l` をそこに進める。 -/
def bsearchEndlessE : Expr :=
  .seq (.assign enumJ (.int 1))
    (.whileLoop (.bool true)
      (.seq (.assign enumK (.binop .add (.var enumL) (.var enumJ)))
        (.seq (bsearchCheckE (.var enumK))
          (.seq (.ite (.var enumS) (.seq (.assign enumN (.var enumK)) (.seq (bsearchIntE (.bool false)) (.brk .nil))) .nil)
            (.seq (.assign enumJ (.binop .mul (.var enumJ) (.int 2))) (.assign enumL (.var enumK)))))))

/-- 始まりのない Integer の Range（`%n` が終わり）: `%n + %j`（`%j` は -1, -2, -4, …）を調べ、右へ進むことになったら
そこ〜`%n`（含む）を `bsearchIntE` で探す。そうでなければ `%n` をそこに戻す。 -/
def bsearchBeginlessE : Expr :=
  .seq (.assign enumJ (.int (-1)))
    (.whileLoop (.bool true)
      (.seq (.assign enumK (.binop .add (.var enumN) (.var enumJ)))
        (.seq (bsearchCheckE (.var enumK))
          (.seq (.ite (.var enumS) .nil (.seq (.assign enumL (.var enumK)) (.seq (bsearchIntE (.bool false)) (.brk .nil))))
            (.seq (.assign enumJ (.binop .mul (.var enumJ) (.int 2))) (.assign enumN (.var enumK)))))))

/-- Range の `bsearch`（CRuby 4.0.4 の `range_bsearch`）。両端が Integer なら `bsearchIntE`。端の一方が Float なら、端を
`double_as_int64`（書かれていない端は ∓無限大）で int64 にして `BSEARCH` し、真ん中を `int64_as_double_to_num` で Float に戻して
ブロックに渡す（`%f_to_i64`・`%i64_to_f`）。始まりが Integer で終わりがなければ `bsearchEndlessE`、その逆は `bsearchBeginlessE`。
ほかは TypeError。最後に覚えた値（なければ nil）を返す。 -/
def rangeBsearchE : Expr :=
  let excl : Expr := .send .self "exclude_end?" []
  .seq (.assign enumR .nil) (.seq (.assign enumL (.send .self "begin" [])) (.seq (.assign enumN (.send .self "end" []))
    (.seq
      (.ite (.andOp (.isA (.var enumL) "Integer") (.isA (.var enumN) "Integer")) (bsearchIntE excl)
        (.ite (.orOp (.isA (.var enumL) "Float") (.isA (.var enumN) "Float"))
          (.seq (.assign enumL (.send .nil "%f_to_i64" [.var enumL, .bool true]))
            (.seq (.assign enumN (.send .nil "%f_to_i64" [.var enumN, .bool false]))
              (.seq (.ite excl .nil (.assign enumN (.binop .add (.var enumN) (.int 1))))
                (.seq (.assign enumL (.binop .sub (.var enumL) (.int 1)))
                  (bsearchLongE (fun k => .send .nil "%i64_to_f" [k]))))))
          (.ite (.andOp (.isA (.var enumL) "Integer") (.isA (.var enumN) "NilClass")) bsearchEndlessE
            (.ite (.andOp (.isA (.var enumL) "NilClass") (.isA (.var enumN) "Integer")) bsearchBeginlessE
              (.raiseC "TypeError" (.interp [.str "can't do binary search for ", cmpClassE "Range" (.var enumL)]))))))
      (.var enumR))))

/-- ブロックつきの `min`・`max`（Enumerable の `min_ii`・`max_ii`）: 最初の要素を `%r` に入れ、次からは `yield(%x, %r)` を
`rb_cmpint` で符号にして `op` と 0 を比べ、成り立てば入れ替える。ブロックの値が nil なら ArgumentError（`rb_cmperr(%x, %r)`）。
nil でない数の引数（`rb_nmin_run`。ブロックを呼ぶ順が CRuby の選び方による）は意味論の対象外。 -/
def rangeMinMaxBlkE (f : String) (op : BinOp) : Expr :=
  .ite (.notOp (.orOp (.var enumU) (.isA (.var cmpA) "NilClass"))) (outOfModelE s!"Range#{f} with a count and a block")
    (.seq (.assign enumF (.bool true)) (enumFoldE .nil
      (.ite (.var enumF) (.seq (.assign enumF (.bool false)) (.assign enumR (.var enumX)))
        (.seq (.assign cmpVar (.yield [.var enumX, .var enumR]))
          (.ite (.isA (.var cmpVar) "NilClass")
            (.raiseC "ArgumentError" (.interp [.str "comparison of ", cmpClassE "Range" (.var enumX), .str " with ",
              cmpReprE "Range" (.var enumR), .str " failed"]))
            (.ite (.binop op (cmpIntE (.var cmpVar)) (.int 0)) (.assign enumR (.var enumX)) .nil))))))

/-- `min(n)`・`min { }`（CRuby 4.0.4 の `range_min`）: 始まりが nil なら RangeError。ブロックがあれば、終わりが nil なら RangeError、
そうでなければ Enumerable#min（`rangeMinMaxBlkE`）。ブロックがなく数の引数があれば `first(n)`（`range_first`）。
引数もブロックもない `min` は `dispatchO` がここに渡さない（`evalSend` の `rangeMin`）。 -/
def rangeMinM : MethodDef :=
  enumMethod "Range" "min" [cmpA] [enumOptU]
    (.ite (.isA (.send .self "begin" []) "NilClass") (.raiseC "RangeError" (.str "cannot get the minimum of beginless range"))
      (.ite .blockGiven
        (.ite (.isA (.send .self "end" []) "NilClass")
          (.raiseC "RangeError" (.str "cannot get the minimum of endless range with custom comparison method"))
          (rangeMinMaxBlkE "min" .lt))
        (.ite (.var enumU) (.send .self "min" []) (.send .self "first" [.var cmpA]))))

/-- `max(n)`・`max { }`（CRuby 4.0.4 の `range_max`）: 終わりが nil なら RangeError。ブロックがあれば、始まりが nil なら RangeError、
そうでなければ Enumerable#max（`rangeMinMaxBlkE`）。ブロックがなく数の引数 n があれば、`rb_ary_new2(n)` の負の n の ArgumentError の
あと、`reverse_each` で n 個まで集める（Integer の Range では `last(n).reverse` と同じ）。Integer でない n（`NUM2LONG`）と `2^24` 以上の
n は意味論の対象外（`rangeFirstM` と同じ）。端が Integer でない Range の数の引数は `dispatchO` がここに渡さない。 -/
def rangeMaxM : MethodDef :=
  enumMethod "Range" "max" [cmpA] [enumOptU]
    (.ite (.isA (.send .self "end" []) "NilClass") (.raiseC "RangeError" (.str "cannot get the maximum of endless range"))
      (.ite .blockGiven
        (.ite (.isA (.send .self "begin" []) "NilClass")
          (.raiseC "RangeError" (.str "cannot get the maximum of beginless range with custom comparison method"))
          (rangeMinMaxBlkE "max" .gt))
        (.ite (.var enumU) (.send .self "max" [])
          (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "Range#max with a non-Integer count")
            (.ite (.binop .lt (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.str "negative array size (or size too big)"))
              (.ite (.binop .ge (.var cmpA) (.int 16777216)) (outOfModelE "Range#max with a count of 2**24 or more")
                (.send (.send .self "last" [.var cmpA]) "reverse" [])))))))

/-- ブロックつきの `each_entry`（Enumerable の `enum_each_entry`・`each_val_i`）: `each` の値を1つずつブロックに渡し、自分を返す。
ブロックなし（Enumerator）は意味論の対象外。 -/
def enumEachEntryM (c : String) : MethodDef :=
  enumMethod c "each_entry" [] [] (.ite .blockGiven (.seq (enumEachE (.yield [.var enumX])) .self) (enumrNewE "each_entry" .nil))

/-- Integer の Range が自分で定義する（か、Enumerable から使う）メソッドの続き。 -/
def rangeMoreMethods : Methods :=
  [enumDropM "Range", enumOneM "Range" (enumPatCallE "one?"),
   enumGrepM "Range" "grep" true (.send (.var cmpA) "===" [.var enumX]),
   enumGrepM "Range" "grep_v" false (.send (.var cmpA) "===" [.var enumX]),
   enumMethod "Range" "bsearch" [] [] (enumNeedBlockE "bsearch" rangeBsearchE),
   -- docs/decisions/2026-12-13-range-minmax-n.md
   rangeMinM, rangeMaxM, enumEachEntryM "Range",
   -- docs/decisions/2026-12-15-range-cycle-slice.md
   enumMethod "Range" "cycle" [cmpA] [enumOptU] enumCycleE,
   -- docs/decisions/2026-12-21-aseq-inspect.md（Enumerable#compact）
   enumCompactM "Range"]

/-! ### Array のブロックをとるメソッドの続き（docs/decisions/2026-12-13-array-rest.md） -/

/-- Array#rfind（CRuby 4.0.4 の `rb_ary_rfind`）: 後ろから要素をブロックに渡し、真になった要素を返す。ブロックのあとで配列が
縮んで位置が長さ以上なら、位置を長さにする（次は最後の要素）。見つからなければ、`if_none_proc` が nil でなければその `call` の値、
なければ nil。 -/
def aryRfindE : Expr :=
  .seq (.assign enumI (.send .self "length" [])) (.seq (.assign enumS (.bool false))
    (.seq (.whileLoop (.binop .gt (.var enumI) (.int 0))
        (.seq (.assign enumI (.binop .sub (.var enumI) (.int 1)))
          (.seq (.assign enumX (arySelfAtE (.var enumI)))
            (.ite (.yield [.var enumX]) (.seq (.assign enumS (.bool true)) (.brk .nil))
              (.ite (.binop .ge (.var enumI) (.send .self "length" [])) (.assign enumI (.send .self "length" [])) .nil)))))
      (.ite (.var enumS) (.var enumX)
        (.ite (.orOp (.var enumU) (.binop .eq (.var cmpA) .nil)) .nil (.send (.var cmpA) "call" [])))))

/-- ブロックつきの Array#fill（`rb_ary_fill`）: 埋める範囲を `%fill_span` で決めて（範囲まで nil で伸ばす）、始まりから終わりの手前まで
位置をブロックに渡し、その値を書く。ブロックのあとで位置が長さ以上なら止める。self を返す。 -/
def aryFillE : Expr :=
  .seq (.assign enumS (.ite (.var enumU) (.send .self "%fill_span" [])
      (.ite (.var enumV) (.send .self "%fill_span" [.var cmpA]) (.send .self "%fill_span" [.var cmpA, .var cmpB]))))
    (.seq (.ite (.binop .eq (.var enumS) .nil) .nil
        (.seq (.assign enumI (.send (.var enumS) "[]" [.int 0])) (.seq (.assign enumN (.send (.var enumS) "[]" [.int 1]))
          (.whileLoop (.binop .lt (.var enumI) (.var enumN))
            (.seq (.assign enumY (.yield [.var enumI]))
              (.ite (.binop .ge (.var enumI) (.send .self "length" [])) (.brk .nil)
                (.seq (.send .self "[]=" [.var enumI, .var enumY]) (aryIncE enumI))))))))
      .self)

/-- Array が Enumerable から使う（か自分で定義する）ブロックをとれるメソッドの続き。`one?` は Array も自分で定義するが
（`rb_ary_one_p`）、要素を前から毎回いまの長さまで読み、空なら何も呼ばずに false で、Enumerable の本体と同じ順に呼ぶ。 -/
def aryRestMethods : Methods :=
  [enumOneM "Array" (enumPatCallE "one?"), enumGrepM "Array" "grep" true (.send (.var cmpA) "===" [.var enumX]),
   enumGrepM "Array" "grep_v" false (.send (.var cmpA) "===" [.var enumX]), enumEachEntryM "Array",
   enumMethod "Array" "rfind" [cmpA] [enumOptU] (enumNeedBlockE "rfind" aryRfindE),
   enumMethod "Array" "fill" [cmpA, cmpB] [enumOptU, enumOptV] (enumNeedBlockE "fill" aryFillE)]

/-! ### Array の cycle・repeated_combination・repeated_permutation・to_h（docs/decisions/2026-12-15-array-cycle-combination.md） -/

/-- `NUM2LONG` が RangeError にする大きさの Integer `%a`（意味論の対象外にする）。 -/
def aryArgLongOutE : Expr :=
  .orOp (.binop .lt (.var cmpA) (.int (-9223372036854775808))) (.binop .gt (.var cmpA) (.int 9223372036854775807))

/-- Array#cycle・cycle(n)（CRuby 4.0.4 の `rb_ary_cycle`）: ブロックがなければ、`cycle` と n を覚えた Enumerator
（`RETURN_SIZED_ENUMERATOR` は引数を調べる前）。n を省くか nil なら終わらない（`%k = -1`）。n が 0 以下なら nil。
`while (RARRAY_LEN(ary) > 0 && (n < 0 || 0 < n--))` のたびに、いまの長さまで前から要素を `yield` する（ブロックが伸ばした要素も
渡す）。値は nil。Integer でも nil でもない n と、long に収まらない n は意味論の対象外。 -/
def aryCycleE : Expr :=
  .ite (.notOp .blockGiven) (enumrNewE "cycle" (.var cmpA))
    (.ite (.andOp (.notOp (.isA (.var cmpA) "NilClass")) (.notOp (.isA (.var cmpA) "Integer")))
      (outOfModelE "Array#cycle with a non-Integer count")
      (.ite (.andOp (.isA (.var cmpA) "Integer") aryArgLongOutE) (outOfModelE "Array#cycle with a count out of long")
        (.ite (.andOp (.isA (.var cmpA) "Integer") (.binop .le (.var cmpA) (.int 0))) .nil
          (enumSeqs [.assign enumK (.ite (.isA (.var cmpA) "NilClass") (.int (-1)) (.var cmpA)),
            .whileLoop (.andOp (.binop .gt (.send .self "length" []) (.int 0))
                (.orOp (.binop .lt (.var enumK) (.int 0))
                  (.seq (.assign enumK (.binop .sub (.var enumK) (.int 1))) (.binop .lt (.int 0) (.binop .add (.var enumK) (.int 1))))))
              (.seq (.assign enumI (.int 0))
                (.whileLoop (.binop .lt (.var enumI) (.send .self "length" []))
                  (.seq (.yield [arySelfAtE (.var enumI)]) (aryIncE enumI)))),
            .nil]))))

/-- `repeated_combination(n)`・`repeated_permutation(n)` の大きさ `%l` が 0 か 1 のとき（`aryPickSmallE` と同じ。1 ならいまの長さまで
`[e]` を渡す）と負のとき（何も渡さない）。どれでもなければ `k`。 -/
def aryRepeatSmallE (k : Expr) : Expr :=
  .ite (.binop .lt (.var enumL) (.int 0)) .nil (aryPickSmallE k)

/-- `rcombinate0`・`rpermute0`（CRuby 4.0.4）: 写し `%h` の長さ `%n` から `%l` 個（2 以上）の添字の列 `%s`（`p`）を辞書順に作って渡す。
`%k` は `index`、`%i` は `i`。`perm` なら下の位を 0 から（`rpermute0`）、そうでなければ上の位と同じ値から（`rcombinate0`）。 -/
def aryRepeatLoopE (perm : Bool) : Expr :=
  -- do { if (index <= 0) return; } while ((i = ++p[--index]) >= n);
  let stepDown : Expr := .ite (.binop .le (.var enumK) (.int 0)) (.seq (.assign enumF (.bool false)) (.assign enumE3 (.bool true)))
    (enumSeqs [.assign enumK (.binop .sub (.var enumK) (.int 1)),
      .send (.var enumS) "[]=" [.var enumK, .binop .add (.send (.var enumS) "[]" [.var enumK]) (.int 1)],
      .assign enumI (.send (.var enumS) "[]" [.var enumK]),
      .assign enumF (.binop .ge (.var enumI) (.var enumN))])
  let deeper : Expr := if perm then .seq (.assign enumI (.int 0)) (.send (.var enumS) "[]=" [.var enumK, .int 0])
    else .send (.var enumS) "[]=" [.var enumK, .var enumI]
  let last : Expr := enumSeqs [
    (if perm then .assign enumI (.int 0) else .nil),
    .whileLoop (.binop .lt (.var enumI) (.var enumN))
      (enumSeqs [.send (.var enumS) "[]=" [.var enumK, .var enumI], aryYieldPickedE 0, aryIncE enumI]),
    .assign enumF (.bool true), .assign enumE3 (.bool false),
    .whileLoop (.var enumF) stepDown,
    .ite (.var enumE3) (.brk .nil) .nil]
  enumSeqs [
    .assign enumH (.send .self "%drop" [.int 0]),
    .assign enumS (.arr []), .assign enumJ (.int 0),
    .whileLoop (.binop .lt (.var enumJ) (.var enumL)) (.seq (enumPushE enumS (.int 0)) (aryIncE enumJ)),
    .assign enumI (.int 0), .assign enumK (.int 0),
    .whileLoop (.bool true) (.seq (aryIncE enumK)
      (.ite (.binop .lt (.var enumK) (.binop .sub (.var enumL) (.int 1))) deeper last))]

/-- 写しの添字の列 `%s` を作る大きさの上限（CRuby は `ALLOCV_N(long, t0, n)` で確保できれば進む）。 -/
def aryRepeatMax : Int := 16777216

/-- Array#repeated_combination(n)（`rb_ary_repeated_combination`）: n は Enumerator を返す前に `NUM2LONG` で変換する。
負なら渡さない、0 なら `[]`、1 ならいまの長さまで `[e]`、長さが 0 なら渡さない、そうでなければ写しから `rcombinate0`。self を返す。 -/
def aryRepeatedCombinationE : Expr :=
  .ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "Array#repeated_combination with a non-Integer size")
    (.ite aryArgLongOutE (outOfModelE "Array#repeated_combination with a size out of long")
      (.ite (.notOp .blockGiven) (enumrNewE "repeated_combination" (.var cmpA))
        (enumSeqs [.assign enumL (.var cmpA), .assign enumN (.send .self "length" []),
          aryRepeatSmallE (.ite (.binop .eq (.var enumN) (.int 0)) .nil
            (.ite (.binop .gt (.var enumL) (.int aryRepeatMax)) (outOfModelE "Array#repeated_combination with a huge size")
              (aryRepeatLoopE false))),
          .self])))

/-- Array#repeated_permutation(n)（`rb_ary_repeated_permutation`）: ブロックがなければ（n を調べる前に）Enumerator。
負なら渡さない、0 なら `[]`、1 ならいまの長さまで `[e]`、そうでなければ写しから `rpermute0`（長さが 0 なら何も渡さない）。self を返す。 -/
def aryRepeatedPermutationE : Expr :=
  .ite (.notOp .blockGiven) (enumrNewE "repeated_permutation" (.var cmpA))
    (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "Array#repeated_permutation with a non-Integer size")
      (.ite aryArgLongOutE (outOfModelE "Array#repeated_permutation with a size out of long")
        (enumSeqs [.assign enumN (.send .self "length" []), .assign enumL (.var cmpA),
          aryRepeatSmallE (.ite (.binop .gt (.var enumL) (.int aryRepeatMax))
            (outOfModelE "Array#repeated_permutation with a huge size") (aryRepeatLoopE true)),
          .self])))

/-- Array#to_h・to_h { }（`rb_ary_to_h`）: 添字ごとに、いまの要素（ブロックがあればその値）が配列でなければ TypeError、長さが 2 で
なければ ArgumentError（どちらも添字を書く）。キーと値を新しい Hash に入れる。 -/
def aryToHE : Expr :=
  enumSeqs [.assign enumR (.hash [.nil]), .assign enumI (.int 0),
    .whileLoop (.binop .lt (.var enumI) (.send .self "length" []))
      (enumSeqs [.assign enumY (.ite .blockGiven (.yield [arySelfAtE (.var enumI)]) (arySelfAtE (.var enumI))),
        .ite (.notOp (.isA (.var enumY) "Array"))
          (.raiseC "TypeError" (.interp [.str "wrong element type ", cmpClassE "Array" (.var enumY), .str " at ", .var enumI,
            .str " (expected array)"]))
          (.ite (.binop .ne (.send (.var enumY) "length" []) (.int 2))
            (.raiseC "ArgumentError" (.interp [.str "wrong array length at ", .var enumI, .str " (expected 2, was ",
              .send (.var enumY) "length" [], .str ")"]))
            (.send (.var enumR) "[]=" [.send (.var enumY) "[]" [.int 0], .send (.var enumY) "[]" [.int 1]])),
        aryIncE enumI]),
    .var enumR]

def aryMoreMethods : Methods :=
  [enumMethod "Array" "cycle" [cmpA] [enumOptU] aryCycleE,
   enumMethod "Array" "repeated_combination" [cmpA] [] aryRepeatedCombinationE,
   enumMethod "Array" "repeated_permutation" [cmpA] [] aryRepeatedPermutationE,
   enumMethod "Array" "to_h" [] [] aryToHE]

/-! ### Hash の Enumerable のメソッドの続きと、Hash が自分で定義するブロックつきのメソッド（docs/decisions/2026-12-13-hash-enum-methods.md）

Enumerable の本体は、組の配列 `[k, v]` を1つずつ受け取る（`Expr.assocEach`）。Hash が自分で定義するメソッドも、CRuby 4.0.4 の hash.c と
同じ手順を意味論の式で書く。 -/

/-- Hash の `one?`・`grep`・`grep_v` のパターン `%a` と要素 `%x`（組の配列）の `%a === %x`。Array と Hash は `===` を定義せず
`Kernel#===`（`rb_equal`: 同じものか `%a == %x`）なので `==` で比べる。ほかは `===` を呼ぶ。 -/
def hashEqqE : Expr :=
  .ite (.orOp (.isA (.var cmpA) "Array") (.isA (.var cmpA) "Hash")) (.opCall .eq (.var cmpA) (.var enumX))
    (.send (.var cmpA) "===" [.var enumX])

/-- Hash の `one?(pat)`（`enumPatCallE` の `===` を `hashEqqE` にしたもの）。 -/
def hashPatCallE (f : String) : Expr := .sendBlock (.var selfKey) f [] [enumX] [enumX] hashEqqE

/-- `%x` の組のキー・値。 -/
def assocKeyE : Expr := .send (.var enumX) "[]" [.int 0]
def assocValE : Expr := .send (.var enumX) "[]" [.int 1]

/-- ブロックつきの `each_key`・`each_value`（`rb_hash_each_key`・`rb_hash_each_value`）: キー（値）を1つずつ渡し、自分を返す。 -/
def hashEachPartM (f : String) (e : Expr) : MethodDef :=
  enumMethod "Hash" f [] [] (enumNeedBlockE f (.seq (enumEachE (.yield [e])) .self))

/-- `transform_keys`・`transform_keys!` の新しいキー（CRuby 4.0.4 の `transform_keys_hash_i`・`rb_hash_transform_keys_bang`。
docs/decisions/2026-12-15-hash-rest.md）: 引数の Hash `%a` があれば、`%a` にいまのキーがあればその値（`rb_hash_lookup2` は既定値を
使わない）、なければブロックがあればブロックの値、なければいまのキー。引数がなければブロックの値。 -/
def hashNewKeyE : Expr :=
  .ite (.var enumU) (.yield [assocKeyE])
    (.ite (.send (.var cmpA) "key?" [assocKeyE]) (.send (.var cmpA) "[]" [assocKeyE])
      (.ite .blockGiven (.yield [assocKeyE]) assocKeyE))

/-- `transform_keys`・`transform_keys!` の引数の扱い: 引数がなければブロックが要る（なければ Enumerator で、意味論の対象外）。
引数が Hash でなければ意味論の対象外（CRuby は `to_hash` で変換するか TypeError）。 -/
def hashTransArgE (f : String) (e : Expr) : Expr :=
  .ite (.var enumU) (enumNeedBlockE f e)
    (.ite (.isA (.var cmpA) "Hash") e (outOfModelE s!"Hash#{f} with an argument other than a Hash"))

/-- ブロックつきの `transform_values`（`rb_hash_transform_values`）: キーはそのまま、値をブロックの値に替えた新しい Hash。
`transform_keys`（`rb_hash_transform_keys`）: 新しい Hash に、ブロックの値をキーにして値を入れていく（同じキーになれば後のもの）。
引数の Hash は意味論の対象外。 -/
def hashTransformM (f : String) (keys : Bool) : MethodDef :=
  enumMethod "Hash" f [cmpA] [enumOptU]
    (if keys then hashTransArgE f (enumFoldE (.hash [.nil]) (.send (.var enumR) "[]=" [hashNewKeyE, assocValE]))
     else .ite (.notOp (.var enumU)) (outOfModelE s!"Hash#{f} with an argument")
      (enumNeedBlockE f (enumFoldE (.hash [.nil]) (.send (.var enumR) "[]=" [assocKeyE, .yield [assocValE]]))))

/-- ブロックつきの `transform_values!`（`rb_hash_transform_values_bang`）: 値を1つずつブロックに渡し、その値に置き換える。自分を返す。
CRuby はキーを探し直さず、いまの組の値を置き換える。キーの Array をブロックが書き換えていてもその組に入れる（`%set_assoc`）。 -/
def hashTransformValuesBangM : MethodDef :=
  enumMethod "Hash" "transform_values!" [] []
    (enumNeedBlockE "transform_values!" (.seq (enumEachE (.send .self "%set_assoc" [assocKeyE, .yield [assocValE]])) .self))

/-- ブロックつきの `transform_keys!`（`rb_hash_transform_keys_bang`）: 呼んだときの組の配列 `%s`（`rb_hash_flatten`）を順に、
キーをブロックに渡して新しいキー `%y` を作る。新しいキーの Hash `%r` にいまのキーがなければいまのキーを消し、`self[%y] = 値`、
`%r[%y] = nil`。自分を返す。新しいキーは `hashNewKeyE`（引数の Hash があればそれで引く）。 -/
def hashTransformKeysBangM : MethodDef :=
  enumMethod "Hash" "transform_keys!" [cmpA] [enumOptU]
    (hashTransArgE "transform_keys!"
        (.seq (.assign enumS (.send .self "to_a" [])) (.seq (.assign enumR (.hash [.nil]))
          (.seq (.sendBlock (.var enumS) "each" [] [enumX] [enumX, enumY, cmpVar]
              (.seq (.assign enumY hashNewKeyE)
                (.seq (.ite (.send (.var enumR) "key?" [assocKeyE]) .nil (.send .self "delete" [assocKeyE]))
                  (.seq (.send .self "[]=" [.var enumY, assocValE]) (.send (.var enumR) "[]=" [.var enumY, .nil])))))
            .self))))

/-- `rb_hash_set_pair`: `ws` をブロックに渡した値が配列でなければ TypeError、長さが 2 でなければ ArgumentError。キーと値を
`%r` の Hash に入れる（同じキーなら後の値）。`own` は TypeError のメッセージに名前を出してよい自分のクラス。 -/
def setPairE (own : String) (ws : List Expr) : Expr :=
  .seq (.assign enumY (.yield ws))
    (.ite (.notOp (.isA (.var enumY) "Array"))
      (.raiseC "TypeError" (.interp [.str "wrong element type ", builtinClassNameE own (.var enumY), .str " (expected array)"]))
      (.ite (.binop .ne (.send (.var enumY) "length" []) (.int 2))
        (.raiseC "ArgumentError" (.interp [.str "element has wrong array length (expected 2, was ",
          .send (.var enumY) "length" [], .str ")"]))
        (.send (.var enumR) "[]=" [.send (.var enumY) "[]" [.int 0], .send (.var enumY) "[]" [.int 1]])))

/-- ブロックつきの `to_h`（`rb_hash_to_h_block`・`rb_hash_set_pair`）: 組ごとにキーと値の2つをブロックに渡し、その値が配列でなければ
TypeError、長さが 2 でなければ ArgumentError。キーと値を新しい Hash に入れる（同じキーなら後の値）。 -/
def hashToHBlkM : MethodDef :=
  enumMethod "Hash" "to_h" [] [] (enumNeedBlockE "to_h" (enumFoldE (.hash [.nil]) (setPairE "Hash" [assocKeyE, assocValE])))

/-- Hash の Enumerable のメソッドの続きと、Hash が自分で定義するブロックつきのメソッド。`min`・`max` は Enumerable の本体
（`enumerableMethods`）のまま。表の最後に置く（`builtinEnumTable`）。 -/
def hashMoreMethods : Methods :=
  [enumDropM "Hash", enumOneM "Hash" (hashPatCallE "one?"), enumGrepM "Hash" "grep" true hashEqqE,
   enumGrepM "Hash" "grep_v" false hashEqqE, enumEachEntryM "Hash",
   hashEachPartM "each_key" assocKeyE, hashEachPartM "each_value" assocValE,
   hashTransformM "transform_values" false, hashTransformM "transform_keys" true,
   hashTransformValuesBangM, hashTransformKeysBangM,
   -- docs/decisions/2026-12-15-hash-rest.md
   enumMethod "Hash" "cycle" [cmpA] [enumOptU] enumCycleE].map (fun m => { m with body := m.body.assocEach })

/-- Enumerator の Enumerable のメソッドの続き（docs/decisions/2026-12-14-builtin-enum-rest.md）: `compact`・`drop`・`grep`・`grep_v`・
ブロックつきの `each_entry`・`one?`。本体は Range・Hash と同じものを、`each` を `%each_pack`（値が2つなら配列1つにまとめる）にして使う。
CRuby 4.0.4 の enum.c では、`one?` だけがブロックに値を分けて渡し（`enum_yield`）、ほかは `ENUM_WANT_SVALUE` でまとめた値を使う。
そこで `one?` は `enumrValsE` で分ける。パターンの引数の `one?` は自分を呼び直さず（呼び直すとブロックが値を分けて受けてしまう）、
まとめた値を `hashEqqE` で比べる。`grep`・`grep_v` のパターンも `hashEqqE`（Array と Hash のパターンは `==`）。 -/
def enumrMoreMethods : Methods :=
  ([enumCompactM "Enumerator", enumDropM "Enumerator", enumGrepM "Enumerator" "grep" true hashEqqE,
    enumGrepM "Enumerator" "grep_v" false hashEqqE, enumEachEntryM "Enumerator"].map
      (fun m => { m with body := m.body.eachTo "%each_pack" })) ++
  [enumMethod "Enumerator" "one?" [cmpA] [enumOptU] (enumrValsE ((enumFoldE (.bool false)
    (.ite (.ite (.var enumU) enumCondE hashEqqE)
      (.ite (.var enumR) (.seq (.assign enumR (.bool false)) (.brk .nil)) (.assign enumR (.bool true))) .nil)).eachTo "%each_pack"))]

/-- ユーザーのクラスのオブジェクトの配列の `min(n)`・`max(n)`（`rb_nmin_run`）: n が負なら ArgumentError「negative size (n)」、
0 なら `<=>` を呼ばずに空の配列。ほかは並べた配列 `sorted`（`max` は逆順）の先頭の n 個。CRuby の `nmin_filter` が `<=>` を呼ぶ組と順は
`sort` と同じく意味論が写さないので、`sort` と同じ条件（`<=>` が副作用のない厳密な全順序）のときだけ値を返す。 -/
def objMinMaxNM (f : String) (sorted : Expr) : MethodDef :=
  enumMethod "Array" ("%obj_" ++ f ++ "_n") [cmpA] []
    (.ite (.binop .lt (.var cmpA) (.int 0)) (.raiseC "ArgumentError" (.interp [.str "negative size (", .var cmpA, .str ")"]))
      (.ite (.binop .eq (.var cmpA) (.int 0)) (.arr []) (.send sorted "first" [.var cmpA])))

/-- ユーザーのクラスのオブジェクトの配列の `min`・`max`・`sort`（`objCmpRoute`。docs/decisions/2026-12-08-user-cmp-sort.md）。
`min`・`max` は CRuby の `ary_min_generic`・`ary_max_generic` と同じく、先頭から順に `x <=> いまの最小` を呼ぶ
（Enumerable#min の本体と同じ）。`sort` はすべての組（自分どうしも。結果は使わない）を `%obj_cmp` で比べた表を作り、`%sort_ranked` で並べる。 -/
def aryObjMethods : Methods :=
  [enumMethod "Array" "%obj_min" [] [] (enumMinMaxE "Array" .lt),
   enumMethod "Array" "%obj_max" [] [] (enumMinMaxE "Array" .gt),
   enumMethod "Array" "%obj_sort" [] [] (.seq (.assign enumS (.arr []))
     (.seq (enumEachE (enumPushE enumS (.sendBlock .self "map" [] [enumY] [enumY]
        (.send .self "%obj_cmp" [.var enumX, .var enumY]))))
       (.send .self "%sort_ranked" [.var enumS]))),
   -- docs/decisions/2026-12-14-comparable-rest.md
   enumMethod "Array" "%obj_sort!" [] [] (.send .self "replace" [.send .self "sort" []]),
   objMinMaxNM "min" (.send .self "sort" []),
   objMinMaxNM "max" (.send (.send .self "sort" []) "reverse" []),
   enumMethod "Array" "%obj_sort_by" [cmpA] [] (.seq (.assign enumS (.arr []))
     (.seq (.sendBlock (.var cmpA) "each" [] [enumX] [enumX, enumY, cmpVar]
        (enumPushE enumS (.sendBlock (.var cmpA) "map" [] [enumY] [enumY]
          (.send (.var cmpA) "%obj_cmp" [.var enumX, .var enumY]))))
       (.send .self "%sort_ranked" [.var enumS])))]

/-- 組み込みのクラス `c` に使う Enumerable の本体。Hash は `each` を `%each_assoc` に置き換える。 -/
def builtinEnumMethods (c : String) : Methods :=
  -- Array・Range は自分の zip・minmax（Range の zip は Enumerable#zip）
  let own := if c = "Array" then [enumZipM c true, enumMinmaxM c true, enumMinmaxByM c]
    else if c = "Range" then [enumZipM c false, enumMinmaxM c true, enumMinmaxByM c] else enumZipMinmaxMethods c
  -- Enumerator を作るメソッドを先に置き、ブロックの要る本体はブロックなしなら Enumerator を返す
  -- Range は自分の `first`（`rangeFirstM`。表を前から探すので Enumerable の `first` より先に置く）
  -- Hash は自分の `to_h { }`（`hashToHBlkM`。キーと値の2つをブロックに渡すので Enumerable の `to_h` より先に置く）
  let ms := (if c = "Range" then [rangeFirstM, rangeLastM] ++ rangeMoreMethods else if c = "Hash" then [hashToHBlkM] else []) ++
    (enumrMakers c).map (enumrMakerM c) ++
    -- Array の自分の take_while・drop_while
    (if c = "Array" then aryWhileMethods ++ aryBlockMethods ++ aryObjMethods ++ aryRestMethods ++ aryMoreMethods else []) ++
    (enumerableMethods c ++ enumMoreMethods c false ++ own ++ enumSliceWhenMethods c).map (enumrWrapM c) ++
    -- 組の配列 `[x, pr]` のメソッド（Array だけ）
    (if c = "Array" then enumChunkFwdMethods ++ lazyMethods else [])
  if c = "Hash" then ms.map (fun m => { m with body := m.body.assocEach }) else ms

/-- `Kernel#loop`（`harness/ast.rb` がブロックつきの `loop` を内部の名前 `%loop`・`%loop_v` のトップレベルの
呼び出しに読む）。ブロックを繰り返し呼び、StopIteration で止まる。値を使わない位置（`%loop`）なら nil。
値を使う位置（`%loop_v`）は、CRuby と同じく StopIteration の `result`（`next` なら `each` の値、`raise StopIteration` なら nil）。
`break v` の値はどちらも v（ブロックの `break` は呼び出しまで抜ける）。 -/
def loopStopVar : String := "%stop"

def loopM (used : Bool) : MethodDef :=
  { name := if used then "%loop_v" else "%loop", params := [],
    body := if used then
        .rescue (.whileLoop (.bool true) (.yield [])) [{ classes := ["StopIteration"], var := some (.var loopStopVar) }]
          [.send (.var loopStopVar) "%result" []]
      else .rescue (.whileLoop (.bool true) (.yield [])) [{ classes := ["StopIteration"], var := none }] [.nil] }

/-! ### Integer の配列を返すメソッドと gcd・lcm（docs/decisions/2026-12-13-int-arrays.md）

`digits`・`divmod`・`coerce`・`gcd`・`lcm`・`gcdlcm` は、本体を意味論の式で書いて組み込みのメソッドの表（`builtinEnumTable`）に置く。
名前は `builtinMethodNames` に入れないので、呼び出しは開いたクラスに足したメソッドと同じ道（`primSendO` の `inv`）を通り、
`invokeO` はプログラムのメソッド表を先に探す。プログラムが `class Integer` で同じ名前を定義していればそちらが呼ばれ、
CRuby で組み込みのメソッドを定義し直したときと同じになる（tests/programs/int_gcd_open.rb）。
`lcm`・`gcdlcm` の中の最大公約数は `%gcd`・`%lcm`（Ruby では定義できない名前）を呼ぶので、定義し直した `gcd` は使わない（CRuby と同じ）。 -/

/-- 本体の引数（`intArrMethods`。`gcd`・`lcm` は Spinel の builtins/integer.rb と同じ名前にする）。 -/
def intArgO : String := "other"

/-- `gcd` の本体。Spinel の builtins/integer.rb の `Integer#gcd` と同じ式（tests/programs/int_gcd_open.rb を読んだ形と一致する）。
符号のついたまま `a, b = b, a % b` を回し、最後に絶対値をとる（3e1072e301 の形。2026.10.25 は先に絶対値をとっていたので、
int64 の最小値の `gcd` が Spinel モードで RangeError だった）。Integer でない引数は TypeError「not an integer」（CRuby も同じ）。 -/
def intGcdE : Expr :=
  .ite (.isA (.var intArgO) "Integer")
    (.seq (.assign "a" .self)
      (.seq (.assign "b" (.var intArgO))
        (.seq (.whileLoop (.binop .ne (.var "b") (.int 0)) (.masgn [.var "a", .var "b"] [.var "b", .binop .mod (.var "a") (.var "b")]))
          (.ite (.binop .lt (.var "a") (.int 0)) (.neg (.var "a")) (.var "a")))))
    (.raiseC "TypeError" (.str "not an integer"))

/-- `lcm` の本体。Spinel の `Integer#lcm` と同じ式だが、最大公約数は定義し直せない `%gcd` で求める（どちらかが 0 なら 0、
ほかは `|self| / gcd * |other|`）。 -/
def intLcmE : Expr :=
  .ite (.isA (.var intArgO) "Integer")
    (.ite (.orOp (.binop .eq .self (.int 0)) (.binop .eq (.var intArgO) (.int 0))) (.int 0)
      (.seq (.assign "g" (.send .self "%gcd" [.var intArgO]))
        (.seq (.assign "a" (.ite (.binop .lt .self (.int 0)) (.neg .self) .self))
          (.seq (.assign "b" (.ite (.binop .lt (.var intArgO) (.int 0)) (.neg (.var intArgO)) (.var intArgO)))
            (.binop .mul (.binop .div (.var "a") (.var "g")) (.var "b"))))))
    (.raiseC "TypeError" (.str "not an integer"))

/-- `n.chr`・`n.chr(enc)`: 128 以上 256 未満の `n.chr` と `enc` のあるものは、新しい String をヒープに置くので `nil.%conv("%chr", ...)`（`intChrO`）。 -/
def intChrE : Expr :=
  .ite (.var enumU)
    (.ite (.andOp (.binop .ge .self (.int 128)) (.binop .lt .self (.int 256))) (.send .nil "%conv" [.str "%chr", .self]) (.send .self "%chr" []))
    (.send .nil "%conv" [.str "%chr", .self, .var cmpA])

/-- `digits(base = 10)`。CRuby の `rb_int_digits` と同じ順に、負の受け手は Math::DomainError、負の base は「negative radix」、
2 未満の base は「invalid radix」の ArgumentError。0 は `[0]`。Integer でない base は意味論の対象外（CRuby は Float を切り捨てて使う）。 -/
def intDigitsE : Expr :=
  .ite (.binop .lt .self (.int 0)) (.raiseC "Math::DomainError" (.str "out of domain"))
    (.ite (.isA (.var intArgO) "Integer")
      (.ite (.binop .lt (.var intArgO) (.int 0)) (.raiseC "ArgumentError" (.str "negative radix"))
        (.ite (.binop .lt (.var intArgO) (.int 2)) (.raiseC "ArgumentError" (.interp [.str "invalid radix ", .var intArgO]))
          (.ite (.binop .eq .self (.int 0)) (.arr [.int 0])
            (.seq (.assign "r" (.arr []))
              (.seq (.assign "n" .self)
                (.seq (.whileLoop (.binop .gt (.var "n") (.int 0))
                    (.seq (.send (.var "r") "push" [.binop .mod (.var "n") (.var intArgO)])
                      (.assign "n" (.binop .div (.var "n") (.var intArgO)))))
                  (.var "r")))))))
      (outOfModelE "Integer#digits with a base that is not an Integer"))

/-- `coerce(o)`。Integer は `[o, self]`、Float は `[o, self.to_f]`、nil・true・false は TypeError。
String（CRuby は `Float(o)` で読む）などほかの値は意味論の対象外。 -/
def intCoerceE : Expr :=
  .ite (.isA (.var intArgO) "Integer") (.arr [.var intArgO, .self])
    (.ite (.isA (.var intArgO) "Float") (.arr [.var intArgO, .send .self "to_f" []])
      (.ite (.orOp (.binop .eq (.var intArgO) .nil) (.orOp (.binop .eq (.var intArgO) (.bool true)) (.binop .eq (.var intArgO) (.bool false))))
        (.raiseC "TypeError" (.interp [.str "can't convert ", .send (.var intArgO) "inspect" [], .str " into Float"]))
        (outOfModelE "Integer#coerce with an argument that is not a number, nil, true or false")))

/-- Integer の配列を返すメソッドと `gcd`・`lcm` の表。 -/
def intArrMethods : Methods :=
  [enumMethod "Integer" "digits" [intArgO] [.int 10] intDigitsE,
   -- docs/decisions/2026-12-24-byte-literals.md
   enumMethod "Integer" "chr" [cmpA] [enumOptU] intChrE,
   enumMethod "Integer" "divmod" [intArgO] []
     (.arr [.send .self "%divmod_q" [.var intArgO], .send .self "modulo" [.var intArgO]]),
   enumMethod "Integer" "coerce" [intArgO] [] intCoerceE,
   enumMethod "Integer" "gcd" [intArgO] [] intGcdE,
   enumMethod "Integer" "%gcd" [intArgO] [] intGcdE,
   enumMethod "Integer" "lcm" [intArgO] [] intLcmE,
   enumMethod "Integer" "%lcm" [intArgO] [] intLcmE,
   enumMethod "Integer" "gcdlcm" [intArgO] []
     (.ite (.isA (.var intArgO) "Integer")
       (.arr [.send .self "%gcd" [.var intArgO], .send .self "%lcm" [.var intArgO]])
       (.raiseC "TypeError" (.str "not an integer")))]

/-- Integer・Float の `===` は `==`（CRuby の `rb_int_equal`・`rb_float_equal`）。引数がユーザーのクラスのオブジェクトなら、その `==` を
呼ぶ（`binopD`）。docs/decisions/2026-12-24-number-case-equality.md -/
def numCaseEqMethods : Methods :=
  ["Integer", "Float"].map (fun c => enumMethod c "===" [cmpA] [] (.opCall .eq .self (.var cmpA)))

/-! ### Float の配列を返すメソッドと Integer の rect・polar（docs/decisions/2026-12-13-float-arrays.md）

`intArrMethods` と同じく、本体を意味論の式で書いて組み込みのメソッドの表に置く。 -/

/-- Float の `coerce(o)`（CRuby の `num_coerce`）。Float は `[o, self]`、Integer は `[o.to_f, self]`、nil・true・false は TypeError。
String（CRuby は `Float(o)` で読む）などほかの値は意味論の対象外。 -/
def floatCoerceE : Expr :=
  .ite (.isA (.var intArgO) "Float") (.arr [.var intArgO, .self])
    (.ite (.isA (.var intArgO) "Integer") (.arr [.send (.var intArgO) "to_f" [], .self])
      (.ite (.orOp (.binop .eq (.var intArgO) .nil) (.orOp (.binop .eq (.var intArgO) (.bool true)) (.binop .eq (.var intArgO) (.bool false))))
        (.raiseC "TypeError" (.interp [.str "can't convert ", .send (.var intArgO) "inspect" [], .str " into Float"]))
        (outOfModelE "Float#coerce with an argument that is not a number, nil, true or false")))

/-- `rect`・`rectangular`（CRuby の `numeric_rect`）は `[self, 0]`、`polar`（`numeric_polar`）は `[abs, arg]`。 -/
def numRectPolarMethods (c : String) : Methods :=
  [enumMethod c "rect" [] [] (.arr [.self, .int 0]),
   enumMethod c "rectangular" [] [] (.arr [.self, .int 0]),
   enumMethod c "polar" [] [] (.arr [.send .self "abs" [], .send .self "arg" []])]

/-- Float の配列を返すメソッドと、Integer の `rect`・`polar` の表。 -/
def floatArrMethods : Methods :=
  [enumMethod "Float" "divmod" [intArgO] []
     (.arr [.send .self "%divmod_q" [.var intArgO], .send .self "%divmod_r" [.var intArgO]]),
   enumMethod "Float" "coerce" [intArgO] [] floatCoerceE] ++
  numRectPolarMethods "Float" ++ numRectPolarMethods "Integer"

/-! ### Regexp・MatchData の本体（docs/decisions/2026-12-13-regexp.md）

Regexp・MatchData は値オブジェクト（`.obj`）なので、メソッドの呼び出しはメソッド表を探す。その本体をここに置く。
照合などの中身は String の内部のメソッド（`reStrSend`・`strAllocO` の `%md_arr`）で、受け手の文字列は使わない（`""`）。 -/

/-- `"".%名前("メソッド名", self, 引数…)`。 -/
def reGateE (gate : String) (f : String) (ps : List String) : Expr :=
  .send (.str "") gate (.str f :: .self :: ps.map .var)

/-- 引数を省いた印を作る式。 -/
def reNoArgE : Expr := .send (.str "") "%rx" [.str "%none", .nil]

/-- 照合する対象: Symbol は名前の文字列にする（CRuby の `reg_operand`）。 -/
def reSubjE : Expr := .ite (.isA (.var "%s") "Symbol") (.send (.var "%s") "to_s" []) (.var "%s")

/-- Encoding の本体（docs/decisions/2026-12-15-string-unpack.md。`encSend`）。 -/
def encodingMethods : Methods :=
  let en (f : String) (ps : List String) : MethodDef := enumMethod "Encoding" f ps [] (reGateE "%rx" f ps)
  [en "name" [], en "to_s" [], en "inspect" [], en "==" ["%x"], en "eql?" ["%x"], en "ascii_compatible?" [], en "dummy?" []]

/-- Class の本体（`classSend` と、`nilConvO` の `%class_case`）。 -/
def classMethods : Methods :=
  let cl (f : String) (ps : List String) : MethodDef := enumMethod "Class" f ps [] (reGateE "%rx" f ps)
  [cl "name" [], cl "to_s" [], cl "inspect" [], cl "==" ["%x"], cl "eql?" ["%x"],
   enumMethod "Class" "===" [cmpA] [] (.send .nil "%conv" [.str "%class_case", .self, .var cmpA])]

/-- 組み込みのクラスのうち `objIntrospect` がユーザーのクラスと区別しないものの `respond_to?`。組み込みのメソッドの一覧を見ないので
false と答えてしまう。意味論の対象外にする。 -/
def respondToOomMethods : Methods :=
  ["Time", "Class", "Encoding", "Thread::Mutex", "Thread::Queue"].map fun c =>
    enumMethod c "respond_to?" [cmpA, enumX] [.nil] (outOfModelE s!"{c}#respond_to?")

/-- Regexp の本体。`match`・`match?`・`=~`（`%tilde`）は対象の文字列の内部のメソッド `%re_match`・`%re_match_p` を呼ぶ
（nil なら nil・false）。 -/
def regexpMethods : Methods :=
  let rx (f : String) (ps : List String) : MethodDef := enumMethod "Regexp" f ps [] (reGateE "%rx" f ps)
  let isNil : Expr := .binop .eq (.var "%s") .nil
  let matchE : Expr := .ite isNil .nil (.send reSubjE "%re_match" [.self, .var "%p"])
  [rx "source" [], rx "to_s" [], rx "inspect" [], rx "options" [], rx "casefold?" [], rx "fixed_encoding?" [], rx "encoding" [],
   rx "==" ["%x"], rx "eql?" ["%x"],
   -- ブロックつきの `match` は、当たれば MatchData をブロックに渡してその値、当たらなければ nil（CRuby 4.0.4 の `rb_reg_match_m`）
   enumMethod "Regexp" "match" ["%s", "%p"] [.int 0]
     (.seq (.assign "%m" matchE) (.ite (.andOp .blockGiven (.binop .ne (.var "%m") .nil)) (.yield [.var "%m"]) (.var "%m"))),
   enumMethod "Regexp" "%match_md" ["%s", "%p"] [.int 0] matchE,
   enumMethod "Regexp" "match?" ["%s", "%p"] [.int 0]
     (.ite isNil (.bool false) (.send reSubjE "%re_match_p" [.self, .var "%p"])),
   enumMethod "Regexp" "%tilde" ["%s"] [] (.ite isNil .nil (.send reSubjE "%re_match" [.self, .int 0])),
   enumMethod "Regexp" "===" ["%s"] []
     (.ite (.orOp (.isA (.var "%s") "String") (.isA (.var "%s") "Symbol"))
       (.send reSubjE "%re_match_p" [.self, .int 0]) (.bool false)),
   -- `~re`（`rb_reg_match2`）は `$_` と照合するが、spinelean の Ruby は `$_` を読み書きしない（`gets` もない）ので `$_` はいつも nil で、
   -- 値は nil（`$~` を読むスコープの `~` は `harness/ast.rb` が読まない）。`timeout` はリテラルの正規表現には決めた時間がないので nil
   -- （docs/decisions/2026-12-16-struct-regexp-string-rest.md）
   enumMethod "Regexp" "~" [] [] .nil,
   enumMethod "Regexp" "timeout" [] [] .nil,
   enumMethod "Regexp" "names" [] [] (reGateE "%re_alloc" "rx_names" []),
   enumMethod "Regexp" "named_captures" [] [] (reGateE "%re_alloc" "rx_named_captures" [])]

/-- MatchData の本体。 -/
def matchDataMethods : Methods :=
  let md (f : String) (ps : List String) : MethodDef := enumMethod "MatchData" f ps [] (reGateE "%md" f ps)
  let mda (f : String) (ps : List String) : MethodDef := enumMethod "MatchData" f ps [] (reGateE "%md_arr" f ps)
  [enumMethod "MatchData" "[]" ["%i", "%l"] [reNoArgE] (reGateE "%re_alloc" "md_aref" ["%i", "%l"]), md "to_s" [], md "pre_match" [], md "post_match" [], md "string" [], md "regexp" [], md "size" [],
   md "length" [], md "begin" ["%i"], md "end" ["%i"], md "bytebegin" ["%i"], md "byteend" ["%i"], md "match" ["%i"], md "match_length" ["%i"], md "inspect" [],
   md "==" ["%x"], md "eql?" ["%x"],
   mda "captures" [], mda "deconstruct" [], mda "to_a" [], mda "offset" ["%i"], mda "byteoffset" ["%i"], mda "names" [],
   enumMethod "MatchData" "values_at" ["%a", "%b", "%c"] [reNoArgE, reNoArgE, reNoArgE]
     (reGateE "%md_arr" "values_at" ["%a", "%b", "%c"]),
   enumMethod "MatchData" "named_captures" [] [] (reGateE "%re_alloc" "md_named_captures" [])]

/-! ### Set（docs/decisions/2026-12-14-set.md）

Set は、組み込みのクラスだがユーザーのクラスと同じ形で持つ。`Set.new` が作るオブジェクトはヒープの `.fields` で、
インスタンス変数 `@h` に Hash（要素 → true。挿入順）を1つ持つ。メソッドは `Set#f` の名前で意味論の式に書き、
`builtinEnumTable` に置く（`harness/ast.rb` は `Set.new(e)`・`Set[a, b]` を `Set.new` に、`x.to_set` を `to_set` の呼び出しに読む）。
要素の比べ方・入れられる値は Hash のキーと同じ（`hashKeyLike`）。手順は CRuby 4.0.4 の Set と同じ並びになるように書いた
（`&` は小さいほうの Set を回す、`^` は自分の複製に相手の要素を足したり消したりする、など）。 -/

/-- Set の要素の Hash（`@h`）。 -/
def setH : Expr := .ivar "@h"
/-- 要素を挿入順に並べた新しい配列。 -/
def setKeysE : Expr := .send setH "keys" []
/-- `Set.new(e)`。 -/
def setNewE (e : Expr) : Expr := .new "Set" [e]
/-- 回している `each` の数（`%iter`）を `d` だけ増やす。 -/
def setIterAddE (d : Int) : Expr := .ivarSet "%iter" (.binop .add (.ivar "%iter") (.int d))
/-- 凍結した Set なら FrozenError（メッセージは `self` の inspect。docs/decisions/2026-12-23-set-hash-rest.md）、そうでなければ `e`。
CRuby の `rb_check_frozen` と同じく、引数や `each` の途中かを見る前に調べる。 -/
def setThawE (e : Expr) : Expr := .seq (.send .nil "%conv" [.str "%thawed", .self]) e
/-- 要素を同一性で比べる Set か（`compare_by_identity?`）。 -/
def setIdE : Expr := .send setH "compare_by_identity?" []
/-- `xs`（Array・Range・Set）の要素を入れた、自分と同じ比べ方の新しい Set（CRuby が `rb_obj_dup(set)` から作るもの）。 -/
def setLikeE (xs : Expr) : Expr :=
  .ite setIdE (.send (.send (setNewE .nil) "compare_by_identity" []) "merge" [xs]) (setNewE xs)
/-- `each` の途中か（`%iter` が 0 より大きい）。 -/
def setIterE : Expr := .binop .gt (.ivar "%iter") (.int 0)
/-- 要素を `{ |%x| body }` で回す。回す前の要素を順に、まだ入っているものだけ渡す（CRuby は回している間に消した要素を飛ばし、
新しい要素を足すのは RuntimeError なので、これで同じ順になる）。回している間は `%iter` を増やし、どう抜けても戻す。 -/
def setEachE (body : Expr) : Expr :=
  .seq (setIterAddE 1)
    (.ensure (.sendBlock setKeysE "each" [] [enumX] [enumX, enumY, cmpVar] (.ite (.send setH "%own?" [.var enumX]) body .nil))
      (setIterAddE (-1)))
/-- Hash のキーか Set の要素にした Set（`%keyed`）を書き換えるなら意味論の対象外（`hashSetKeyO`）。 -/
def setKeyedE (e : Expr) : Expr :=
  .ite (.ivar "%keyed") (outOfModelE "changing a Set that is a Hash key or an element of a Set") e
/-- `each` の途中なら RuntimeError（メッセージ `m`）。 -/
def setIterErrE (m : String) (e : Expr) : Expr := .ite setIterE (.raiseC "RuntimeError" (.str m)) e
/-- `add`・`<<`・`add?` の本体: もうあれば `dup`、なければ（`each` の途中なら RuntimeError）足して `ret`。 -/
def setAddE (ret dup : Expr) : Expr :=
  setThawE (.ite (.send setH "key?" [.var cmpA]) dup
    (setIterErrE "can't add a new item into set during iteration" (setKeyedE (.seq (.send setH "[]=" [.var cmpA, .bool true]) ret))))
/-- 配列 `arr` を `{ |%x| body }` で回す。 -/
def setArrEachE (arr : Expr) (body : Expr) : Expr := .sendBlock arr "each" [] [enumX] [enumX, enumY, cmpVar] body
/-- 引数 `%a` が Array・Range・Set のどれかなら `body`、Hash なら意味論の対象外、ほかは ArgumentError（`do_with_enum`）。 -/
def setEnumArgE (body : Expr) : Expr :=
  .ite (.orOp (.isA (.var cmpA) "Array") (.orOp (.isA (.var cmpA) "Set") (.isA (.var cmpA) "Range"))) body
    (.ite (.isA (.var cmpA) "Hash") (outOfModelE "Set operation with a Hash argument")
      (.raiseC "ArgumentError" (.str "value must be enumerable")))
/-- 引数 `%a` が Set なら `body`、そうでなければ ArgumentError（`value must be a set`）。 -/
def setSetArgE (body : Expr) : Expr :=
  .ite (.isA (.var cmpA) "Set") body (.raiseC "ArgumentError" (.str "value must be a set"))
/-- 引数 `%a` の要素の配列。 -/
def setArgToA : Expr := .send (.var cmpA) "to_a" []
/-- `merge` の引数1つ分: `%a` に `e` を入れて、要素を足す。 -/
def setMergeOneE (e : Expr) : Expr :=
  .seq (.assign cmpA e) (setEnumArgE (setArrEachE setArgToA (.send setH "[]=" [.var enumX, .bool true])))
/-- ブロックなしなら Enumerator を返すので意味論の対象外。 -/
def setNeedBlockE (f : String) (e : Expr) : Expr :=
  .ite .blockGiven e (outOfModelE s!"Set#{f} without a block (an Enumerator)")

def setM (f : String) (ps : List String) (ds : List Expr) (body : Expr) : MethodDef := enumMethod "Set" f ps ds body

/-- `merge` の4つ目の引数を省略したら true を入れる変数と、その既定値の式。 -/
def enumOptNVar : String := "%o4"
def enumOptN : Expr := .seq (.assign enumOptNVar (.bool true)) .nil

/-- ブロックつきの `min`・`max`（`op` は `.lt`・`.gt`）。数なしは Enumerable の `min_ii`・`max_ii` と同じ順に
`yield(要素, いまの値)` を呼ぶ（`each` の途中なのでブロックの中で新しい要素を足すと RuntimeError）。
数 n つきは CRuby の `rb_nmin_run` がブロックを呼ぶ組と順を `ruby_qsort` で決めるので、ブロックつきの `sort`
（`sortBlockO`。ブロックが副作用を持たず、全前順序で、等しい組が同じ値のときだけ）で並べた列の先頭（`max` は末尾から）n 個にする。 -/
def setMinMaxBlkE (f : String) (op : BinOp) : Expr := enumMinMaxBlkE "Set" f op (.assign enumR setKeysE)

/-- `self` が `%a` の部分集合か（要素がどれも `%a` に入っているか）。 -/
def setSubsetE : Expr :=
  .sendBlock setKeysE "all?" [] [enumX] [enumX, enumY, cmpVar] (.send (.var cmpA) "include?" [.var enumX])

/-- 引数 `%a` と共通の要素があるか（`intersect?`）: 自分より大きい Set なら自分の要素を、ほかは引数の要素を回して、もう一方の `include?`
で調べる（比べ方の違う Set どうしでは、どちらを回すかで結果が変わる）。 -/
def setIntersectE : Expr :=
  .ite (.andOp (.isA (.var cmpA) "Set") (.binop .gt (.send (.var cmpA) "size" []) (.send setH "size" [])))
    (.sendBlock setKeysE "any?" [] [enumX] [enumX, enumY, cmpVar] (.send (.var cmpA) "include?" [.var enumX]))
    (.sendBlock setArgToA "any?" [] [enumX] [enumX, enumY, cmpVar] (.send .self "include?" [.var enumX]))

/-- `delete_if`・`keep_if` の本体: 要素ごとにブロックを呼び、真（偽）なら消す。self を返す。 -/
def setDelIfE (f : String) (del : Bool) : Expr :=
  setNeedBlockE f (setThawE <| setKeyedE <| .seq (setEachE (.ite (.yield [.var enumX]) (if del then .send setH "delete" [.var enumX] else .nil)
    (if del then .nil else .send setH "delete" [.var enumX]))) .self)

/-- `select!`・`reject!`: 前の数を `%i` に覚え、`keep_if`・`delete_if` の後で数が変わらなければ nil。 -/
def setBangE (f : String) (del : Bool) : Expr :=
  setNeedBlockE f (.seq (.assign enumI (.send setH "size" [])) (.seq (setDelIfE f del)
    (.ite (.binop .eq (.send setH "size" []) (.var enumI)) .nil .self)))

/-- Set のメソッド（CRuby 4.0.4 の Set。メソッドの選び方・並べ方は上の見出し）。`merge` などの複数の引数は1つだけ。 -/
def setMethods : Methods :=
  [{ name := ctorName "Set", params := [ctorKey, cmpA], defaults := [.nil],
     body := .seq (.assign ctorKey (.send (.var ctorKey) "%alloc" []))
       (.seq (.ivarSet "@h" (.hash [.nil])) (.seq (.ivarSet "%iter" (.int 0))
         (.seq (.ite (.isA (.var cmpA) "NilClass") .nil
             (.sendBlock (.var cmpA) "each" [] [enumX] [enumX]
               (.send setH "[]=" [.var enumX, .bool true])))
           (.var ctorKey)))) },
   setM "size" [] [] (.send setH "size" []), setM "length" [] [] (.send setH "size" []),
   setM "empty?" [] [] (.send setH "empty?" []),
   setM "include?" [cmpA] [] (.send setH "key?" [.var cmpA]), setM "member?" [cmpA] [] (.send setH "key?" [.var cmpA]),
   setM "===" [cmpA] [] (.send setH "key?" [.var cmpA]),
   setM "to_a" [] [] setKeysE, setM "to_set" [] [] .self,
   setM "compare_by_identity?" [] [] setIdE,
   setM "compare_by_identity" [] [] (.ite setIdE .self (setThawE (setIterErrE "compare_by_identity during iteration" (setKeyedE
     (.seq (.ivarSet "@h" (.send setH "%by_identity" [])) .self))))),
   setM "dup" [] [] (setLikeE .self),
   setM "reset" [] [] (setThawE (setIterErrE "reset during iteration" .self)),
   setM "to_s" [] [] (.interp [.self]), setM "inspect" [] [] (.interp [.self]),
   setM "each" [] [] (setNeedBlockE "each" (.seq (setEachE (.yield [.var enumX])) .self)),
   setM "add" [cmpA] [] (setAddE .self .self),
   setM "<<" [cmpA] [] (setAddE .self .self),
   setM "add?" [cmpA] [] (setAddE .self .nil),
   setM "delete" [cmpA] [] (setThawE (.ite (.send setH "key?" [.var cmpA]) (setKeyedE (.seq (.send setH "delete" [.var cmpA]) .self)) .self)),
   setM "delete?" [cmpA] [] (setThawE (.ite (.send setH "key?" [.var cmpA]) (setKeyedE (.seq (.send setH "delete" [.var cmpA]) .self)) .nil)),
   setM "clear" [] [] (setThawE (setKeyedE (.seq (.send setH "clear" []) .self))),
   setM "==" [cmpA] []
     (.andOp (.isA (.var cmpA) "Set") (.andOp (.binop .eq (.send setH "size" []) (.send (.var cmpA) "size" []))
       -- 比べ方の違う Set は、空でなければ等しくない
       (.andOp (.orOp (.send setH "empty?" []) (.binop .eq setIdE (.send (.var cmpA) "compare_by_identity?" []))) setSubsetE))),
   setM "eql?" [cmpA] [] (.opCall .eq .self (.var cmpA)),
   setM "!=" [cmpA] [] (.notOp (.opCall .eq .self (.var cmpA))),
   -- 集合の演算（結果は新しい Set）
   setM "|" [cmpA] [] (setEnumArgE (setLikeE (.binop .add setKeysE setArgToA))),
   setM "+" [cmpA] [] (setEnumArgE (setLikeE (.binop .add setKeysE setArgToA))),
   setM "union" [cmpA] [] (setEnumArgE (setLikeE (.binop .add setKeysE setArgToA))),
   setM "-" [cmpA] [] (setEnumArgE (.seq (.assign enumR (setLikeE (.var cmpA)))
     (setLikeE (.sendBlock setKeysE "reject" [] [enumX] [enumX, enumY, cmpVar] (.send (.var enumR) "include?" [.var enumX]))))),
   setM "difference" [cmpA] [] (setEnumArgE (.seq (.assign enumR (setLikeE (.var cmpA)))
     (setLikeE (.sendBlock setKeysE "reject" [] [enumX] [enumX, enumY, cmpVar] (.send (.var enumR) "include?" [.var enumX]))))),
   setM "&" [cmpA] [] (setEnumArgE (.ite (.andOp (.isA (.var cmpA) "Set") (.binop .gt (.send (.var cmpA) "size" []) (.send setH "size" [])))
     (setNewE (.sendBlock setKeysE "select" [] [enumX] [enumX, enumY, cmpVar] (.send (.var cmpA) "include?" [.var enumX])))
     (setNewE (.sendBlock setArgToA "select" [] [enumX] [enumX, enumY, cmpVar] (.send .self "include?" [.var enumX]))))),
   setM "intersection" [cmpA] [] (setEnumArgE (.ite (.andOp (.isA (.var cmpA) "Set") (.binop .gt (.send (.var cmpA) "size" []) (.send setH "size" [])))
     (setNewE (.sendBlock setKeysE "select" [] [enumX] [enumX, enumY, cmpVar] (.send (.var cmpA) "include?" [.var enumX])))
     (setNewE (.sendBlock setArgToA "select" [] [enumX] [enumX, enumY, cmpVar] (.send .self "include?" [.var enumX]))))),
   setM "^" [cmpA] [] (setEnumArgE (.seq (.assign enumR (setLikeE .self))
     -- Set でない引数は、先に Set にする（重なる要素は1回だけ）
     (.seq (setArrEachE (.send (.ite (.isA (.var cmpA) "Set") (.var cmpA) (setNewE (.var cmpA))) "to_a" []) (.ite (.send (.var enumR) "include?" [.var enumX]) (.send (.var enumR) "delete" [.var enumX])
       (.send (.var enumR) "add" [.var enumX]))) (.var enumR)))),
   -- 部分集合の比べ方
   setM "subset?" [cmpA] [] (setSetArgE (.andOp (.binop .le (.send setH "size" []) (.send (.var cmpA) "size" [])) setSubsetE)),
   setM "<=" [cmpA] [] (setSetArgE (.andOp (.binop .le (.send setH "size" []) (.send (.var cmpA) "size" [])) setSubsetE)),
   setM "superset?" [cmpA] [] (setSetArgE (.send (.var cmpA) "subset?" [.self])),
   setM ">=" [cmpA] [] (setSetArgE (.send (.var cmpA) "subset?" [.self])),
   setM "proper_subset?" [cmpA] [] (setSetArgE (.andOp (.binop .lt (.send setH "size" []) (.send (.var cmpA) "size" [])) setSubsetE)),
   setM "<" [cmpA] [] (setSetArgE (.andOp (.binop .lt (.send setH "size" []) (.send (.var cmpA) "size" [])) setSubsetE)),
   setM "proper_superset?" [cmpA] [] (setSetArgE (.send (.var cmpA) "proper_subset?" [.self])),
   setM ">" [cmpA] [] (setSetArgE (.send (.var cmpA) "proper_subset?" [.self])),
   setM "<=>" [cmpA] []
     (.ite (.isA (.var cmpA) "Set")
       (.ite (.binop .lt (.send setH "size" []) (.send (.var cmpA) "size" []))
         (.ite (.send .self "proper_subset?" [.var cmpA]) (.int (-1)) .nil)
         (.ite (.binop .gt (.send setH "size" []) (.send (.var cmpA) "size" []))
           (.ite (.send .self "proper_superset?" [.var cmpA]) (.int 1) .nil)
           (.ite setSubsetE (.int 0) .nil)))
       .nil),
   setM "intersect?" [cmpA] [] (setEnumArgE setIntersectE),
   setM "disjoint?" [cmpA] [] (setEnumArgE (.notOp setIntersectE)),
   -- 自分を書き換えるメソッド
   -- `merge(*enums)`: 引数は4つまで（`harness/ast.rb` がそれより多い `merge` を断る）。`each` の途中なら引数を見る前に RuntimeError
   setM "merge" [cmpA, cmpB, enumH, enumN] [enumOptU, enumOptV, enumOptU3, enumOptN]
     (setThawE (setIterErrE "cannot add to set during iteration" (setKeyedE
       (.ite (.var enumU) .self (.seq (setMergeOneE (.var cmpA))
         (.ite (.var enumV) .self (.seq (setMergeOneE (.var cmpB))
           (.ite (.var enumU3) .self (.seq (setMergeOneE (.var enumH))
             (.ite (.var enumOptNVar) .self (.seq (setMergeOneE (.var enumN)) .self))))))))))),
   setM "subtract" [cmpA] [] (setThawE (setEnumArgE (setKeyedE (.seq (setArrEachE setArgToA (.send setH "delete" [.var enumX])) .self)))),
   -- `replace`: 引数が Set なら、比べ方も引数に合わせる
   setM "replace" [cmpA] [] (setThawE (setIterErrE "cannot replace set during iteration" (setEnumArgE (setKeyedE
     (.seq (.assign enumR setArgToA) (.seq (.ite (.isA (.var cmpA) "Set")
         (.ivarSet "@h" (.ite (.send (.var cmpA) "compare_by_identity?" []) (.send (.hash [.nil]) "%by_identity" []) (.hash [.nil])))
         (.send setH "clear" []))
       (.seq (setArrEachE (.var enumR) (.send setH "[]=" [.var enumX, .bool true])) .self))))))),
   setM "map!" [] [] (setNeedBlockE "map!" (setThawE (.seq (.assign enumR (.arr [])) (.seq (setEachE (enumPushE enumR (.yield [.var enumX])))
     (setIterErrE "cannot replace set during iteration" (setKeyedE
       (.seq (.ivarSet "@h" (.hash [.nil])) (.seq (setArrEachE (.var enumR) (.send setH "[]=" [.var enumX, .bool true])) .self)))))))),
   setM "collect!" [] [] (setNeedBlockE "collect!" (setThawE (.seq (.assign enumR (.arr [])) (.seq (setEachE (enumPushE enumR (.yield [.var enumX])))
     (setIterErrE "cannot replace set during iteration" (setKeyedE
       (.seq (.ivarSet "@h" (.hash [.nil])) (.seq (setArrEachE (.var enumR) (.send setH "[]=" [.var enumX, .bool true])) .self)))))))),
   setM "delete_if" [] [] (setDelIfE "delete_if" true), setM "reject!" [] [] (setBangE "reject!" true),
   setM "keep_if" [] [] (setDelIfE "keep_if" false), setM "select!" [] [] (setBangE "select!" false),
   setM "filter!" [] [] (setBangE "filter!" false),
   setM "classify" [] [] (setNeedBlockE "classify" (.seq (.assign enumR (.hash [.nil])) (.seq (setEachE
     (.seq (.assign enumS (.yield [.var enumX]))
       (.ite (.send (.var enumR) "key?" [.var enumS]) (.send (.send (.var enumR) "[]" [.var enumS]) "add" [.var enumX])
         (.send (.var enumR) "[]=" [.var enumS, setNewE (.arr [.var enumX])])))) (.var enumR)))),
   setM "join" [cmpA] [enumOptU] (.ite (.var enumU) (.send setKeysE "join" []) (.send setKeysE "join" [.var cmpA])),
   -- docs/decisions/2026-12-14-set-rest.md
   enumGrepM "Set" "grep" true (.send (.var cmpA) "===" [.var enumX]),
   enumGrepM "Set" "grep_v" false (.send (.var cmpA) "===" [.var enumX]),
   -- `flatten`: 要素の Set を（その要素の Set も）開いた新しい Set
   setM "flatten" [] [] (.seq (.assign enumR (setNewE .nil)) (.seq (setEachE
     (.ite (.isA (.var enumX) "Set") (.send (.var enumR) "merge" [.send (.var enumX) "flatten" []]) (.send (.var enumR) "add" [.var enumX])))
     (.var enumR))),
   -- `flatten!`: 要素に Set があれば `replace(flatten)` で自分、なければ nil
   setM "flatten!" [] [] (.ite (.sendBlock setKeysE "any?" [] [enumX] [enumX, enumY, cmpVar] (.isA (.var enumX) "Set"))
     (.send .self "replace" [.send .self "flatten" []]) .nil),
   -- `divide`: 引数1つのブロック（`harness/ast.rb` が引数2つのブロックを断る）は `Set.new(classify { ... }.values)`
   setM "divide" [] [] (setNeedBlockE "divide"
     (setNewE (.send (.sendBlock .self "classify" [] [enumX] [enumX, enumY, cmpVar] (.yield [.var enumX])) "values" []))),
   -- ブロックつきの `min`・`max`（ブロックなしは Enumerable の本体）
   setM "min" [cmpA] [enumOptU] (.ite .blockGiven (setMinMaxBlkE "min" .lt) (enumMinM "Set").body),
   setM "max" [cmpA] [enumOptU] (.ite .blockGiven (setMinMaxBlkE "max" .gt) (enumMaxM "Set").body)]

/-- Array・Range・Hash の `to_set`（`Set.new(self)`）。ブロックつきは CRuby の `Set.new` と同じく、要素ごとにブロックを呼んだ
直後にその値を `add` する（先に `map` で集めると、あとの反復で書き換えた String が前の値にも映る。
docs/decisions/2026-12-21-aseq-inspect.md）。 -/
def toSetMethods : Methods :=
  ["Array", "Range", "Hash"].map (fun c => enumMethod c "to_set" [] []
    (.ite .blockGiven
      (.seq (.assign enumR (setNewE .nil))
        (.seq (enumEachE (.send (.var enumR) "add" [.yield [.var enumX]])) (.var enumR)))
      (setNewE .self)))

/-- 組み込みのクラス Set の本体の表: Set が自分で持つメソッドが先で、残りは Enumerable の本体（`each` を使う）。 -/
def setTable : Methods :=
  setMethods ++
    -- ブロックの要る本体は、ブロックなしなら Enumerator を返す（Array・Range・Hash と同じ `enumrWrapM`。docs/decisions/2026-12-16-set-enumerators.md）。
    -- `size` は Set 組み込みで書き換えられない（`class Set` を開く書き方を `harness/ast.rb` が断る）ので `sized` は false
    -- Set の `cycle` は Enumerable の `cycle`（Array の `cycle` と違い Hash・Range と同じ本体）
    (enumerableMethods "Set" ++ enumMoreMethods "Set" false ++ enumZipMinmaxMethods "Set" ++
      enumSliceWhenMethods "Set" ++ enumExtraMethods "Set" ++ [enumMethod "Set" "cycle" [cmpA] [enumOptU] enumCycleE]).map (enumrWrapM "Set") ++
    toSetMethods

/-! ### Rational・Complex（docs/decisions/2026-12-15-rational-complex.md）

どちらも値オブジェクト（`.obj`）で、メソッドは意味論の式で書いてこの表に置く（Regexp・Set と同じやり方）。
`Rational(a, b)`・`Complex(a, b)` は `harness/ast.rb` が `new "Rational"`・`new "Complex"` に読み、初期化が CRuby の
`nurat_s_convert`・`nucomp_s_convert` と同じ値を作る。引数は Integer と Rational だけ（Float・String などは意味論の対象外）。
Complex の部分も Integer と Rational だけにする（Float の部分は表示の規則が多いので入れない）。
左辺が Integer・Float で右辺が Rational・Complex の二項演算は、`binopD` が右辺の `%rop+` などを呼ぶ（CRuby の `coerce`）。 -/

/-- 引数の名前と、本体の中の変数の名前（Ruby のローカル変数の名前にならない）。 -/
def ratA : Expr := .var cmpA
def ratN : Expr := .ivar "@n"
def ratD : Expr := .ivar "@d"
/-- `Rational(n, d)`。 -/
def ratNewE (n d : Expr) : Expr := .new "Rational" [n, d]
/-- `Complex(a, b)`。 -/
def cpxNewE (a b : Expr) : Expr := .new "Complex" [a, b]
/-- Integer か Rational か。 -/
def ratLikeE (e : Expr) : Expr := .orOp (.isA e "Integer") (.isA e "Rational")
def numE (e : Expr) : Expr := .send e "numerator" []
def denE (e : Expr) : Expr := .send e "denominator" []
def ratToFE : Expr := .send .self "to_f" []
/-- 数でない相手（CRuby は `coerce` を呼んで TypeError）は意味論の対象外。 -/
def ratOtherE (c : String) : Expr := outOfModelE s!"{c} arithmetic with a value that is not a number"
def ratM (f : String) (ps : List String) (ds : List Expr) (body : Expr) : MethodDef := enumMethod "Rational" f ps ds body
def cpxM (f : String) (ps : List String) (ds : List Expr) (body : Expr) : MethodDef := enumMethod "Complex" f ps ds body

/-- Spinel モードで Rational の分子・分母に許す大きさ（2^31 未満なら、2つの積の和が int64 に入る）と、Complex の部分に許す大きさ
（2^26 未満なら、2つの積の和が double で正確）。CRuby モードでは検査しない（`%spinel_small`）。 -/
def ratBits : Int := 31
def cpxBits : Int := 26
/-- Integer の `e` が Spinel モードで `2 ^ b` 未満でなければ意味論の対象外。 -/
def spinelSmallE (e : Expr) (b : Int) : Expr := .send e "%spinel_small" [.int b]
/-- Spinel モードでは意味論の対象外（`1.%spinel_small(0)` は必ず対象外）。 -/
def spinelOomE : Expr := spinelSmallE (.int 1) 0
/-- 相手が Integer なら、Spinel モードで Rational の分子に許す大きさか確かめる。 -/
def ratGuardA : Expr := .ite (.isA ratA "Integer") (spinelSmallE ratA ratBits) .nil

/-- Rational の初期化（`nurat_s_convert` の Integer・Rational の場合）: `a / b` を既約にして、分母を正にする。
分母が 0 なら ZeroDivisionError。 -/
def ratCtorE : Expr :=
  .ite (.andOp (ratLikeE ratA) (ratLikeE (.var cmpB)))
    (.seq (.assign "%n" (.binop .mul (numE ratA) (denE (.var cmpB))))
      (.seq (.assign "%d" (.binop .mul (denE ratA) (numE (.var cmpB))))
        (.ite (.binop .eq (.var "%d") (.int 0)) (.raiseC "ZeroDivisionError" (.str "divided by 0"))
          (.seq (.ite (.binop .lt (.var "%d") (.int 0))
                  (.seq (.assign "%n" (.neg (.var "%n"))) (.assign "%d" (.neg (.var "%d")))) .nil)
            (.seq (.assign "%g" (.send (.var "%n") "%gcd" [.var "%d"]))
              (.seq (.ivarSet "@n" (.binop .div (.var "%n") (.var "%g")))
                (.seq (.ivarSet "@d" (.binop .div (.var "%d") (.var "%g")))
                  (.seq (spinelSmallE ratN ratBits) (.seq (spinelSmallE ratD ratBits) (.var ctorKey))))))))))
    (outOfModelE "Rational() with an argument that is not an Integer or a Rational")

/-- Rational の `+`・`-`（`op`）: Integer・Rational なら分数の計算、Float なら `to_f` で、Complex なら `Complex(self, 0)` で。 -/
def ratAddE (op : BinOp) : Expr :=
  .ite (ratLikeE ratA)
    (.seq ratGuardA
      (ratNewE (.binop op (.binop .mul ratN (denE ratA)) (.binop .mul (numE ratA) ratD)) (.binop .mul ratD (denE ratA))))
    (.ite (.isA ratA "Float") (.opCall op ratToFE ratA)
      (.ite (.isA ratA "Complex") (.opCall op (cpxNewE .self (.int 0)) ratA) (ratOtherE "Rational")))

/-- Rational の `*`。 -/
def ratMulE : Expr :=
  .ite (ratLikeE ratA) (.seq ratGuardA (ratNewE (.binop .mul ratN (numE ratA)) (.binop .mul ratD (denE ratA))))
    (.ite (.isA ratA "Float") (.opCall .mul ratToFE ratA)
      (.ite (.isA ratA "Complex") (.opCall .mul (cpxNewE .self (.int 0)) ratA) (ratOtherE "Rational")))

/-- Rational の `/`・`quo`（0 で割ると `Rational()` が ZeroDivisionError）。 -/
def ratDivE : Expr :=
  .ite (ratLikeE ratA) (.seq ratGuardA (ratNewE (.binop .mul ratN (denE ratA)) (.binop .mul ratD (numE ratA))))
    (.ite (.isA ratA "Float") (.opCall .div ratToFE ratA)
      (.ite (.isA ratA "Complex") (.opCall .div (cpxNewE .self (.int 0)) ratA) (ratOtherE "Rational")))

/-- Spinel モードで、分子・分母の `k` 乗が Rational に許す大きさか確かめる。 -/
def ratPowGuardE (k : Expr) : Expr :=
  .seq (.send ratN "%spinel_pow_small" [k, .int ratBits]) (.send ratD "%spinel_pow_small" [k, .int ratBits])

/-- Rational の `**`: Integer（と分母が 1 の Rational）の指数だけ。負の指数は逆数の累乗（0 の負の累乗は ZeroDivisionError）。 -/
def ratPowE : Expr :=
  .ite (.andOp (.isA ratA "Rational") (.binop .eq (denE ratA) (.int 1))) (.send .self "**" [numE ratA])
    (.ite (.isA ratA "Integer")
      (.ite (.binop .ge ratA (.int 0))
        (.seq (ratPowGuardE ratA) (ratNewE (.send ratN "**" [ratA]) (.send ratD "**" [ratA])))
        (.ite (.binop .eq ratN (.int 0)) (.raiseC "ZeroDivisionError" (.str "divided by 0"))
          (.seq (ratPowGuardE (.neg ratA)) (ratNewE (.send ratD "**" [.neg ratA]) (.send ratN "**" [.neg ratA])))))
      (.ite (.orOp (.isA ratA "Float") (.isA ratA "Rational"))
        -- 1 の冪は 1、0 の冪は 0（負の指数は ZeroDivisionError）。どちらも Rational のまま返す（`rb_rational_pow`）
        (.ite (.andOp (.isA ratA "Rational") (.andOp (.binop .eq ratN (.int 1)) (.binop .eq ratD (.int 1)))) .self
          (.ite (.andOp (.isA ratA "Rational") (.binop .eq ratN (.int 0)))
            (.ite (.binop .lt (numE ratA) (.int 0)) (.raiseC "ZeroDivisionError" (.str "divided by 0")) .self)
            (.send ratToFE "**" [.ite (.isA ratA "Rational") (.send ratA "to_f" []) ratA])))
        (outOfModelE "Rational#** with an exponent that is not an Integer, a Rational or a Float")))

/-- Rational の `<=>`。 -/
def ratCmpE : Expr :=
  .ite (ratLikeE ratA) (.seq ratGuardA (.send (.binop .mul ratN (denE ratA)) "<=>" [.binop .mul (numE ratA) ratD]))
    (.ite (.isA ratA "Float") (.send ratToFE "<=>" [ratA])
      (.ite (.isA ratA "Complex") (.send (cpxNewE .self (.int 0)) "<=>" [ratA]) .nil))

/-- Rational の `==`（数でなければ false）。 -/
def ratEqE : Expr :=
  .ite (ratLikeE ratA) (.andOp (.binop .eq ratN (numE ratA)) (.binop .eq ratD (denE ratA)))
    (.ite (.isA ratA "Float") (.opCall .eq ratToFE ratA)
      (.ite (.isA ratA "Complex") (.opCall .eq ratA .self) (.bool false)))

/-- `floor`・`ceil`・`truncate`・`round`（引数なし）の値。`round` は 0.5 を 0 から遠いほうへ（`nurat_round_half_up`）。 -/
def ratFloorE : Expr := .binop .div ratN ratD
def ratCeilE : Expr := .neg (.binop .div (.neg ratN) ratD)
def ratRoundE : Expr :=
  .ite (.binop .lt ratN (.int 0))
    (.neg (.binop .div (.binop .add (.binop .mul (.neg ratN) (.int 2)) ratD) (.binop .mul ratD (.int 2))))
    (.binop .div (.binop .add (.binop .mul ratN (.int 2)) ratD) (.binop .mul ratD (.int 2)))
def ratTruncE : Expr := .ite (.binop .lt ratN (.int 0)) ratCeilE ratFloorE

/-- 桁数つきの丸め（`f_round_common`）: `b = 10 ** n`（Rational）、`Rational(f(self * b), 1) / b`、n < 1 なら Integer にする。 -/
def ratRoundNE (f : String) : Expr :=
  .ite (.isA ratA "NilClass") (.send .self ("%" ++ f) [])
    (.ite (.isA ratA "Integer")
      (.seq (.send (.int 10) "%spinel_pow_small" [.ite (.binop .ge ratA (.int 0)) ratA (.neg ratA), .int ratBits])
      (.seq (.assign "%b" (.ite (.binop .ge ratA (.int 0)) (ratNewE (.send (.int 10) "**" [ratA]) (.int 1))
                              (ratNewE (.int 1) (.send (.int 10) "**" [.neg ratA]))))
        (.seq (.assign "%s" (.opCall .div (ratNewE (.send (.opCall .mul .self (.var "%b")) ("%" ++ f) []) (.int 1)) (.var "%b")))
          (.ite (.binop .lt ratA (.int 1)) (.send (.var "%s") "%truncate" []) (.var "%s")))))
      (.raiseC "TypeError" (.str "not an integer")))

/-- Rational の `div`（`(self / o).floor`）。 -/
def ratIntDivE : Expr :=
  .ite (ratLikeE ratA) (.send (.opCall .div .self ratA) "floor" []) (outOfModelE "Rational#div with a Float or another value")

/-- Rational の `fdiv`（`nurat_fdiv`）: 0（`-0.0` も）なら `to_f / 0.0`、Integer・Rational なら `(self / o).to_f`、Float なら `to_f / o`。 -/
def ratFdivE : Expr :=
  .ite (ratLikeE ratA)
    (.ite (.binop .eq (numE ratA) (.int 0)) (.opCall .div ratToFE (.float 0 0)) (.send (.opCall .div .self ratA) "to_f" []))
    (.ite (.isA ratA "Float") (.opCall .div ratToFE (.ite (.binop .eq ratA (.float 0 0)) (.float 0 0) ratA)) (ratOtherE "Rational"))

/-- 左辺が Integer・Float で右辺が Rational（self）の二項演算 `op`。Float なら `to_f`、Integer なら `Rational(左辺, 1)` にして計算する。 -/
def ratRopM (op : BinOp) : MethodDef :=
  ratM ("%rop" ++ op.name) [cmpA] []
    (.ite (.isA ratA "Float") (.opCall op ratA ratToFE) (.opCall op (ratNewE ratA (.int 1)) .self))

/-- Rational のメソッド（CRuby 4.0.4 の rational.c と Numeric・Comparable）。 -/
def ratMethods : Methods :=
  [{ name := ctorName "Rational", params := [ctorKey, cmpA, cmpB], defaults := [.int 1], body := ratCtorE },
   ratM "numerator" [] [] ratN, ratM "denominator" [] [] ratD,
   ratM "+" [cmpA] [] (ratAddE .add), ratM "-" [cmpA] [] (ratAddE .sub), ratM "*" [cmpA] [] ratMulE,
   ratM "/" [cmpA] [] ratDivE, ratM "quo" [cmpA] [] ratDivE, ratM "**" [cmpA] [] ratPowE, ratM "pow" [cmpA] [] ratPowE,
   ratM "%" [cmpA] [] (.opCall .sub .self (.opCall .mul ratA (.send .self "div" [ratA]))),
   ratM "modulo" [cmpA] [] (.opCall .sub .self (.opCall .mul ratA (.send .self "div" [ratA]))),
   ratM "div" [cmpA] [] ratIntDivE,
   ratM "divmod" [cmpA] [] (.arr [.send .self "div" [ratA], .opCall .mod .self ratA]),
   ratM "remainder" [cmpA] []
     (.seq (.assign "%z" (.opCall .mod .self ratA))
       (.ite (.andOp (.notOp (.opCall .eq (.var "%z") (.int 0)))
               (.orOp (.andOp (.opCall .lt .self (.int 0)) (.opCall .gt ratA (.int 0)))
                 (.andOp (.opCall .gt .self (.int 0)) (.opCall .lt ratA (.int 0)))))
         (.opCall .sub (.var "%z") ratA) (.var "%z"))),
   ratM "fdiv" [cmpA] [] ratFdivE,
   ratM "-@" [] [] (ratNewE (.neg ratN) ratD), ratM "+@" [] [] .self,
   ratM "==" [cmpA] [] ratEqE, ratM "<=>" [cmpA] [] ratCmpE,
   ratM "eql?" [cmpA] [] (.andOp (.isA ratA "Rational") (.opCall .eq .self ratA)),
   ratM "abs" [] [] (.ite (.binop .lt ratN (.int 0)) (ratNewE (.neg ratN) ratD) .self),
   ratM "magnitude" [] [] (.ite (.binop .lt ratN (.int 0)) (ratNewE (.neg ratN) ratD) .self),
   ratM "abs2" [] [] (ratNewE (.binop .mul ratN ratN) (.binop .mul ratD ratD)),
   ratM "zero?" [] [] (.binop .eq ratN (.int 0)),
   ratM "nonzero?" [] [] (.ite (.binop .eq ratN (.int 0)) .nil .self),
   ratM "positive?" [] [] (.binop .gt ratN (.int 0)), ratM "negative?" [] [] (.binop .lt ratN (.int 0)),
   ratM "finite?" [] [] (.bool true), ratM "infinite?" [] [] .nil, ratM "integer?" [] [] (.bool false),
   ratM "real?" [] [] (.bool true), ratM "real" [] [] .self, ratM "imag" [] [] (.int 0), ratM "imaginary" [] [] (.int 0),
   ratM "conj" [] [] .self, ratM "conjugate" [] [] .self,
   ratM "rect" [] [] (.arr [.self, .int 0]), ratM "rectangular" [] [] (.arr [.self, .int 0]),
   ratM "arg" [] [] (.ite (.binop .lt ratN (.int 0)) (.send (.int (-1)) "arg" []) (.int 0)),
   ratM "angle" [] [] (.ite (.binop .lt ratN (.int 0)) (.send (.int (-1)) "arg" []) (.int 0)),
   ratM "phase" [] [] (.ite (.binop .lt ratN (.int 0)) (.send (.int (-1)) "arg" []) (.int 0)),
   ratM "polar" [] [] (.arr [.send .self "abs" [], .send .self "arg" []]),
   ratM "%floor" [] [] ratFloorE, ratM "%ceil" [] [] ratCeilE, ratM "%round" [] [] ratRoundE, ratM "%truncate" [] [] ratTruncE,
   ratM "floor" [cmpA] [.nil] (ratRoundNE "floor"), ratM "ceil" [cmpA] [.nil] (ratRoundNE "ceil"),
   ratM "round" [cmpA] [.nil] (ratRoundNE "round"), ratM "truncate" [cmpA] [.nil] (ratRoundNE "truncate"),
   ratM "to_i" [] [] ratTruncE, ratM "to_int" [] [] ratTruncE,
   ratM "to_f" [] [] (.send ratN "fdiv" [ratD]),
   ratM "to_r" [] [] .self, ratM "rationalize" [cmpA] [enumOptU]
     (.ite (.var enumU) .self (.send .nil "%rat_rationalize" [ratN, ratD, ratA])), ratM "to_c" [] [] (cpxNewE .self (.int 0)),
   ratM "i" [] [] (cpxNewE (.int 0) .self),
   ratM "coerce" [cmpA] []
     (.ite (ratLikeE ratA) (.arr [ratNewE ratA (.int 1), .self])
       (.ite (.isA ratA "Float") (.arr [ratA, ratToFE]) (ratOtherE "Rational"))),
   ratM "to_s" [] [] (.interp [ratN, .str "/", ratD]),
   ratM "inspect" [] [] (.interp [.str "(", ratN, .str "/", ratD, .str ")"])] ++
  [BinOp.add, .sub, .mul, .div, .mod, .lt, .le, .gt, .ge, .eq, .ne].map ratRopM

/-- Complex の部分。 -/
def cpxRe : Expr := .ivar "@re"
def cpxIm : Expr := .ivar "@im"
def cpxReA : Expr := .send ratA "real" []
def cpxImA : Expr := .send ratA "imaginary" []

/-- Integer・Rational・Float か（Complex の部分と、相手になれる実数）。 -/
def realE (e : Expr) : Expr := .orOp (ratLikeE e) (.isA e "Float")
/-- Integer の 0 か（complex.c の `FIXNUM_ZERO_P`）。 -/
def intZeroE (e : Expr) : Expr := .andOp (.isA e "Integer") (.binop .eq e (.int 0))
/-- complex.c の `f_add`・`f_sub`: Integer の 0 を足す・引くときは相手をそのまま返す（符号つきの 0 の結果が変わる）。 -/
def fAddE (x y : Expr) : Expr := .ite (intZeroE x) y (.ite (intZeroE y) x (.opCall .add x y))
def fSubE (x y : Expr) : Expr := .ite (intZeroE y) x (.opCall .sub x y)

/-- Float の -0.0 か。 -/
def negZeroE (e : Expr) : Expr :=
  .andOp (.isA e "Float") (.andOp (.opCall .eq e (.int 0)) (.opCall .lt (.opCall .div (.float 1 0) e) (.int 0)))
/-- Complex の `+`・`*` の中の `fAddE`。Spinel は部分を double で足すので、Integer の 0 と -0.0 の和が 0.0 になる（CRuby は -0.0）。
Spinel モードではその組を意味論の対象外にする。 -/
def cpxFAddE (x y : Expr) : Expr :=
  .ite (intZeroE x) (.seq (.ite (negZeroE y) spinelOomE .nil) y)
    (.ite (intZeroE y) (.seq (.ite (negZeroE x) spinelOomE .nil) x) (.opCall .add x y))

/-- Spinel モードの Complex の部分: Rational は意味論の対象外（Spinel は Float にする）、Integer は 2^26 未満、Float は大きさの制限なし。 -/
def cpxPartGuardE (e : Expr) : Expr :=
  .ite (.isA e "Rational") spinelOomE (.ite (.isA e "Float") .nil (spinelSmallE e cpxBits))
/-- 部分の Float は有限だけ（NaN・無限大は表示の規則（`NaN*i`）と `safe_mul` の規則が増えるので意味論の対象外）。 -/
def cpxFloatGuardE (e : Expr) : Expr :=
  .ite (.isA e "Float") (.ite (.send e "finite?" []) .nil (outOfModelE "Complex with a NaN or infinite Float part")) .nil
/-- 相手が Integer なら、Spinel モードで Complex の部分に許す大きさか確かめる。 -/
def cpxGuardA : Expr := .ite (.isA ratA "Integer") (spinelSmallE ratA cpxBits) .nil

/-- Complex の初期化（`nucomp_s_convert` の Integer・Rational の場合。Complex の引数は意味論の対象外）。 -/
def cpxCtorE : Expr :=
  .ite (.andOp (realE ratA) (realE (.var cmpB)))
    (.seq (cpxPartGuardE ratA) (.seq (cpxPartGuardE (.var cmpB))
      (.seq (cpxFloatGuardE ratA) (.seq (cpxFloatGuardE (.var cmpB))
        (.seq (.ivarSet "@re" ratA) (.seq (.ivarSet "@im" (.var cmpB)) (.var ctorKey)))))))
    (outOfModelE "Complex() with an argument that is not an Integer, a Rational or a Float")

/-- Rational の分母が 1 なら Integer にする（`rb_rational_canonicalize`）。 -/
def ratCanonE (e : Expr) : Expr :=
  .seq (.assign "%q" e) (.ite (.andOp (.isA (.var "%q") "Rational") (.binop .eq (denE (.var "%q")) (.int 1)))
    (numE (.var "%q")) (.var "%q"))

/-- Complex の `+`・`-`: Complex なら部分ごと、Integer・Rational なら実部だけ。 -/
def cpxAddE (op : BinOp) : Expr :=
  let f : Expr → Expr → Expr := match op with | .add => cpxFAddE | _ => fSubE
  .ite (.isA ratA "Complex") (cpxNewE (f cpxRe cpxReA) (f cpxIm cpxImA))
    (.ite (realE ratA) (.seq cpxGuardA (cpxNewE (f cpxRe ratA) (match op with | .add => cpxFAddE (.int 0) cpxIm | _ => cpxIm))) (outOfModelE "Complex arithmetic with a value that is not a number"))

/-- Complex の `*`。 -/
def cpxMulE : Expr :=
  .ite (.isA ratA "Complex")
    (cpxNewE (fSubE (.opCall .mul cpxRe cpxReA) (.opCall .mul cpxIm cpxImA))
      (cpxFAddE (.opCall .mul cpxRe cpxImA) (.opCall .mul cpxIm cpxReA)))
    (.ite (realE ratA) (.seq cpxGuardA (cpxNewE (.opCall .mul cpxRe ratA) (.opCall .mul cpxIm ratA)))
      (outOfModelE "Complex arithmetic with a value that is not a number"))

/-- 文の並び（最後の値が全体の値）。 -/
def seqE : List Expr → Expr
  | [] => .nil
  | [e] => e
  | e :: es => .seq e (seqE es)

/-- Complex の割り算（`f_divide`。`fn` は `quo`（`/`・`quo`）か `fdiv`）。Complex が相手なら Smith の方法（`|c| > |d|` なら
`r = d / c` で `(a + b r) / (c (1 + r²))`、そうでなければ `r = c / d` で `(a r + b) / (d (1 + r²))`）、Float の部分がなければ
分母が 1 の Rational を Integer にする。実数が相手なら各部分を割る。 -/
def cpxDivGenE (fn : String) : Expr :=
  let v := Expr.var
  -- Float の `quo`・`fdiv` は `/`（Rational が相手でも Float）、Integer の `fdiv` の相手が Rational なら Rational にして
  let q (a b : Expr) : Expr :=
    .ite (.isA a "Float") (.opCall .div a b)
      (.ite (.andOp (.isA a "Integer") (.isA b "Rational")) (.send (ratNewE a (.int 1)) fn [b]) (.send a fn [b]))
  let r2 : Expr := fAddE (.int 1) (.opCall .mul (v "%r") (v "%r"))
  let big : Expr :=
    seqE [.assign "%r" (q (v "%bi") (v "%br")),
      .assign "%n" (.opCall .mul (v "%br") r2),
      .assign "%x" (q (fAddE (v "%ar") (.opCall .mul (v "%ai") (v "%r"))) (v "%n")),
      .assign "%y" (q (fSubE (v "%ai") (.opCall .mul (v "%ar") (v "%r"))) (v "%n"))]
  let small : Expr :=
    seqE [.assign "%r" (q (v "%br") (v "%bi")),
      .assign "%n" (.opCall .mul (v "%bi") r2),
      .assign "%x" (q (fAddE (.opCall .mul (v "%ar") (v "%r")) (v "%ai")) (v "%n")),
      .assign "%y" (q (fSubE (.opCall .mul (v "%ai") (v "%r")) (v "%ar")) (v "%n"))]
  let anyFloat : Expr :=
    .orOp (.orOp (.isA (v "%ar") "Float") (.isA (v "%ai") "Float")) (.orOp (.isA (v "%br") "Float") (.isA (v "%bi") "Float"))
  .ite (.isA ratA "Complex")
    (seqE [.assign "%ar" cpxRe, .assign "%ai" cpxIm, .assign "%br" cpxReA, .assign "%bi" cpxImA, .assign "%f" anyFloat,
      .ite (.opCall .gt (.send (v "%br") "abs" []) (.send (v "%bi") "abs" [])) big small,
      .ite (v "%f") (cpxNewE (v "%x") (v "%y")) (cpxNewE (ratCanonE (v "%x")) (ratCanonE (v "%y")))])
    (.ite (realE ratA) (.seq cpxGuardA (cpxNewE (ratCanonE (q cpxRe ratA)) (ratCanonE (q cpxIm ratA))))
      (outOfModelE "Complex arithmetic with a value that is not a number"))

/-- 実部か虚部が正確な 0 か（Integer か Rational の 0）。 -/
def cpxZeroE (e : Expr) : Expr := .opCall .eq e (.int 0)

/-- Complex の `==`。 -/
def cpxEqE : Expr :=
  .ite (.isA ratA "Complex") (.andOp (.opCall .eq cpxRe cpxReA) (.opCall .eq cpxIm cpxImA))
    (.ite (.orOp (ratLikeE ratA) (.isA ratA "Float")) (.andOp (.opCall .eq cpxRe ratA) (cpxZeroE cpxIm)) (.bool false))

/-- Complex の `<=>`（`nucomp_cmp`）: 虚部がどちらも 0 なら実部を比べ、そうでなければ nil。 -/
def cpxCmpE : Expr :=
  .ite (cpxZeroE cpxIm)
    (.ite (.isA ratA "Complex") (.ite (cpxZeroE cpxImA) (.send cpxRe "<=>" [cpxReA]) .nil)
      (.ite (.orOp (ratLikeE ratA) (.isA ratA "Float")) (.send cpxRe "<=>" [ratA]) .nil))
    .nil

/-- `comp_mul`（`z = z * x`）。 -/
def cpxCompMulE : Expr :=
  .seq (.assign "%tr" (fSubE (.opCall .mul (.var "%zr") (.var "%xr")) (.opCall .mul (.var "%zi") (.var "%xi"))))
    (.seq (.assign "%ti" (fAddE (.opCall .mul (.var "%zr") (.var "%xi")) (.opCall .mul (.var "%zi") (.var "%xr"))))
      (.seq (.assign "%zr" (.var "%tr")) (.assign "%zi" (.var "%ti"))))

/-! #### Complex の `**`（docs/decisions/2026-12-22-complex-pow-arg.md。CRuby 4.0.4 の `rb_complex_pow`）

変数: `%w` 指数（分母が 1 の Rational と虚部が正確な 0 の Complex は実数にしたもの）、`%n` 回数、`%zr`・`%zi` 結果の部分。 -/

/-- `Complex.polar(x, y)`（`f_complex_polar_real`。`%px`・`%py` に入れて使う）: どちらかが 0 なら `(x, 0.0)`、角が π・π/2・3π/2 の
double なら `cos`・`sin` を通さない。`Math.cos`・`sin` は丸めの境目に近ければ意味論の対象外。 -/
def cpxPolarE (x y : Expr) : Expr :=
  let px := Expr.var "%px"
  let py := Expr.var "%py"
  let zero : Expr := .float 0 0
  let angle (e : Expr) : Expr := .andOp (.isA py "Float") (.opCall .eq py e)
  let pi : Expr := .float 3141592653589793 (-15)
  let pi2 : Expr := .float 15707963267948966 (-16)
  let fn (f : String) : Expr := .opCall .mul px (.send .nil "%math" [.str f, py])
  seqE [.assign "%px" x, .assign "%py" y,
    .ite (.orOp (.opCall .eq px (.int 0)) (.opCall .eq py (.int 0))) (cpxNewE px zero)
      (.ite (angle pi) (cpxNewE (.send px "-@" []) zero)
        (.ite (angle pi2) (cpxNewE zero px)
          (.ite (angle (.opCall .add pi2 pi)) (cpxNewE zero (.send px "-@" []))
            (cpxNewE (fn "cos") (fn "sin")))))]

/-- `complex_pow_for_special_angle`: 角が π/4 の倍数（`self = x · (1 + i)^k` など。`%x` が長さ、`%dir` が π/4 の何倍か）なら、
`%zx = |x|` の累乗を1回だけ計算し、方向は `%dir * n` を 8 で割った余りで決める。それ以外の角は `other`。 -/
def cpxPowSpecialE (other : Expr) : Expr :=
  let v := Expr.var
  let pick (x : Expr) (d : Int) : Expr := .seq (.assign "%x" x) (.assign "%dir" (.int d))
  let is (d : Expr) (k : Int) : Expr := .binop .eq d (.int k)
  -- Integer の負の累乗は Rational（1 は 1 のまま。0 は ZeroDivisionError）
  let pow (n : Expr) : Expr :=
    .ite (.andOp (.isA (v "%x") "Integer") (.binop .lt n (.int 0)))
      (.ite (is (v "%x") 1) (.int 1) (.send (ratNewE (v "%x") (.int 1)) "**" [n])) (.send (v "%x") "**" [n])
  -- 方向 `d`（0 から 7）の実部。虚部は `d + 6` の実部
  let part (d : Expr) : Expr :=
    .ite (.orOp (.binop .lt d (.int 2)) (is d 7)) (v "%zx")
      (.ite (.orOp (is d 2) (is d 6))
        (.ite (.isA (v "%zx") "Float") (.float 0 0) (.ite (.isA (v "%zx") "Rational") (ratNewE (.int 0) (.int 1)) (.int 0)))
        (.send (v "%zx") "-@" []))
  seqE [.assign "%dir" .nil,
    .ite (cpxZeroE cpxIm) (pick cpxRe 0) (.ite (cpxZeroE cpxRe) (pick cpxIm 2)
      (.ite (.opCall .eq cpxRe cpxIm) (pick cpxRe 1) (.ite (.opCall .eq cpxRe (.send cpxIm "-@" [])) (pick cpxIm 3) .nil))),
    .ite (v "%dir")
      (seqE [
        .ite (.opCall .lt (v "%x") (.int 0))
          (.seq (.assign "%x" (.send (v "%x") "-@" [])) (.assign "%dir" (.binop .add (v "%dir") (.int 4)))) .nil,
        .ite (is (.binop .mod (v "%dir") (.int 2)) 0) (.assign "%zx" (pow (v "%w")))
          (seqE [.assign "%y" (v "%x"), .assign "%x" (.opCall .mul (.opCall .mul (.int 2) (v "%x")) (v "%x")),
            .assign "%zx" (pow (.binop .div (v "%w") (.int 2))),
            .ite (is (.binop .mod (v "%w") (.int 2)) 1) (.assign "%zx" (.opCall .mul (v "%zx") (v "%y"))) .nil]),
        .assign "%dir" (.binop .mod (.binop .mul (v "%dir") (v "%w")) (.int 8)),
        cpxNewE (part (v "%dir")) (part (.binop .mod (.binop .add (v "%dir") (.int 6)) (.int 8)))])
      other]

/-- Integer の指数で、角が π/4 の倍数でないとき: 2 乗をくり返す方法（`while (--n)`）。負の指数は逆数（`1 / self`）の累乗。 -/
def cpxPowLoopE : Expr :=
  let v := Expr.var
  let square : Expr :=
    seqE [.assign "%t" (fSubE (.opCall .mul (v "%xr") (v "%xr")) (.opCall .mul (v "%xi") (v "%xi"))),
      .assign "%xi" (.opCall .mul (.opCall .mul (.int 2) (v "%xr")) (v "%xi")),
      .assign "%xr" (v "%t"), .assign "%n" (.binop .div (v "%n") (.int 2))]
  seqE [.assign "%s" (.ite (.binop .lt (v "%w") (.int 0)) (.opCall .div (cpxNewE (.int 1) (.int 0)) .self) .self),
    .assign "%n" (.send (v "%w") "abs" []),
    .assign "%xr" (.send (v "%s") "real" []), .assign "%xi" (.send (v "%s") "imaginary" []),
    -- 逆数がアンダーフローして部分が 0 になると、CRuby は別の手順になる
    .ite (.orOp (cpxZeroE (v "%xr")) (cpxZeroE (v "%xi"))) (outOfModelE "Complex#** whose reciprocal underflows") .nil,
    .assign "%zr" (v "%xr"), .assign "%zi" (v "%xi"),
    .whileLoop (.binop .ne (.assign "%n" (.binop .sub (v "%n") (.int 1))) (.int 0))
      (.seq (.whileLoop (.binop .eq (.binop .mod (v "%n") (.int 2)) (.int 0)) square) cpxCompMulE),
    cpxNewE (v "%zr") (v "%zi")]

/-- Spinel の `sp_complex_pow`（Float の部分があるとき）: 指数の下の桁から `Complex#*` で掛け、負の指数は最後に逆数にする。 -/
def cpxPowSpinelE : Expr :=
  let v := Expr.var
  .ite (.andOp (.binop .lt (v "%w") (.int 0)) (.andOp (cpxZeroE cpxRe) (cpxZeroE cpxIm)))
    (.raiseC "ZeroDivisionError" (.str "divided by 0"))
    (seqE [.assign "%n" (.send (v "%w") "abs" []), .assign "%s" .self, .assign "%t" .nil,
      .whileLoop (.binop .gt (v "%n") (.int 0))
        (seqE [
          .ite (.binop .eq (.binop .mod (v "%n") (.int 2)) (.int 1))
            (.assign "%t" (.ite (v "%t") (.opCall .mul (v "%t") (v "%s")) (v "%s"))) .nil,
          .assign "%n" (.binop .div (v "%n") (.int 2)),
          .ite (.binop .gt (v "%n") (.int 0)) (.assign "%s" (.opCall .mul (v "%s") (v "%s"))) .nil]),
      .ite (.binop .lt (v "%w") (.int 0)) (.opCall .div (cpxNewE (.int 1) (.int 0)) (v "%t")) (v "%t")])

/-- Complex の `**`。正確な 0 乗は `Complex(1, 0)`、1 乗は自分、Integer の指数は上の3つの手順、Integer でない実数の指数は
`polar(abs ** w, arg * w)`、Complex の指数は `polar(exp(w.re * log r - w.im * θ), θ * w.re + w.im * log r)`。 -/
def cpxPowE : Expr :=
  let v := Expr.var
  let anyFloat : Expr := .orOp (.isA cpxRe "Float") (.isA cpxIm "Float")
  let exact0 (e : Expr) : Expr := .andOp (.notOp (.isA e "Float")) (.opCall .eq e (.int 0))
  let wr : Expr := .send (v "%w") "real" []
  let wi : Expr := .send (v "%w") "imaginary" []
  let log : Expr := .send .nil "%math" [.str "log", v "%r"]
  .ite (.notOp (.orOp (realE ratA) (.isA ratA "Complex"))) (outOfModelE "Complex#** with a value that is not a number")
    (.ite (exact0 ratA) (cpxNewE (.int 1) (.int 0))
      (seqE [.assign "%w" ratA,
        .ite (.isA (v "%w") "Rational") (.assign "%w" (ratCanonE (v "%w")))
          (.ite (.isA (v "%w") "Complex") (.ite (exact0 wi) (.assign "%w" wr) .nil) .nil),
        .ite (.isA (v "%w") "Integer")
          (.ite (.binop .eq (v "%w") (.int 1)) (cpxNewE cpxRe cpxIm)
            (.ite (.andOp anyFloat (.send (.int 1) "%spinel" [])) cpxPowSpinelE (cpxPowSpecialE cpxPowLoopE)))
          (seqE [.assign "%r" (.send .self "abs" []), .assign "%th" (.send .self "arg" []),
            .ite (.isA (v "%w") "Complex")
              (seqE [.assign "%lr" log,
                cpxPolarE
                  (.send .nil "%math" [.str "exp", fSubE (.opCall .mul wr (v "%lr")) (.opCall .mul wi (v "%th"))])
                  (fAddE (.opCall .mul (v "%th") wr) (.opCall .mul wi (v "%lr")))])
              (cpxPolarE (.send (v "%r") "**" [v "%w"]) (.opCall .mul (v "%th") (v "%w")))])]))

/-- 虚部が正確な 0 のときだけ実部を `f` で変換し、そうでなければ RangeError（`nucomp_to_i` など）。 -/
def cpxToRealE (f cls : String) : Expr :=
  .ite (.andOp (.isA cpxIm "Integer") (.binop .eq cpxIm (.int 0))) (.send cpxRe f [])
    (.raiseC "RangeError" (.interp [.str "can't convert ", .send .self "to_s" [], .str (" into " ++ cls)]))

/-- 虚部の符号（`f_format`）。 -/
def cpxNegImE : Expr :=
  .orOp (.opCall .lt cpxIm (.int 0))
    (.andOp (.isA cpxIm "Float") (.andOp (.opCall .eq cpxIm (.int 0)) (.opCall .lt (.opCall .div (.float 1 0) cpxIm) (.int 0))))
def cpxSignE : Expr := .ite cpxNegImE (.str "-") (.str "+")

/-- 左辺が Integer・Float で右辺が Complex（self）の二項演算 `op`: `Complex(左辺, 0)` にして計算する（Float は意味論の対象外）。
`==`・`!=` は左右を入れ替える（`num_equal`。左辺が無限大や NaN でも比べられる）。 -/
def cpxRopM (op : BinOp) : MethodDef :=
  cpxM ("%rop" ++ op.name) [cmpA] []
    (.ite (.orOp (.isA ratA "Integer") (.isA ratA "Float"))
      -- Integer の `+`・`*` は Complex が相手なら `rb_complex_plus(y, x)`・`rb_complex_mul(y, x)`（実数が相手の Complex の演算）。
      -- ほかは `coerce` で `Complex(左辺, 0)` にして計算する
      (match op with
        | .add | .mul => .ite (.isA ratA "Integer") (.opCall op .self ratA) (.opCall op (cpxNewE ratA (.int 0)) .self)
        | .eq | .ne => .opCall op .self ratA
        | _ => .opCall op (cpxNewE ratA (.int 0)) .self)
      (outOfModelE "Complex arithmetic with a value that is not a number"))

/-- `Complex#abs`（`nucomp_abs`）: 実部が 0 なら虚部の絶対値、虚部が 0 なら実部の絶対値（Float の部分があれば Float に）、
そうでなければ `hypot`（C の `hypot`。丸めの境目に近い値は意味論の対象外）。 -/
def cpxAbsE : Expr :=
  .ite (cpxZeroE cpxRe)
    (.seq (.assign "%a" (.send cpxIm "abs" []))
      (.ite (.andOp (.isA cpxRe "Float") (.notOp (.isA cpxIm "Float"))) (.send (.var "%a") "to_f" []) (.var "%a")))
    (.ite (cpxZeroE cpxIm)
      (.seq (.assign "%a" (.send cpxRe "abs" []))
        (.ite (.andOp (.notOp (.isA cpxRe "Float")) (.isA cpxIm "Float")) (.send (.var "%a") "to_f" []) (.var "%a")))
      (.send (.send cpxRe "to_f" []) "%hypot" [.send cpxIm "to_f" []]))

/-- `Complex#arg`（`atan2(虚部, 実部)`）。 -/
def cpxArgE : Expr := .send (.send cpxIm "to_f" []) "%atan2" [.send cpxRe "to_f" []]

/-- Complex のメソッド（CRuby 4.0.4 の complex.c と Numeric）。 -/
def cpxMethods : Methods :=
  [{ name := ctorName "Complex", params := [ctorKey, cmpA, cmpB], defaults := [.int 0], body := cpxCtorE },
   cpxM "real" [] [] cpxRe, cpxM "imaginary" [] [] cpxIm, cpxM "imag" [] [] cpxIm,
   cpxM "rectangular" [] [] (.arr [cpxRe, cpxIm]), cpxM "rect" [] [] (.arr [cpxRe, cpxIm]),
   cpxM "+" [cmpA] [] (cpxAddE .add), cpxM "-" [cmpA] [] (cpxAddE .sub), cpxM "*" [cmpA] [] cpxMulE,
   cpxM "/" [cmpA] [] (cpxDivGenE "quo"), cpxM "quo" [cmpA] [] (cpxDivGenE "quo"), cpxM "fdiv" [cmpA] [] (cpxDivGenE "fdiv"),
   cpxM "**" [cmpA] [] cpxPowE,
   cpxM "-@" [] [] (cpxNewE (.send cpxRe "-@" []) (.send cpxIm "-@" [])), cpxM "+@" [] [] .self,
   cpxM "conjugate" [] [] (cpxNewE cpxRe (.send cpxIm "-@" [])), cpxM "conj" [] [] (cpxNewE cpxRe (.send cpxIm "-@" [])),
   cpxM "abs2" [] [] (fAddE (.opCall .mul cpxRe cpxRe) (.opCall .mul cpxIm cpxIm)),
   cpxM "abs" [] [] cpxAbsE, cpxM "magnitude" [] [] cpxAbsE,
   cpxM "arg" [] [] cpxArgE, cpxM "angle" [] [] cpxArgE, cpxM "phase" [] [] cpxArgE,
   cpxM "polar" [] [] (.arr [.send .self "abs" [], .send .self "arg" []]),
   cpxM "coerce" [cmpA] []
     (.ite (.isA ratA "Complex") (.arr [ratA, .self])
       (.ite (realE ratA) (.arr [cpxNewE ratA (.int 0), .self]) (outOfModelE "Complex#coerce with a value that is not a number"))),
   cpxM "==" [cmpA] [] cpxEqE, cpxM "!=" [cmpA] [] (.notOp cpxEqE), cpxM "<=>" [cmpA] [] cpxCmpE,
   cpxM "eql?" [cmpA] []
     (.andOp (.isA ratA "Complex") (.andOp (.send cpxRe "eql?" [cpxReA]) (.send cpxIm "eql?" [cpxImA]))),
   cpxM "real?" [] [] (.bool false), cpxM "integer?" [] [] (.bool false),
   cpxM "finite?" [] [] (.bool true), cpxM "infinite?" [] [] .nil,
   cpxM "zero?" [] [] (.andOp (cpxZeroE cpxRe) (cpxZeroE cpxIm)),
   cpxM "nonzero?" [] [] (.ite (.andOp (cpxZeroE cpxRe) (cpxZeroE cpxIm)) .nil .self),
   cpxM "denominator" [] [] (.send (denE cpxRe) "lcm" [denE cpxIm]),
   cpxM "numerator" [] []
     (.seq (.assign "%d" (.send (denE cpxRe) "lcm" [denE cpxIm]))
       (cpxNewE (.binop .mul (numE cpxRe) (.binop .div (.var "%d") (denE cpxRe)))
         (.binop .mul (numE cpxIm) (.binop .div (.var "%d") (denE cpxIm))))),
   cpxM "to_i" [] [] (cpxToRealE "to_i" "Integer"), cpxM "to_int" [] [] (cpxToRealE "to_i" "Integer"),
   cpxM "to_f" [] [] (cpxToRealE "to_f" "Float"), cpxM "to_r" [] [] (cpxToRealE "to_r" "Rational"),
   cpxM "to_c" [] [] .self,
   cpxM "to_s" [] [] (.interp [.send cpxRe "to_s" [], cpxSignE, .send (.send cpxIm "abs" []) "to_s" [], .str "i"]),
   cpxM "inspect" [] []
     (.interp [.str "(", .send cpxRe "inspect" [], cpxSignE, .send (.send cpxIm "abs" []) "inspect" [],
       .ite (.isA cpxIm "Rational") (.str "*") (.str ""), .str "i)"])] ++
  [BinOp.add, .sub, .mul, .div, .eq, .ne].map cpxRopM

/-- Integer の Rational・Complex を作るメソッド（`to_r`・`rationalize`・`quo`・`i`・`to_c`）と、Integer・Float の `-@`。 -/
def intRatMethods : Methods :=
  [enumMethod "Integer" "to_r" [] [] (ratNewE .self (.int 1)),
   enumMethod "Integer" "rationalize" [cmpA] [.nil] (ratNewE .self (.int 1)),
   enumMethod "Integer" "quo" [cmpA] []
     (.ite (ratLikeE ratA) (ratNewE .self ratA)
       (.ite (.isA ratA "Float") (.send .self "fdiv" [ratA])
         (.ite (.isA ratA "Complex") (.opCall .div (cpxNewE .self (.int 0)) ratA) (ratOtherE "Integer")))),
   enumMethod "Integer" "i" [] [] (cpxNewE (.int 0) .self),
   enumMethod "Integer" "to_c" [] [] (cpxNewE .self (.int 0)),
   -- `rationalize` は `Float#rationalize(String)` が引数の `abs` を問い合わせるので、組み込みの名前にせず表に置く。
   -- eps は Integer・Float・Rational だけ（`floatRationalizeEpsE`。ほかの値は意味論の対象外なので `abs` は呼ばれない）
   enumMethod "Float" "rationalize" [cmpA] [enumOptU]
     (.ite (.var enumU) (.send .self "%rationalize" []) (.send .self "%rationalize" [.var cmpA])),
   enumMethod "Float" "to_c" [] [] (cpxNewE .self (.int 0)),
   enumMethod "Float" "i" [] [] (cpxNewE (.int 0) .self),
   -- `harness/ast.rb` は Rational・Complex を使うプログラムの `-x` を `x.-@` に読む
   enumMethod "Integer" "-@" [] [] (.neg .self), enumMethod "Float" "-@" [] [] (.neg .self)]

/-! ### Time の本体（docs/decisions/2026-12-16-time-utc.md。`timeSend`）。比較は Comparable の本体（`<=>` から） -/
def timeMethods : Methods :=
  let tm (f : String) (ps : List String) : MethodDef :=
    enumMethod "Time" f ps [] (.send .nil "%time" (.str f :: .self :: ps.map .var))
  let tmd (f : String) : MethodDef :=
    enumMethod "Time" f ["%x"] [.int 0] (.send .nil "%time" [.str f, .self, .var "%x"])
  let s (f : String) : Expr := .send .self f []
  [tm "year" [], tm "mon" [], tm "month" [], tm "day" [], tm "mday" [], tm "hour" [], tm "min" [], tm "sec" [],
   tm "wday" [], tm "yday" [], tm "sunday?" [], tm "monday?" [], tm "tuesday?" [], tm "wednesday?" [], tm "thursday?" [],
   tm "friday?" [], tm "saturday?" [], tm "to_i" [], tm "tv_sec" [], tm "usec" [], tm "tv_usec" [], tm "nsec" [],
   tm "tv_nsec" [], tm "subsec" [], tm "to_f" [], tm "to_r" [], tm "utc?" [], tm "gmt?" [], tm "zone" [], tm "utc_offset" [],
   tm "gmt_offset" [], tm "gmtoff" [], tm "dst?" [], tm "isdst" [], tm "utc" [], tm "gmtime" [], tm "getutc" [],
   tm "getgm" [], tm "%getutc" [], tm "to_s" [], tm "inspect" [], tm "ctime" [], tm "asctime" [],
   tmd "iso8601", tmd "xmlschema", tmd "floor", tmd "ceil", tmd "round",
   tm "+" ["%x"], tm "-" ["%x"], tm "<=>" ["%x"], tm "eql?" ["%x"],
   enumMethod "Time" "to_a" [] []
     (.arr [s "sec", s "min", s "hour", s "day", s "mon", s "year", s "wday", s "yday", s "isdst", s "zone"])] ++
  comparableMethods "Time"

/-- Rational・Complex の表（自分のメソッドが先で、Rational の `<` などは Comparable の本体）。 -/
def ratCpxTable : Methods :=
  ratMethods ++ comparableMethods "Rational" ++ cpxMethods ++ intRatMethods

/-! ### StringIO（docs/decisions/2026-12-17-stringio.md）

`require "stringio"` の StringIO。Set と同じく、ヒープの `.fields` のオブジェクトで、メソッドは意味論の式で書く。
インスタンス変数は中身の String `@s`（`StringIO.new(s)` の s そのもの。書くと s も変わる）、読み書きする位置 `@pos`（バイト）、
`gets` で数える行番号 `@lineno`、読む側を閉じたか `@cr`、書く側を閉じたか `@cw`（docs/decisions/2026-12-22-stringio-close-sides.md）。

- 位置はバイトで数え、読むのは `@s.byteslice`（docs/decisions/2026-12-20-stringio-utf8.md）。中身は ASCII だけか正しい UTF-8 の
  String のとき（壊れた UTF-8・ASCII-8BIT の中身は意味論の対象外）
- 書くのは `@s.replace(...)` で中身を置き換える。`@s` が書き換えのない値 `.str`（リテラル）なら `replace` が意味論の対象外にする
  （CRuby 4.0 のリテラルは chilled で書けるが、Spinel は凍結していて IOError）
- 閉じた側の読み書きは IOError（"not opened for reading"・"not opened for writing"）
- `read(n)` の値は CRuby では ASCII-8BIT。ASCII だけなら意味論は `.str` のまま（`==`・表示は同じで、ASCII だけの String の `encoding` は
  意味論の対象外）、ほかは `b` で ASCII-8BIT のバイト列の String にする -/

def sioS : Expr := .ivar "@s"
def sioPos : Expr := .ivar "@pos"
def sioLen : Expr := .send sioS "bytesize" []
def sioM (f : String) (ps : List String) (ds : List Expr) (body : Expr) : MethodDef := enumMethod "StringIO" f ps ds body
/-- 可変長引数 `*%r` のメソッド。 -/
def sioRestM (f : String) (body : Expr) : MethodDef := { sioM f [] [] body with rest := some enumR }
/-- 読む側が開いていれば `e`、閉じていれば IOError（CRuby の `readable`）。 -/
def sioReadableE (e : Expr) : Expr := .ite (.ivar "@cr") (.raiseC "IOError" (.str "not opened for reading")) e
/-- 書く側を閉じたか（`closed_write?`）。`close_write` を呼んでいなくても、CRuby は凍結した String の上の StringIO を書けないものとして
作る（true）が、Spinel は false。意味論の書き換えのない値 `.str` は凍結しているかを区別しないので、`replace` に自分を渡して
書き換えできる String かを確かめる（`.str` なら意味論の対象外。書き換えできる String なら何も変わらない）。`binmode` の後（`@bin`）は
書き換えできると分かっている。 -/
def sioWClosedE : Expr :=
  .orOp (.ivar "@cw") (.seq (.ite (.ivar "@bin") .nil (.send sioS "replace" [sioS])) (.bool false))
/-- 両側とも閉じたか（`closed?`）。 -/
def sioClosedE : Expr := .andOp (.ivar "@cr") sioWClosedE
/-- `x` が ASCII だけか、正しい UTF-8 の String か（ASCII だけの String の `encoding` は意味論の対象外なので先に見る）。 -/
def sioUtf8E (x : Expr) : Expr :=
  .orOp (.send x "ascii_only?" [])
    (.andOp (.send x "valid_encoding?" []) (.binop .eq (.send (.send x "encoding" []) "name" []) (.str "UTF-8")))
/-- 中身が ASCII だけか正しい UTF-8 なら `e`。 -/
def sioTextE (f : String) (e : Expr) : Expr :=
  .ite (sioUtf8E sioS) e (outOfModelE s!"StringIO#{f} with contents other than valid UTF-8")
/-- 読む側が開いていて、中身が ASCII だけか正しい UTF-8 なら `e`。 -/
def sioOkE (f : String) (e : Expr) : Expr := sioReadableE (sioTextE f e)
/-- 位置が終わりか、終わりより後か。 -/
def sioEofE : Expr := .binop .ge sioPos sioLen
/-- 位置から `n` バイトを読んで位置を進め、読んだ String を返す（`%r` を使う）。文字の途中で切れば壊れた UTF-8 の String。 -/
def sioTakeE (n : Expr) : Expr :=
  .seq (.assign enumR (.send sioS "byteslice" [sioPos, n]))
    (.seq (.ivarSet "@pos" (.binop .add sioPos (.send (.var enumR) "bytesize" []))) (.var enumR))
/-- 位置から `n` バイトを読む（`sioTakeE`）。読んだものが壊れた UTF-8（位置が文字の途中）なら意味論の対象外: CRuby 4.0.4 の StringIO は
中身の String が覚えている「正しい UTF-8」の印を切り出したものにも写すので、`valid_encoding?` が true になり `size` なども
文字の数え方が変わる（Spinel はまた別の数を返す）。 -/
def sioTakeOkE (n : Expr) : Expr :=
  .seq (sioTakeE n) (.ite (.send (.var enumR) "valid_encoding?" []) (.var enumR)
    (outOfModelE "StringIO reading from the middle of a character (CRuby marks the result as valid UTF-8)"))
/-- `read(n)`: `sioTakeE` の値を ASCII-8BIT にする（CRuby の `strio_read` は長さつきなら中身によらず ASCII-8BIT。どのバイトも正しい）。 -/
def sioTakeBinE (n : Expr) : Expr :=
  .send (sioTakeE n) "b" []
/-- 位置の1文字（`getc`。CRuby の `rb_enc_mbclen`）: 位置から始まる正しい UTF-8 の1文字、なければ1バイト（`%r`・`%p` を使う）。 -/
def sioCharE : Expr :=
  let one (k : Nat) : Expr := .send sioS "byteslice" [sioPos, .int k]
  let isChar (k : Nat) : Expr :=
    .andOp (.send (one k) "valid_encoding?" []) (.binop .eq (.send (one k) "size" []) (.int 1))
  .seq (.assign enumP (.ite (isChar 1) (.int 1) (.ite (isChar 2) (.int 2) (.ite (isChar 3) (.int 3)
      (.ite (isChar 4) (.int 4) (.int 1))))))
    (sioTakeOkE (.var enumP))
/-- 位置から終わりまで。 -/
def sioRestE : Expr := sioTakeOkE (.binop .sub sioLen sioPos)
/-- 区切り `sep`（空でない String か nil）の検査。空の String（段落の区切り）などは意味論の対象外。 -/
def sioSepE (f : String) (sep : Expr) (e : Expr) : Expr :=
  .ite (.orOp (.isA sep "NilClass") (.andOp (.isA sep "String") (.notOp (.send sep "empty?" [])))) e
    (outOfModelE s!"StringIO#{f} with a separator other than a non-empty String or nil")
/-- `gets`・`each_line` などの引数 `(sep, limit)`（CRuby の `prepare_getline_args`）をそろえてから `e`: 引数が Integer 1つなら
上限で、区切りは改行（2つ目を省いた印は `%u`）。区切り `%a` は `sioSepE`、上限 `%b` は nil か int64 の Integer。 -/
def sioArgE (f : String) (e : Expr) : Expr :=
  .seq (.ite (.andOp (.var enumU) (.isA (.var cmpA) "Integer"))
      (.seq (.assign cmpB (.var cmpA)) (.assign cmpA (.str "\n"))) .nil) <|
  sioSepE f (.var cmpA) <|
  .ite (.orOp (.isA (.var cmpB) "NilClass") (.andOp (.isA (.var cmpB) "Integer")
      (.andOp (.binop .ge (.var cmpB) (.int (-9223372036854775808))) (.binop .le (.var cmpB) (.int 9223372036854775807))))) e
    (outOfModelE s!"StringIO#{f} with a limit other than an Integer in the int64 range or nil")
/-- 上限が 0 か（`gets(0)` は `""`、`each_line(0)`・`readlines(0)` は ArgumentError）。 -/
def sioLimZeroE : Expr := .binop .eq (.var cmpB) (.int 0)
def sioLimZeroErrE (f : String) : Expr := .raiseC "ArgumentError" (.str s!"invalid limit: 0 for {f}")
/-- `gets(sep, limit)` の本体（区切り `%a`・上限 `%b`。CRuby の `strio_getline`）: 終わりなら nil。そうでなければ行番号を1つ増やし、
区切りまで（なければ終わりまで）を読む（`%i`・`%n`・`%q` を使う）。上限が正で、位置から後ろより短ければ、`%q` を上限のバイト数を
含む文字の終わりまで（`rb_enc_right_char_head`）に切ってから探す。区切りは `%q` の中を文字で探す（正しい UTF-8 なら、バイトで
探しても文字の境目でしか当たらない）。位置が文字の途中なら意味論の対象外（`sioTakeOkE`）。 -/
def sioGetsE : Expr :=
  .ite sioEofE .nil <|
  .seq (.ivarSet "@lineno" (.binop .add (.ivar "@lineno") (.int 1))) <|
  .seq (.assign enumQ (.send sioS "byteslice" [sioPos, .binop .sub sioLen sioPos])) <|
  .ite (.notOp (sioUtf8E (.var enumQ)))
    (outOfModelE "StringIO reading from the middle of a character (CRuby marks the result as valid UTF-8)") <|
  .seq (.ite (.andOp (.isA (.var cmpB) "Integer") (.andOp (.binop .gt (.var cmpB) (.int 0))
        (.binop .lt (.var cmpB) (.send (.var enumQ) "bytesize" []))))
      (.seq (.assign enumN (.var cmpB))
        (.seq (.whileLoop (.notOp (.send (.send (.var enumQ) "byteslice" [.int 0, .var enumN]) "valid_encoding?" []))
            (.assign enumN (.binop .add (.var enumN) (.int 1))))
          (.assign enumQ (.send (.var enumQ) "byteslice" [.int 0, .var enumN])))) .nil) <|
  -- 区切りが書き換えられる String でもよいように、`"" + sep` で値の String にしてから探す
  .seq (.assign enumI (.ite (.isA (.var cmpA) "NilClass") .nil
    (.send (.var enumQ) "index" [.binop .add (.str "") (.var cmpA)]))) <|
  .ite (.isA (.var enumI) "NilClass") (sioTakeE (.send (.var enumQ) "bytesize" []))
    (sioTakeE (.send (.send (.var enumQ) "[]" [.int 0, .binop .add (.var enumI) (.send (.var cmpA) "size" [])]) "bytesize" []))
/-- 終わりなら EOFError、そうでなければ `e`（`readline`・`readchar`・`readbyte`）。 -/
def sioEofErrE (e : Expr) : Expr := .ite sioEofE (.raiseC "EOFError" (.str "end of file reached")) e
/-- `getbyte` の本体（`%r` を使う）。 -/
def sioByteE : Expr :=
  .seq (.assign enumR (.send sioS "getbyte" [sioPos])) (.seq (.ivarSet "@pos" (.binop .add sioPos (.int 1))) (.var enumR))
/-- 位置に String `%s` を書いて、書いたバイト数を返す。位置が終わりより後なら、間を `"\0"` で埋める。
空の String は何もしない（CRuby の `strio_write` は長さ 0 なら埋めずに 0 を返す）。前 `%p` と後ろ `%q` はバイトで切る。書くものが
ASCII だけか正しい UTF-8 で、前と後ろが文字の境目で切れるときだけ（ほかは中身が壊れた UTF-8 になるので意味論の対象外）。 -/
def sioWriteSE : Expr :=
  .ite (.send (.var enumS) "empty?" []) (.int 0) <|
  .ite (.notOp (sioUtf8E (.var enumS))) (outOfModelE "StringIO#write of a String other than valid UTF-8") <|
  .seq (.ite (.binop .gt sioPos sioLen) (.send sioS "<<" [.binop .mul (.str "\x00") (.binop .sub sioPos sioLen)]) .nil)
    (.seq (.assign enumK (.binop .add sioPos (.send (.var enumS) "bytesize" [])))
      (.seq (.assign enumP (.send sioS "byteslice" [.int 0, sioPos]))
        (.seq (.assign enumQ (.ite (.binop .lt (.var enumK) sioLen) (.send sioS "byteslice" [.var enumK, .binop .sub sioLen (.var enumK)]) (.str "")))
          (.ite (.notOp (.andOp (.send (.var enumP) "valid_encoding?" []) (.send (.var enumQ) "valid_encoding?" [])))
            (outOfModelE "StringIO#write in the middle of a character")
            (.seq (.send sioS "replace" [.binop .add (.binop .add (.var enumP) (.var enumS)) (.var enumQ)])
              (.seq (.ivarSet "@pos" (.var enumK)) (.send (.var enumS) "bytesize" [])))))))
/-- 書く文字列: String は複製して UTF-8 として読む（`read(n)` が返す ASCII-8BIT の String も、中身が正しい UTF-8 ならそのバイトを
書く。CRuby の `strio_write` は ASCII-8BIT から UTF-8 に変換できないときバイトのまま足す）。ほかの値は `to_s`。 -/
def sioToStrE (e : Expr) : Expr :=
  .ite (.isA e "String") (.send (.send e "dup" []) "force_encoding" [.str "UTF-8"]) (.interp [e])
/-- `binmode` を呼んだか（CRuby の `ptr->enc` が ASCII-8BIT）。`binmode` が `@bin` を立てる（`StringIO.new` は立てないので nil）。
`binmode` のあとの書き込み・押し戻し・`string=` は意味論の対象外（書き込みは中身を ASCII-8BIT のまま足すが、意味論の
バイト列の String は `+` で繋げない。`string=` は `ptr->enc` を戻さないので、新しい中身を ASCII-8BIT として読む）。 -/
def sioBinE : Expr := .ivar "@bin"
/-- 位置の前に String `e` のバイトを押し戻す（CRuby 4.0.4 の `strio_unget_bytes`。`ungetc`・`ungetbyte`）。値は nil。
押し戻すものが位置より短ければ、位置の前のバイトを上書きして位置を下げる（位置が終わりより後なら、間を `"\0"` で埋める。
`sioWriteSE` に書かせる）。長ければ、位置から後ろの前に置いて位置を 0 にする（位置より前は消える）。中身は複製して UTF-8 として
読む（`sioToStrE`。CRuby も変換できないものはバイトのまま押し戻す）。押し戻すものが ASCII だけか正しい UTF-8 で、
押し戻した前と後ろが文字の境目のときだけ（ほかは中身が壊れた UTF-8 になるので意味論の対象外）。中身の String そのものを
押し戻しても、先に複製するので CRuby と同じ（CRuby は動かす前のバイトを写す）。書く側が閉じていても押し戻せる。 -/
def sioUngetE (f : String) (e : Expr) : Expr :=
  .seq (.assign enumS (sioToStrE e)) <|
  .ite (.notOp (sioUtf8E (.var enumS))) (outOfModelE s!"StringIO#{f} of a String other than valid UTF-8") <|
  .ite (.binop .le (.send (.var enumS) "bytesize" []) sioPos)
    (.seq (.ivarSet "@pos" (.binop .sub sioPos (.send (.var enumS) "bytesize" [])))
      (.seq sioWriteSE (.seq (.ivarSet "@pos" (.binop .sub sioPos (.send (.var enumS) "bytesize" []))) .nil)))
    (.seq (.assign enumQ (.ite (.binop .lt sioPos sioLen) (.send sioS "byteslice" [sioPos, .binop .sub sioLen sioPos]) (.str "")))
      (.ite (.notOp (.send (.var enumQ) "valid_encoding?" [])) (outOfModelE s!"StringIO#{f} in the middle of a character")
        (.seq (.send sioS "replace" [.binop .add (.binop .add (.str "") (.var enumS)) (.var enumQ)])
          (.seq (.ivarSet "@pos" (.int 0)) .nil))))
/-- ASCII の文字 `n`（0〜127 の Integer）の UTF-8 の String。`Integer#chr` は US-ASCII の String（名前のない制御文字の
`inspect` が UTF-8 と違う）なので、ASCII の文字を並べた String から切り出す。 -/
def sioAsciiE (n : Expr) : Expr := .send (.str (String.mk ((List.range 128).map Char.ofNat))) "[]" [n]
/-- 0x80 以上 0x10FFFF 以下でサロゲートでない Integer `n` の文字の UTF-8 の String（2〜4 バイトを組み立てる）。 -/
def sioCodeE (n : Expr) : Expr :=
  let tail (d : Int) : Expr := .binop .add (.int 0x80) (.binop .mod (.binop .div n (.int d)) (.int 64))
  let lead (b d : Int) : Expr := .binop .add (.int b) (.binop .div n (.int d))
  let mk (bs : List Expr) : Expr := .send (.send (.str "") "%str_new" []) "append_as_bytes" bs
  .ite (.binop .lt n (.int 0x800)) (mk [lead 0xC0 64, tail 1]) <|
  .ite (.binop .lt n (.int 0x10000)) (mk [lead 0xE0 4096, tail 64, tail 1])
    (mk [lead 0xF0 262144, tail 4096, tail 64, tail 1])
/-- `ungetc`・`ungetbyte` の初めの検査（CRuby の `readable`・`check_modifiable`）: 読む側が閉じていれば IOError（nil を渡したときは Spinel が
何もしないので意味論の対象外）、中身が書き換えのない値
（`StringIO.new("lit")`。CRuby 4.0 のリテラルは chilled で書けるが、Spinel は凍結していて IOError）なら意味論の対象外。
`replace` に自分を渡して確かめる（書き換えできる String なら何も変わらない）。nil は何もしない。 -/
def sioUngetCheckE (f : String) (e : Expr) : Expr :=
  .ite (.andOp (.ivar "@cr") (.isA (.var cmpA) "NilClass"))
    (outOfModelE s!"StringIO#{f}(nil) on a StringIO closed for reading (CRuby raises IOError, Spinel does not)") <|
  sioOkE f <|
  .ite sioBinE (outOfModelE s!"StringIO#{f} after binmode") <|
  .seq (.send sioS "replace" [sioS]) <|
  .ite (.isA (.var cmpA) "NilClass") .nil e
/-- 書く側が閉じているときに値 `x` を書く式: IOError。`to_s` が利用者のメソッドになりうる値は、CRuby と Spinel で `to_s` を呼ぶか
（呼ぶのは検査の前か）が違うので意味論の対象外。 -/
def sioWClosedErrE (f : String) (x : Expr) : Expr :=
  .ite (.orOp (.isA x "String") (.orOp (.isA x "Integer") (.orOp (.isA x "Symbol") (.orOp (.isA x "Float") (.isA x "NilClass")))))
    (.raiseC "IOError" (.str "not opened for writing"))
    (outOfModelE s!"StringIO#{f} of a value of this class on a StringIO closed for writing")
/-- 値 `e` を `to_s` にして書く（`write`・`print`・`<<`）。 -/
def sioWriteE (f : String) (e : Expr) : Expr :=
  .seq (.assign enumS e) <|
  .ite (.ivar "@cw") (sioWClosedErrE f (.var enumS)) <|
  sioTextE f (.ite sioBinE (outOfModelE s!"StringIO#{f} after binmode")
    (.seq (.assign enumS (sioToStrE (.var enumS))) sioWriteSE))
/-- `puts(*%r)` の書く文字列: 引数がなければ改行。配列は平らにして、要素ごとに `to_s` に改行で終わらなければ改行を足す
（CRuby 4.0.4 の `rb_io_puts`。空の配列は何も書かない）。 -/
def sioPutsStrE : Expr :=
  .ite (.send (.var enumR) "empty?" []) (.str "\n")
    (.send (.sendBlock (.send (.var enumR) "flatten" []) "map" [] [enumX] [enumX, enumY, cmpVar]
      (.seq (.assign enumY (sioToStrE (.var enumX)))
        (.ite (.send (.var enumY) "end_with?" [.str "\n"]) (.var enumY) (.binop .add (.var enumY) (.str "\n"))))) "join" [])
/-- `puts(*%r)`: 書く側が閉じていれば、平らにした引数の1つ目を書くところで IOError（空の配列だけなら何も書かないので nil）。 -/
def sioPutsE : Expr :=
  .ite (.ivar "@cw")
    (.seq (.assign enumS (.send (.var enumR) "flatten" []))
      (.ite (.andOp (.send (.var enumS) "empty?" []) (.notOp (.send (.var enumR) "empty?" []))) .nil
        (sioWClosedErrE "puts" (.send (.var enumS) "[]" [.int 0]))))
    (.seq (sioWriteE "puts" sioPutsStrE) .nil)
/-- 位置を `n`（0 以上の Integer）にする。負なら Errno::EINVAL（意味論の対象外）。 -/
def sioSeekE (f : String) (n : Expr) (ret : Expr) : Expr :=
  .ite (.notOp (.isA n "Integer")) (outOfModelE s!"StringIO#{f} with a non-Integer")
    (.ite (.binop .lt n (.int 0)) (outOfModelE s!"StringIO#{f} with a negative position (Errno::EINVAL)")
      (.seq (.ivarSet "@pos" n) ret))
/-- `seek(off, whence)`（CRuby 4.0.4 の `strio_seek`）: whence が 0（か nil）なら先頭から、1 なら今の位置から、2 なら終わりから `off`。
`off` を先に調べ（Integer でなければ意味論の対象外）、両側とも閉じていれば IOError、whence は Symbol なら TypeError、
0・1・2 でない Integer は Errno::EINVAL（意味論の対象外）。 -/
def sioSeekWhenceE : Expr :=
  .ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "StringIO#seek with a non-Integer") <|
  .ite sioClosedE (.raiseC "IOError" (.str "closed stream")) <|
  .ite (.isA (.var cmpB) "Symbol") (.raiseC "TypeError" (.str "no implicit conversion of Symbol into Integer")) <|
  .ite (.orOp (.isA (.var cmpB) "NilClass") (.binop .eq (.var cmpB) (.int 0))) (sioSeekE "seek" (.var cmpA) (.int 0)) <|
  .ite (.binop .eq (.var cmpB) (.int 1)) (sioSeekE "seek" (.binop .add sioPos (.var cmpA)) (.int 0)) <|
  .ite (.binop .eq (.var cmpB) (.int 2)) (sioSeekE "seek" (.binop .add sioLen (.var cmpA)) (.int 0))
    (outOfModelE "StringIO#seek with a whence other than 0, 1, 2 or nil")
/-- ブロックなしの `each_line(sep, limit)` が覚える内部のメソッド（引数は組 `[sep, limit]`）。 -/
def sioLinesName : String := "%sio_lines"
/-- 正規化した `(sep, limit)`（`%a`・`%b`）の `each_line` の Enumerator。区切り（上限があれば組）を覚える。違いは `inspect` だけで、
StringIO の上の Enumerator の `inspect` は意味論の対象外。 -/
def sioLinesEnumrE : Expr :=
  .ite (.isA (.var cmpB) "NilClass") (enumrNewE "each_line" (.var cmpA)) (enumrNewE sioLinesName (.arr [.var cmpA, .var cmpB]))
/-- 区切りまでを順にブロックに渡す（`each_line`・`each`）。例外のメッセージはどちらも `each_line`。
- CRuby は読む側が閉じているかを回す前に1度だけ確かめ、Spinel は行ごとに確かめるので、ブロックの中で閉じたら意味論の対象外
- 上限が 0 で読む側が閉じているときは、CRuby が IOError、Spinel が ArgumentError なので意味論の対象外
- ブロックなしは Enumerator。CRuby の `strio_each` は Enumerator を作る前に読む側を確かめる（上限が 0 かは回すときに確かめる） -/
def sioEachLineE (f : String) : Expr :=
  sioArgE f <|
  .ite (.notOp .blockGiven) (sioReadableE sioLinesEnumrE) <|
  .ite sioLimZeroE (.ite (.ivar "@cr") (outOfModelE s!"StringIO#{f}(0) on a StringIO closed for reading") (sioLimZeroErrE "each_line")) <|
  sioReadableE <|
  .seq (.whileLoop (.notOp (.ite (.ivar "@cr") (outOfModelE s!"StringIO#{f} closed for reading by its block") sioEofE))
    (sioTextE f (.yield [sioGetsE]))) .self
/-- 1つずつブロックに渡す（`each_char`・`each_byte`・`each_codepoint`）。読む側が閉じているかは読むたびに確かめる（ブロックの中で
閉じれば、最後まで読んだ後でも IOError）。ブロックなしは Enumerator（`RETURN_ENUMERATOR`。読むのは回すとき）。 -/
def sioEachUnitE (f : String) (e : Expr) : Expr :=
  .ite .blockGiven (.seq (.whileLoop (.notOp (sioReadableE sioEofE)) (sioTextE f (.yield [e]))) .self) (enumrNewE f .nil)
/-- 引数 `(sep, limit)` を `each_line` に渡す Enumerable のメソッド（`each_entry(sep)`・`to_a(sep)` など。CRuby は引数を `each` に渡す）。
`k` には `each_line(sep, limit)` の Enumerator の式を渡す（読む側が閉じているかは回すときに確かめる）。 -/
def sioLinesM (f : String) (k : Expr → Expr) : MethodDef :=
  sioM f [cmpA, cmpB] [.str "\n", enumOptU] (sioArgE f (k sioLinesEnumrE))
/-- ブロックなしの `each_entry(sep, limit)`・`reverse_each(sep, limit)` の Enumerator（`f` は内部のメソッドの名前）。受け手は StringIO で、
`each { ... }` は StringIO を返し、`size` は StringIO の `size`。CRuby と同じく作るときは読む側を確かめない。 -/
def sioEnumrE (f : String) : Expr := enumrNewE f (.arr [.var cmpA, .var cmpB])
/-- `sioEnumrE` が覚える内部のメソッド `f`（引数は組 `[sep, limit]`）: ブロックつきの `g(sep, limit)`。 -/
def sioPairM (f g : String) : MethodDef :=
  sioM f [cmpA] [] (.sendBlock .self g [.send (.var cmpA) "[]" [.int 0], .send (.var cmpA) "[]" [.int 1]]
    [enumX] [enumX] (.yield [.var enumX]))
/-- `inject(op)`・`reduce(op)`（op は String か Symbol。ブロックなし）: 行が1つ以下なら op を呼ばない。2つ以上なら `+` だけ。
ほかの形は Enumerable の本体。 -/
def sioInjectE : Expr :=
  .ite (.andOp (.notOp .blockGiven) (.andOp (.notOp (.var enumU)) (.andOp (.var enumV)
      (.orOp (.isA (.var cmpA) "String") (.isA (.var cmpA) "Symbol")))))
    (.seq (.assign enumF (.bool true)) (enumFoldE .nil
      (.ite (.var enumF) (.seq (.assign enumF (.bool false)) (.assign enumR (.var enumX)))
        (.ite (.binop .eq (.binop .add (.str "") (.send (.var cmpA) "to_s" [])) (.str "+"))
          (.assign enumR (.binop .add (.var enumR) (.var enumX)))
          (outOfModelE "StringIO#inject of a method name other than +")))))
    enumInjectE

/-- StringIO が自分で持つメソッド（CRuby 4.0.4 の ext/stringio）。 -/
def sioMethods : Methods :=
  [{ name := ctorName "StringIO", params := [ctorKey, cmpA], defaults := [.send (.str "") "%str_new" []],
     body := .seq (.assign ctorKey (.send (.var ctorKey) "%alloc" []))
       (.ite (.notOp (.isA (.var cmpA) "String")) (outOfModelE "StringIO.new with a non-String")
         (.seq (.ivarSet "@s" (.var cmpA)) (.seq (.ivarSet "@pos" (.int 0)) (.seq (.ivarSet "@lineno" (.int 0))
           (.seq (.ivarSet "@cr" (.bool false)) (.seq (.ivarSet "@cw" (.bool false)) (.var ctorKey))))))) },
   sioM "string" [] [] sioS,
   -- 閉じた側は開き直さない（`strio_set_string` が戻すのは中身の String が書けるかだけ）
   sioM "string=" [cmpA] [] (.ite sioBinE (outOfModelE "StringIO#string= after binmode (the data mode stays binary)") <|
     .ite (.notOp (.isA (.var cmpA) "String")) (outOfModelE "StringIO#string= with a non-String")
     (.seq (.ivarSet "@s" (.var cmpA)) (.seq (.ivarSet "@pos" (.int 0)) (.seq (.ivarSet "@lineno" (.int 0)) (.var cmpA))))),
   -- 読む
   sioM "read" [cmpA] [enumOptU] (sioOkE "read"
     (.ite (.orOp (.var enumU) (.isA (.var cmpA) "NilClass")) (.ite sioEofE (.str "") sioRestE)
       (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "StringIO#read with a non-Integer length")
         (.ite (.binop .lt (.var cmpA) (.int 0))
           (.raiseC "ArgumentError" (.interp [.str "negative length ", .var cmpA, .str " given"]))
           (.ite (.binop .eq (.var cmpA) (.int 0)) (.send (.str "") "b" []) (.ite sioEofE .nil (sioTakeBinE (.var cmpA)))))))),
   -- `(sep, limit)`（docs/decisions/2026-12-22-stringio-close-sides.md）
   sioM "gets" [cmpA, cmpB] [.str "\n", enumOptU] (sioArgE "gets" (sioOkE "gets" (.ite sioLimZeroE (.str "") sioGetsE))),
   sioM "readline" [cmpA, cmpB] [.str "\n", enumOptU] (sioArgE "readline" (sioOkE "readline"
     (.ite sioLimZeroE (.str "") (sioEofErrE sioGetsE)))),
   sioM "readlines" [cmpA, cmpB] [.str "\n", enumOptU] (sioArgE "readlines" (sioOkE "readlines" (.ite sioLimZeroE (sioLimZeroErrE "readlines")
     (.seq (.assign enumH (.arr [])) (.seq (.whileLoop (.notOp sioEofE) (enumPushE enumH sioGetsE)) (.var enumH)))))),
   sioM "each_line" [cmpA, cmpB] [.str "\n", enumOptU] (sioEachLineE "each_line"),
   sioM "each" [cmpA, cmpB] [.str "\n", enumOptU] (sioEachLineE "each"),
   sioPairM sioLinesName "each_line", sioPairM "%sio_entry" "each_entry", sioPairM "%sio_rev" "reverse_each",
   sioLinesM "each_entry" (fun e => .ite .blockGiven (.seq (.sendBlock e "each" [] [enumX] [enumX] (.yield [.var enumX])) .self)
     (sioEnumrE "%sio_entry")),
   -- ブロックなしは `each_entry` の Enumerator の `with_index`（回すと、どちらも元の StringIO を返す）
   sioLinesM "each_with_index" (fun e => .ite .blockGiven
     (.seq (.sendBlock e "each_with_index" [] [enumX, enumY] [enumX, enumY] (.yield [.var enumX, .var enumY])) .self)
     (.send (sioEnumrE "%sio_entry") "with_index" [.int 0])),
   sioLinesM "reverse_each" (fun e => .ite .blockGiven
     (.seq (.sendBlock e "reverse_each" [] [enumX] [enumX] (.yield [.var enumX])) .self) (sioEnumrE "%sio_rev")),
   sioLinesM "to_a" (fun e => .send e "to_a" []), sioLinesM "entries" (fun e => .send e "to_a" []),
   sioLinesM "to_h" (fun e => .ite .blockGiven (.sendBlock e "to_h" [] [enumX] [enumX] (.yield [.var enumX])) (.send e "to_h" [])),
   sioM "inject" [cmpA, cmpB] [enumOptU, enumOptV] sioInjectE, sioM "reduce" [cmpA, cmpB] [enumOptU, enumOptV] sioInjectE,
   sioM "getc" [] [] (sioOkE "getc" (.ite sioEofE .nil sioCharE)),
   sioM "readchar" [] [] (sioOkE "readchar" (sioEofErrE sioCharE)),
   sioM "getbyte" [] [] (sioOkE "getbyte" (.ite sioEofE .nil sioByteE)),
   sioM "readbyte" [] [] (sioOkE "readbyte" (sioEofErrE sioByteE)),
   -- ブロックなしは Enumerator（`RETURN_ENUMERATOR`。読むのは回すとき。docs/decisions/2026-12-21-stringio-unget-enumerator.md）
   sioM "each_char" [] [] (sioEachUnitE "each_char" sioCharE),
   sioM "each_byte" [] [] (sioEachUnitE "each_byte" sioByteE),
   -- 位置の1文字の符号位置（`rb_enc_codepoint_len`）。位置が文字の途中なら `sioCharE` が意味論の対象外にする
   sioM "each_codepoint" [] [] (sioEachUnitE "each_codepoint" (.send sioCharE "ord" [])),
   -- `ungetc(c)`: Integer は文字の符号位置（0x110000 から int の範囲の終わりまでは CRuby も Spinel も RangeError。サロゲート・負の数・
   -- int の外は CRuby と Spinel で違うので意味論の対象外）。空の String は何もしない
   sioM "ungetc" [cmpA] [] (sioUngetCheckE "ungetc"
     (.ite (.isA (.var cmpA) "Integer")
       (.ite (.andOp (.binop .ge (.var cmpA) (.int 0)) (.binop .lt (.var cmpA) (.int 128)))
         (sioUngetE "ungetc" (sioAsciiE (.var cmpA))) <|
       .ite (.orOp (.andOp (.binop .ge (.var cmpA) (.int 128)) (.binop .lt (.var cmpA) (.int 0xD800)))
           (.andOp (.binop .ge (.var cmpA) (.int 0xE000)) (.binop .lt (.var cmpA) (.int 0x110000))))
         (sioUngetE "ungetc" (sioCodeE (.var cmpA)))
         (.ite (.andOp (.binop .ge (.var cmpA) (.int 0x110000)) (.binop .lt (.var cmpA) (.int 2147483648)))
           (.raiseC "RangeError" (.interp [.var cmpA, .str " out of char range"]))
           (outOfModelE "StringIO#ungetc with an Integer that is a surrogate, negative, or outside the int range")))
       (.ite (.isA (.var cmpA) "String") (.ite (.send (.var cmpA) "empty?" []) .nil (sioUngetE "ungetc" (.var cmpA)))
         (outOfModelE "StringIO#ungetc with a non-String, non-Integer")))),
   -- `ungetbyte(c)`: Integer は下位 8 ビット（ASCII の範囲だけ）。String はバイトのまま
   sioM "ungetbyte" [cmpA] [] (sioUngetCheckE "ungetbyte"
     (.ite (.isA (.var cmpA) "Integer")
       (.seq (.assign enumK (.binop .mod (.var cmpA) (.int 256)))
         (.ite (.binop .lt (.var enumK) (.int 128)) (sioUngetE "ungetbyte" (sioAsciiE (.var enumK)))
           (outOfModelE "StringIO#ungetbyte with a non-ASCII byte")))
       (.ite (.isA (.var cmpA) "String") (.ite (.send (.var cmpA) "empty?" []) .nil (sioUngetE "ungetbyte" (.var cmpA)))
         (outOfModelE "StringIO#ungetbyte with a non-String, non-Integer")))),
   sioM "eof?" [] [] (sioReadableE sioEofE), sioM "eof" [] [] (sioReadableE sioEofE),
   -- 書く
   sioRestM "write" (.seq (.assign enumN (.int 0))
     (.seq (setArrEachE (.var enumR) (.assign enumN (.binop .add (.var enumN) (sioWriteE "write" (.var enumX))))) (.var enumN))),
   sioRestM "print" (.ite (.send (.var enumR) "empty?" []) (outOfModelE "StringIO#print without arguments (prints $_)")
     (.seq (setArrEachE (.var enumR) (sioWriteE "print" (.var enumX))) .nil)),
   sioRestM "puts" sioPutsE,
   sioM "<<" [cmpA] [] (.seq (sioWriteE "<<" (.var cmpA)) .self),
   -- `putc(c)`: String なら先頭の1文字、Integer なら下位 8 ビットの文字（ASCII の範囲だけ）。c を返す
   sioM "putc" [cmpA] [] (.seq
     (.ite (.isA (.var cmpA) "String") (sioWriteE "putc" (.send (.var cmpA) "[]" [.int 0, .int 1]))
       (.ite (.isA (.var cmpA) "Integer")
         (.seq (.assign enumK (.binop .mod (.var cmpA) (.int 256)))
           (.ite (.binop .lt (.var enumK) (.int 128)) (sioWriteE "putc" (.send (.var enumK) "chr" []))
             (outOfModelE "StringIO#putc with a non-ASCII byte")))
         (outOfModelE "StringIO#putc with a non-String, non-Integer")))
     (.var cmpA)),
   -- `truncate(n)`: 中身を n バイトにする（長くするときは `"\0"` で埋める）。位置は変えない。0 を返す
   sioM "truncate" [cmpA] [] (.ite (.ivar "@cw") (.raiseC "IOError" (.str "not opened for writing")) <| sioTextE "truncate"
     (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "StringIO#truncate with a non-Integer")
       (.ite (.binop .lt (.var cmpA) (.int 0)) (outOfModelE "StringIO#truncate with a negative length (Errno::EINVAL)")
         (.seq (.ite (.binop .lt (.var cmpA) sioLen)
             (.seq (.assign enumP (.send sioS "byteslice" [.int 0, .var cmpA]))
               (.ite (.send (.var enumP) "valid_encoding?" []) (.send sioS "replace" [.var enumP])
                 (outOfModelE "StringIO#truncate in the middle of a character")))
             (.send sioS "<<" [.binop .mul (.str "\x00") (.binop .sub (.var cmpA) sioLen)]))
           (.int 0))))),
   -- 位置と行番号
   sioM "pos" [] [] sioPos, sioM "tell" [] [] sioPos,
   sioM "pos=" [cmpA] [] (sioSeekE "pos=" (.var cmpA) (.var cmpA)),
   sioM "seek" [cmpA, cmpB] [.int 0] sioSeekWhenceE,
   sioM "rewind" [] [] (.seq (.ivarSet "@pos" (.int 0)) (.seq (.ivarSet "@lineno" (.int 0)) (.int 0))),
   sioM "lineno" [] [] (.ivar "@lineno"),
   sioM "lineno=" [cmpA] [] (.ite (.notOp (.isA (.var cmpA) "Integer")) (outOfModelE "StringIO#lineno= with a non-Integer")
     (.seq (.ivarSet "@lineno" (.var cmpA)) (.var cmpA))),
   sioM "size" [] [] (.send sioS "bytesize" []), sioM "length" [] [] (.send sioS "bytesize" []),
   -- 閉じる・ほかの問い合わせ
   sioM "close" [] [] (.seq (.ivarSet "@cr" (.bool true)) (.seq (.ivarSet "@cw" (.bool true)) .nil)),
   sioM "close_read" [] [] (.seq (.ivarSet "@cr" (.bool true)) .nil),
   -- 凍結した String の上なら CRuby は IOError（"closing non-duplex IO for writing"）、Spinel は nil（`sioWClosedE` と同じく確かめる）
   sioM "close_write" [] [] (.seq sioWClosedE (.seq (.ivarSet "@cw" (.bool true)) .nil)),
   sioM "closed?" [] [] sioClosedE, sioM "closed_read?" [] [] (.ivar "@cr"), sioM "closed_write?" [] [] sioWClosedE,
   sioM "fileno" [] [] .nil, sioM "pid" [] [] .nil, sioM "internal_encoding" [] [] .nil,
   -- `binmode` の後は ASCII-8BIT、ほかは中身の String の `encoding`（ASCII だけの String は意味論の対象外）
   sioM "external_encoding" [] [] (.ite sioBinE (.send (.send (.str "é") "b" []) "encoding" []) (.send sioS "encoding" [])),
   sioM "sync" [] [] (.bool true), sioM "fsync" [] [] (.int 0),
   sioM "isatty" [] [] (.bool false), sioM "tty?" [] [] (.bool false),
   sioM "flush" [] [] .self,
   -- `binmode`（`strio_binmode`）: 中身を ASCII-8BIT にして自分を返す。読む値も ASCII-8BIT（ASCII でない中身を読むのは意味論の対象外）。
   -- 書く側が閉じていれば中身の String は変えず、読む値だけを ASCII-8BIT にする（`inspect` が変わる）ので、読む側が開いていれば意味論の対象外
   sioM "binmode" [] [] (.seq (.ite (.ivar "@cw")
       (.ite (.ivar "@cr") .nil (outOfModelE "StringIO#binmode closed for writing but not for reading"))
       (.send sioS "force_encoding" [.str "ASCII-8BIT"]))
     (.seq (.ivarSet "@bin" (.bool true)) .self))]

/-- 組み込みのクラス StringIO の本体の表: StringIO が自分で持つメソッドが先で、残りは Enumerable の本体（`each` を使う。
`each` は位置から行を読み進めるので、Enumerable のメソッドも読んだ分だけ位置を進める）。 -/
def sioTable : Methods :=
  sioMethods ++
    (enumerableMethods "StringIO" ++ enumMoreMethods "StringIO" false ++ enumZipMinmaxMethods "StringIO" ++
      enumSliceWhenMethods "StringIO" ++ enumExtraMethods "StringIO" ++
      [enumMethod "StringIO" "cycle" [cmpA] [enumOptU] enumCycleE,
       -- docs/decisions/2026-12-20-stringio-utf8.md
       enumGrepM "StringIO" "grep" true (.send (.var cmpA) "===" [.var enumX]),
       enumGrepM "StringIO" "grep_v" false (.send (.var cmpA) "===" [.var enumX])]).map (enumrWrapM "StringIO")

/-! ### Mutex・Queue（docs/decisions/2026-12-17-mutex-queue.md）

スレッドは1本だけ（意味論は Thread を持たない）なので、Mutex はロックしているかの `@locked`、Queue は要素の配列 `@items` と
閉じたか `@closed` を持つオブジェクト（Set と同じくヒープの `.fields`）。クラスの名前は CRuby の `Thread::Mutex`・`Thread::Queue`。
ほかのスレッドを待つ操作（空の Queue の `pop`、ロックしたまま待つもの）は意味論の対象外（CRuby は deadlock の fatal）。 -/

def mtxM (f : String) (ps : List String) (ds : List Expr) (body : Expr) : MethodDef := enumMethod "Thread::Mutex" f ps ds body
/-- ロックする（もうロックしていれば ThreadError）。 -/
def mtxLockE : Expr :=
  .ite (.ivar "@locked") (.raiseC "ThreadError" (.str "deadlock; recursive locking")) (.ivarSet "@locked" (.bool true))
def mutexMethods : Methods :=
  [{ name := ctorName "Thread::Mutex", params := [ctorKey],
     body := .seq (.assign ctorKey (.send (.var ctorKey) "%alloc" [])) (.seq (.ivarSet "@locked" (.bool false)) (.var ctorKey)) },
   mtxM "lock" [] [] (.seq mtxLockE .self),
   mtxM "unlock" [] [] (.ite (.ivar "@locked") (.seq (.ivarSet "@locked" (.bool false)) .self)
     (.raiseC "ThreadError" (.str "Attempt to unlock a mutex which is not locked"))),
   mtxM "try_lock" [] [] (.ite (.ivar "@locked") (.bool false) (.seq (.ivarSet "@locked" (.bool true)) (.bool true))),
   mtxM "locked?" [] [] (.ivar "@locked"), mtxM "owned?" [] [] (.ivar "@locked"),
   -- `synchronize { ... }`: ロックしてブロックを呼び、どう抜けてもロックを外す（ブロックの中で外していたら意味論の対象外）
   mtxM "synchronize" [] [] (.ite (.notOp .blockGiven) (.raiseC "ThreadError" (.str "must be called with a block"))
     (.seq mtxLockE (.ensure (.yield []) (.ite (.ivar "@locked") (.ivarSet "@locked" (.bool false))
       (outOfModelE "Mutex#synchronize whose block unlocks the mutex")))))]

def queM (f : String) (ps : List String) (ds : List Expr) (body : Expr) : MethodDef := enumMethod "Thread::Queue" f ps ds body
def queItems : Expr := .ivar "@items"
/-- `push`・`<<`・`enq`: 閉じていれば ClosedQueueError、そうでなければ末尾に足して自分を返す。 -/
def quePushE : Expr :=
  .ite (.ivar "@closed") (.raiseC "ClosedQueueError" (.str "queue closed")) (.seq (.send queItems "push" [.var cmpA]) .self)
/-- `pop`・`shift`・`deq`（`non_block` を `%a` に）: 空でなければ先頭を取り出す。空なら、閉じていれば nil、`non_block` なら
ThreadError、そうでなければほかのスレッドを待つ（意味論の対象外）。 -/
def quePopE : Expr :=
  .ite (.notOp (.send queItems "empty?" [])) (.send queItems "shift" [])
    (.ite (.ivar "@closed") .nil
      (.ite (.var cmpA) (.raiseC "ThreadError" (.str "queue empty")) (outOfModelE "Queue#pop on an empty queue (waits for another thread)")))
def queueMethods : Methods :=
  [{ name := ctorName "Thread::Queue", params := [ctorKey, cmpA], defaults := [enumOptU],
     body := .seq (.assign ctorKey (.send (.var ctorKey) "%alloc" []))
       (.seq (.ivarSet "@closed" (.bool false))
         (.ite (.var enumU) (.seq (.ivarSet "@items" (.arr [])) (.var ctorKey))
           (.ite (.isA (.var cmpA) "Array") (.seq (.ivarSet "@items" (.binop .add (.arr []) (.var cmpA))) (.var ctorKey))
             (outOfModelE "Queue.new with a non-Array")))) },
   queM "push" [cmpA] [] quePushE, queM "<<" [cmpA] [] quePushE, queM "enq" [cmpA] [] quePushE,
   queM "pop" [cmpA] [.bool false] quePopE, queM "shift" [cmpA] [.bool false] quePopE, queM "deq" [cmpA] [.bool false] quePopE,
   queM "size" [] [] (.send queItems "size" []), queM "length" [] [] (.send queItems "size" []),
   queM "empty?" [] [] (.send queItems "empty?" []),
   queM "clear" [] [] (.seq (.send queItems "clear" []) .self),
   queM "close" [] [] (.seq (.ivarSet "@closed" (.bool true)) .self),
   queM "closed?" [] [] (.ivar "@closed"),
   queM "num_waiting" [] [] (.int 0)]

/-! ### catch・throw（docs/decisions/2026-12-18-catch-throw-method.md）

`harness/ast.rb` が、ブロックつきの `catch(tag)` を内部のトップレベルのメソッド `%catch` へのブロックつきの呼び出し、
`throw(tag[, v])` を `%throw` の呼び出しに読み、プログラムの最初の文で、いま動いている catch のタグの配列 `$%catch`（Ruby の
定数の名前にならない隠れた定数）を `[]` で作る。

- `%catch(t) { |x| ... }`: `$%catch` に t を積んでブロックに t を渡す。ブロックの値が catch の値。ブロックから throw の印
  （`.exc "%throw" タグ 値`）が来たら、タグが t なら印の値を catch の値にし、違えば投げ直す。どう抜けても積んだ t を下ろす（ensure）
- `%throw(t, v = nil)`: `$%catch` に t があれば throw の印を投げる。印のクラス `%throw` は Ruby の例外クラスではないので、途中の
  `rescue`（`rescue Exception` も）では捕まらず、`ensure` は動く（CRuby の throw が catch まで戻るのと同じ）。なければ
  UncaughtThrowError（ArgumentError の下。`rescue` で捕まる）

タグは Symbol だけ（CRuby は同一性で比べるので、String などは意味論の対象外）。 -/

def catchStack : Expr := .const "$%catch"

def catchM : MethodDef :=
  { name := "%catch", params := ["%ct"],
    body := .seq (.send catchStack "push" [.var "%ct"])
      (.ensure (.rescue (.yield [.var "%ct"]) [{ classes := ["%throw"], var := some (.var "%ce") }]
          [.send (.var "%ce") "%catch" [.var "%ct"]])
        (.send catchStack "pop" [])) }

def throwM : MethodDef :=
  { name := "%throw", params := ["%tt", "%tv"], defaults := [.nil],
    body := .send .nil "%throw_raise" [.send catchStack "include?" [.var "%tt"], .var "%tt", .var "%tv"] }

/-! ### Method（`method(:name)`。docs/decisions/2026-12-18-catch-throw-method.md）

`harness/ast.rb` が `method(:f)` を、f の引数と同じ引数の lambda（本体は f の呼び出し）とメソッドの名前からクラス Method の
値オブジェクトを作る形 `Method.new(->(x) { f(x) }, :f)` に読む。呼び出し・`to_proc`・`arity`・`parameters` は lambda に任せる
（Method#to_proc は lambda を返し、引数の数の誤りの ArgumentError はメソッドと同じ）。ほかのメソッド（`owner`・`receiver`・
`unbind`・`inspect` など）は意味論の対象外。 -/

def mthM (f : String) (ps : List String) (ds : List Expr) (body : Expr) : MethodDef := enumMethod "Method" f ps ds body

/-- `%r` の要素 `n` 個を lambda に渡して呼ぶ。 -/
def mthCallN (n : Nat) : Expr :=
  .send (.ivar "@proc") "call" ((List.range n).map fun (i : Nat) => Expr.send (.var enumR) "[]" [Expr.int (Int.ofNat i)])

/-- 引数の配列 `%r` の長さが `8 - k` 以下のどれかなら、その数の引数で lambda を呼ぶ（引数は 8 個まで。lambda が引数の数を確かめる）。 -/
def mthCallGo : Nat → Expr
  | 0 => .send .self "%oom:Method#call with more than 8 arguments" []
  | k + 1 => .ite (.binop .eq (.send (.var enumR) "size" []) (.int (8 - k : Nat))) (mthCallN (8 - k)) (mthCallGo k)

/-- 引数の配列 `%r` を lambda に渡して呼ぶ。 -/
def mthCallE : Expr := .ite (.send (.var enumR) "empty?" []) (mthCallN 0) (mthCallGo 8)

def methodObjMethods : Methods :=
  [{ name := ctorName "Method", params := [ctorKey, "%mp", "%mn"],
     body := .seq (.ivarSet "@proc" (.var "%mp")) (.seq (.ivarSet "@name" (.var "%mn")) (.var ctorKey)) },
   { mthM "call" [] [] mthCallE with rest := some enumR },
   { mthM "[]" [] [] mthCallE with rest := some enumR },
   { mthM "===" [] [] mthCallE with rest := some enumR },
   mthM "to_proc" [] [] (.ivar "@proc"),
   mthM "arity" [] [] (.send (.ivar "@proc") "arity" []),
   mthM "parameters" [] [] (.send (.ivar "@proc") "parameters" []),
   mthM "name" [] [] (.ivar "@name")]

/-- 組み込みのクラスの Enumerable の本体の表を、種類ごとに分けたもの。 -/
def builtinChunks : List Methods := [
    builtinEnumMethods "Array",
    builtinEnumMethods "Range",
    builtinEnumMethods "Hash",
    -- Enumerator と、Integer・String の Enumerator を作るメソッド
    enumrMethods,
    enumrPrimMethods,
    -- Kernel#loop
    [loopM false, loopM true],
    -- ArithmeticSequence
    aseqMethods,
    -- String の Range のブロックなしの `step`
    [strStepEnumrM],
    -- Integer の配列を返すメソッドと gcd・lcm
    intArrMethods,
    numCaseEqMethods,
    -- Float の配列を返すメソッドと Integer の rect・polar
    floatArrMethods,
    -- Hash の Enumerable のメソッドの続きと、Hash が自分で定義するブロックつきのメソッド
    hashMoreMethods,
    -- Enumerator の Enumerable のメソッドの続き
    enumrMoreMethods,
    -- Regexp・MatchData
    regexpMethods,
    matchDataMethods,
    encodingMethods,
    classMethods,
    respondToOomMethods,
    -- Set（docs/decisions/2026-12-14-set.md）
    setTable,
    -- Rational・Complex（docs/decisions/2026-12-15-rational-complex.md）
    ratCpxTable,
    -- Time（docs/decisions/2026-12-16-time-utc.md）
    timeMethods,
    -- StringIO（docs/decisions/2026-12-17-stringio.md）
    sioTable,
    -- Mutex・Queue（docs/decisions/2026-12-17-mutex-queue.md）
    mutexMethods,
    queueMethods,
    -- catch・throw と Method（docs/decisions/2026-12-18-catch-throw-method.md）
    [catchM, throwM],
    methodObjMethods ]

/-- 組み込みのクラスの Enumerable の本体の表。 -/
def builtinEnumTable : Methods := builtinChunks.flatten

/-- 表を引く木のリテラル（値は `builtinChunks` の何番目の何番目かを `256 * i + j` にしたもの）。表から作るので、メソッドを足しても
手で直すところはない。 -/
macro "builtin_tree_lit" : term => do
  (KeyTree.build (builtinChunks.zipIdx.flatMap fun (c, i) => c.zipIdx.map fun (m, j) => (strKey m.name, 256 * i + j))).quote

/-- `builtinEnumTable` を名前の鍵で引く木。 -/
def builtinTree : KeyTree := builtin_tree_lit

/-- 鍵 `k` の名前の最初のメソッド。 -/
def findKey (k : Nat) : Option MethodDef :=
  match builtinTree.find? k with
  | some p => match builtinChunks[p / 256]? with
    | some c => c[p % 256]?
    | none => none
  | none => none

/-- 名前 `f` の呼び出し先を組み込みのクラスの Enumerable の本体から探す。`blockName g` の形ならブロックつき（`true`）。
名前の鍵（`strKey`）で探す。文字列で探すのと同じこと: `builtinEnumTarget?_eq`。鍵の下の桁が 38（`&`）なら `blockName g` の形。 -/
def builtinEnumTarget? (f : String) : Option (MethodDef × Bool) :=
  let k := strKey f
  match bif (k % 256).beq 38 then findKey (k / 256) else none with
  | some m => some (m, true)
  | none => (findKey k).map (·, false)

/-- `invokeDefO` の、可変長引数のないメソッドを呼ぶ部分（可変長引数のあるメソッドを `MethodDef.restDef` にしてから呼ぶ）。 -/
def invokeDefN (run : MethodDef → St → Outcome Value) (m : MethodDef) (vs : List Value) (st : St) : Outcome Value :=
  if m.params.length = vs.length then
    match withHomeO m.body.hasProcRet (m.params.zip vs) st (fun s => catchRetO (run m s)) with
    | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
    | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2)
  else if m.optOk vs.length then
    match withHomeO (m.withDefaults vs.length).body.hasProcRet (m.params.zip vs) st
        (fun s => catchRetO (run (m.withDefaults vs.length) s)) with
    | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
    | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2)
  else
    (.error (arityError m vs), st)

/-- メソッド `m` をブロックなしで呼ぶ（`invokeO` がメソッド表で見つけたときと、組み込みの Enumerable の本体）。
本体は `run m` で実行し、呼び出しの後はローカル変数（と`frames`）を元に戻す。引数の数が合わなければ ArgumentError。
既定引数のあるメソッドで省略した引数は、本体の前で既定値の式を評価して代入する（`MethodDef.withDefaults`）。
可変長引数 `*r` のあるメソッド（docs/decisions/2026-12-16-rest-setter.md）は、`params` に入りきらない引数を新しい配列
（ヒープの末尾）にまとめて `r` に入れる。入りきる数なら `r` は既定値の `[]`（`MethodDef.restDef`）。 -/
def invokeDefO (run : MethodDef → St → Outcome Value) (m : MethodDef) (vs : List Value) (st : St) : Outcome Value :=
  match m.rest with
  | none =>
    if m.params.length = vs.length then
      match withHomeO m.body.hasProcRet (m.params.zip vs) st (fun s => catchRetO (run m s)) with
      | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
      | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2)
    else if m.optOk vs.length then
      match withHomeO (m.withDefaults vs.length).body.hasProcRet (m.params.zip vs) st
          (fun s => catchRetO (run (m.withDefaults vs.length) s)) with
      | (.ok v, st2) => (.ok v, { st2 with env := st.env, frames := st.frames })
      | (.error e, st2) => (.error e, excFix (fun s => { s with env := st.env, frames := st.frames }) e st2)
    else
      (.error (arityError m vs), st)
  | some r =>
    if m.params.length ≤ vs.length then
      invokeDefN run (m.restDef r) (vs.take m.params.length ++ [.ref "Array" st.heap.length])
        { st with heap := st.heap ++ [.arr (vs.drop m.params.length)] }
    else invokeDefN run (m.restDef r) vs st

/-- 組み込みのクラスの Enumerable の本体を呼ぶ。ブロックつきなら `invokeBlockO` と同じ。 -/
def invokeBuiltinO (mode : IntMode) (run : MethodDef → St → Outcome Value) (m : MethodDef) (b : Bool) (vs : List Value)
    (st : St) : Outcome Value :=
  if b then invokeBlockO mode [m] run m.name vs st else invokeDefO run m vs st

/-- 識別子（英数字と `_`）。証明の中で `decide` が計算できるよう、文字のリストで書く。 -/
def isIdentChars (cs : List Char) : Bool := !cs.isEmpty && cs.all (fun c => c.isAlphanum || c == '_')

/-- spinelean の Ruby のメソッド名: 小文字か `_` で始まる識別子で、末尾に `?` か `!` を1つ付けてよい。 -/
def isMethodName (s : String) : Bool :=
  let cs := s.toList
  let core := if cs.getLast? = some '?' || cs.getLast? = some '!' then cs.dropLast else cs
  isIdentChars core && (match core.head? with | some c => c.isLower || c == '_' | none => false)

/-- 代入のメソッドの名前 `x=`（`x` は `?`・`!` のつかない、小文字か `_` で始まる識別子。docs/decisions/2026-12-16-rest-setter.md）。 -/
def isSetterName (s : String) : Bool :=
  let cs := s.toList
  cs.getLast? = some '=' && isIdentChars cs.dropLast &&
    (match cs.head? with | some c => c.isLower || c == '_' | none => false)

/-- トップレベルに定義させないメソッド名（docs/decisions/2026-12-04-top-def-names.md）。トップレベルの `def` は Object の
private メソッドになるので、次の名前と重なると、意味論がトップレベルのメソッドをただの関数として扱うのと Ruby の挙動が食い違う。
- Object・Kernel・main がすでに持つ名前（`puts`・`format`・`loop`・`to_s`・`hash`・`is_a?` など。固定した CRuby で調べた
  `harness/core_methods.rb` の `CoreMethods::OBJECT`）。定義の前の呼び出しが Kernel のメソッドになったり、main の `to_s` のように
  別のメソッドが先に見つかったりする
- Ruby が値に暗黙に問い合わせる名前（`reservedMethodNames` と、`to_a`・`to_i`・`each`・`size`・`succ` など）。定義すると組み込みの
  クラスの値の挙動が変わる（`a, b = 5` の `to_ary` など）
- キーワード（レシーバなしでは呼べない）
`harness/ast.rb` の `TOP_RESERVED` と `CoreMethods::OBJECT` を合わせたものと同じ並び（make check の tables-check が照合する）。 -/
def topReservedNames : List String :=
  ["__ENCODING__", "__FILE__", "__LINE__", "__callee__", "__dir__", "__id__", "__method__", "__send__", "abort",
   "alias", "allocate", "and", "at_exit", "autoload", "autoload?", "begin", "binding", "block_given?", "break",
   "call", "caller", "caller_locations", "case", "catch", "class", "clone", "coerce", "def", "define_method",
   "define_singleton_method", "defined?", "dig", "display", "do", "dup", "each", "else", "elsif", "end", "ensure",
   "enum_for", "eql?", "equal?", "eval", "exception", "exec", "exit", "exit!", "extend", "fail", "false", "for",
   "fork", "format", "freeze", "frozen?", "gem", "gem_original_require", "gets", "global_variables", "hash", "if",
   "in", "include", "infinite?", "initialize", "initialize_clone", "initialize_copy", "initialize_dup", "inspect",
   "instance_eval", "instance_exec", "instance_of?", "instance_variable_defined?", "instance_variable_get",
   "instance_variable_set", "instance_variables", "instance_variables_to_inspect", "integer?", "is_a?", "iterator?",
   "itself", "kind_of?", "lambda", "load", "local_variables", "loop", "method", "method_missing", "methods",
   "module", "new", "next", "nil", "nil?", "not", "object_id", "open", "or", "p", "pp", "print", "printf", "private",
   "private_methods", "proc", "protected_methods", "public", "public_method", "public_methods", "public_send",
   "putc", "puts", "raise", "rand", "readline", "readlines", "redo", "remove_instance_variable", "require",
   "require_relative", "rescue", "respond_to?", "respond_to_missing?", "retry", "return", "rewind", "ruby2_keywords",
   "select", "self", "send", "set_trace_func", "singleton_class", "singleton_method", "singleton_method_added",
   "singleton_method_removed", "singleton_method_undefined", "singleton_methods", "size", "sleep", "spawn",
   "sprintf", "srand", "succ", "super", "syscall", "system", "tap", "test", "then", "throw", "to_a", "to_ary",
   "to_c", "to_enum", "to_f", "to_h", "to_hash", "to_i", "to_int", "to_io", "to_open", "to_path", "to_proc", "to_r",
   "to_regexp", "to_s", "to_str", "to_sym", "trace_var", "trap", "true", "undef", "unless", "until", "untrace_var",
   "using", "warn", "when", "while", "yield", "yield_self"]

/-- Struct の `dig` が、選んだメンバーの値に続きの引数を渡すときの内部のメソッドの名前（`objIntrospect`）。 -/
def digOn : String := "%dig"

/-- ユーザーのクラスのオブジェクトに呼んだ、Object が持つメソッドのうち意味論が決めるもの（docs/decisions/2026-12-16-object-introspect.md）。
メソッド表に `C#f` が見つからなかったとき（`invokeO`）に、受け手 `v`（1つ目の引数）が Struct・Data でないユーザーのクラス `C` の
オブジェクトなら見る。`respond_to?`・`__send__`・`send` はクラスに定義できない名前（`reservedMethodNames`）なので、ユーザーの
メソッドと食い違わない。
- `respond_to?(m)`（m は Symbol か String）: メソッド表に `C#m` があれば true（継承・include したメソッドも `C#m` の名前で表にある。
  `private` を書いたプログラムでは `harness/ast.rb` が読まない）。initialize は private なので false。ない名前は、Object が持つ名前
  （`topReservedNames`）・識別子でない名前・Comparable か Enumerable を include したクラスなら意味論の対象外、ほかは false
  （トップレベルの `def` は Object の private メソッドなので false でよい）
- `__send__(m, ...)`・`send(m, ...)`: メソッド表の `C#m` を、受け手と残りの引数で呼ぶ（`v.m(...)` と同じ。呼ぶメソッドと引数を
  `.inr` で返し、`invokeO` が呼ぶ）。表になければ対象外
- 組み込みのクラス（`openableClasses`）の値の `respond_to?`: 開いて足したメソッドがあれば true、なければ `coreMissE`
- `%ivar_defined(x)`（`harness/ast.rb` が `defined?(@x)` を `self.%ivar_defined("@x")` に読む）: インスタンス変数 `x` に代入して
  いれば `"instance-variable"`、なければ nil

- `%dig(...)`（`digOn`。受け手はどの値でもよい）: クラスに `dig` があればそれを呼び、なければ TypeError「C does not have #dig method」
  （`method_missing`・`respond_to?` はクラスに定義できないので、CRuby の `rb_check_funcall` と同じ）

- `%inspect()`（`p` の表示 `showO` が呼ぶ。docs/decisions/2026-12-19-user-inspect.md）: クラスに `inspect` があればそれを呼び、
  なければ既定の表示の印 `inspectDefaultMark`

すぐ決まる結果は `.inl`。 -/
def objIntrospect (ms : Methods) (f : String) (vs : List Value) (st : St) :
    Option (Outcome Value ⊕ (MethodDef × List Value)) :=
  let oom (m : String) : Option (Outcome Value ⊕ (MethodDef × List Value)) := some (.inl (.error (.outOfModel m), st))
  let ret (v : Value) : Option (Outcome Value ⊕ (MethodDef × List Value)) := some (.inl (.ok v, st))
  let symOf : Value → Option String := fun
    | .sym g => some g
    | .str g => some g
    | _ => none
  match vs with
  | [] => none
  | v :: args =>
    -- `v.%dig(...)`（Struct の `dig` が続きを渡す形。CRuby の `rb_obj_dig` の `rb_check_funcall_with_hook`）: クラスに `dig` が
    -- あれば呼び、なければ TypeError
    if f = methodKey v.className digOn then
      match ms.find? (methodKey v.className "dig") with
      | some d => some (.inr (d, v :: args))
      | none => some (.inl (.error (.exc "TypeError" s!"{v.className} does not have #dig method"), st))
    else
    -- 受け手のクラス c と、受け手のインスタンス変数の表（ヒープのオブジェクトは番地から引く）
    let obj : Option (String × Option (List (String × Value))) := match v with
      | .obj c fs => some (c, some fs)
      | .ref c a => some (c, fieldsGet st.heap a)
      | _ => none
    match obj with
    | none =>
      -- 開ける組み込みのクラスの値の `respond_to?`: 開いて足したメソッドか、CRuby の表にあるもの
      if openableClasses.contains v.className ∧ f = methodKey v.className "respond_to?" then
        match args.map symOf with
        | [some h] => if (ms.find? (methodKey v.className h)).isSome then ret (.bool true) else some (.inl (liftE st (coreMissE v "respond_to?" args)))
        | _ => none
      else none
    | some (c, fs) =>
      if !hashObjKeyOk st.heap c then none
      else if f = methodKey c "respond_to?" then
        match args with
        | [m] =>
          match symOf m with
          | none => oom "respond_to? with an argument that is not a Symbol or String"
          | some h =>
            if h.toList.contains '%' then oom "respond_to? of an internal name"
            else if h = "initialize" then ret (.bool false)
            else if (ms.find? (methodKey c h)).isSome then ret (.bool true)
            else if !(isMethodName h) || topReservedNames.contains h ||
                (includedH st.heap c).contains "Comparable" || (includedH st.heap c).contains "Enumerable" then
              oom s!"respond_to?({h}) where Object may have the method"
            else ret (.bool false)
        | _ => none
      else if f = methodKey c "__send__" ∨ f = methodKey c "send" then
        match args with
        | m :: rest =>
          match symOf m with
          | none => oom "__send__ with a name that is not a Symbol or String"
          | some h =>
            if h.toList.contains '%' || h = "initialize" then oom s!"__send__ of {h}"
            else match ms.find? (methodKey c h) with
              | some d => some (.inr (d, v :: rest))
              | none => oom s!"__send__ of {h}, which the class does not define"
        | [] => none
      else if f = methodKey c "%splat" then
        -- 呼び出しの `*xs`（docs/decisions/2026-12-16-rest-setter.md）: `harness/ast.rb` が `o.f(a, *xs)` を `o.%splat(:f, a, xs)`、
        -- `o.__send__(m, *xs)` を `o.%splat(m, xs)` に読む。最後の引数が配列ならその要素を、nil なら何も並べない
        match args with
        | m :: rest@(_ :: _) =>
          let spread : Option (Option (List Value)) := match rest.getLast? with
            | some (.ref "Array" a) => some (arrGetF st.heap a)
            | some .nil => some (some [])
            | _ => none
          match spread with
          | none => oom "*x where x is not an Array or nil"
          | some none => some (.inl (.error danglingError, st))
          | some (some xs) =>
            match symOf m with
            | none => oom "__send__ with a name that is not a Symbol or String"
            | some h =>
              if h.toList.contains '%' || h = "initialize" then oom s!"__send__ of {h}"
              else match ms.find? (methodKey c h) with
                | some d => some (.inr (d, v :: rest.dropLast ++ xs))
                | none => oom s!"__send__ of {h}, which the class does not define"
        | _ => none
      -- `p` の表示（`showO`）が呼ぶ: クラスに `inspect` があればそれを呼び、なければ既定の表示の印 `inspectDefaultMark`
      -- （docs/decisions/2026-12-19-user-inspect.md）
      else if f = methodKey c "%inspect" then
        match args with
        | [] =>
          if !userObjClass st.heap c then none
          else match ms.find? (methodKey c "inspect") with
            | some d => some (.inr (d, [v]))
            | none => ret inspectDefaultMark
        | _ => none
      else if f = methodKey c "%ivar_defined" then
        match args, fs with
        | [.str x], some fs => ret (if fs.any (fun p => p.1 == x) then .str "instance-variable" else .nil)
        | [.str _], none => some (.inl (.error danglingError, st))
        | _, _ => none
      -- クラスの値 `k.f(...)`: メソッド表の `C.f`（クラスの関数）を、受け手なしで呼ぶ（docs/decisions/2026-12-23-class-hooks.md）
      else match classValOf? v with
        | some d => (ms.find? (d ++ "." ++ String.ofList (f.toList.drop 6))).map (fun m => .inr (m, args))
        | none => none

/-- メソッド表 `ms` の中のメソッドを呼ぶ。本体は `run m` で実行し、呼び出しの後はローカル変数（と`frames`）を元に戻す。
引数の数が合わなければ ArgumentError、見つからなければ `missingMethod`。
名前が `blockName g` の形なら、ブロックを渡して `g` を呼ぶ（`invokeBlockO`）。
名前が `procArgName g` の形なら Proc を `&blk` に渡して `g` を呼び（`invokeProcArgO`）、`procCallName` なら Proc を呼ぶ（`invokeProcO`）。 -/
def invokeO (mode : IntMode) (ms : Methods) (run : MethodDef → St → Outcome Value) (f : String) (vs : List Value)
    (st : St) : Outcome Value :=
  match ms.find? f with
  | none =>
    match blockTarget? ms f with
    | some g => invokeBlockO mode ms run g vs st
    | none =>
      match procArgTarget? ms f with
      | some g => invokeProcArgO mode ms run g vs st
      | none =>
        if f = procCallName then invokeProcO mode run vs st
        else
          -- 組み込みのクラスの Enumerable の本体
          match builtinEnumTarget? f with
          | some (m, b) => invokeBuiltinO mode run m b vs st
          | none =>
            -- ユーザーのクラスのオブジェクトの `respond_to?`・`__send__`・`defined?(@x)`（`objIntrospect`）
            match objIntrospect ms f vs st with
            | some (.inl o) => o
            | some (.inr (d, ws)) => invokeDefO run d ws st
            | none => (.error (missingMethod mode f), st)
  | some m => invokeDefO run m vs st

/-- 作りかけの値オブジェクトをヒープに移す内部のメソッド名。 -/
def allocName : String := "%alloc"

/-- `obj.initialize(...)`（Ruby では private なので NoMethodError だが、メッセージの形を決めずに意味論の対象外にする）。 -/
def initPrivate : Error := .outOfModel "calling initialize directly (it is private)"

/-- 配列を作る String のメソッドのうち、`split`・`chars` のほか（docs/decisions/2026-12-12-string-edits.md）。 -/
def strArrNames : List String := ["bytes", "codepoints", "lines", "partition", "rpartition", "scan", "grapheme_clusters",
  -- docs/decisions/2026-12-13-regexp.md: 配列を返す MatchData のメソッド
  "%md_arr",
  -- docs/decisions/2026-12-13-regexp-more.md: ヒープに置くものを作る Regexp・MatchData のメソッド
  "%re_alloc",
  -- docs/decisions/2026-12-15-string-unpack.md
  "unpack",
  -- docs/decisions/2026-12-19-byte-strings.md: 壊れた UTF-8・ASCII-8BIT の文字列（ヒープのバイト列）を作るもの
  "byteslice", "b"]

/-- 行の並び（`each_line`・`lines { }`・`lines(sep)`）。引数なしなら `\n` の後ろ、nil なら全体（空の文字列でも1行）、
空でない String ならその後ろで分ける（`StrBlockOps.lean` の `charsLinesSep`）。空の String（段落ごとに分ける）とほかの引数は
意味論の対象外（`none`）。文字の並びで分けるので、ASCII でない文字を含んでもよい（UTF-8 では、バイトの並びで探しても
文字の境目でしか当たらない。docs/decisions/2026-12-17-utf8-mutable.md）。 -/
def strLinesArg (s : String) : List Value → Option (List String)
  | [] => some ((charsLines s.toList).map String.ofList)
  | [.nil] => some [s]
  | [.str t] =>
    if !t.isEmpty then some ((charsLinesSep t.toList s.toList).map String.ofList) else none
  | _ => none

/-- 書記素の並び（ASCII では `\r\n` だけが2文字で1つ。ASCII でない文字を含めば `UnicodeNormOps.lean` の `ucGraphemes`）。 -/
def strGraphemes (s : String) : List String :=
  (if isAscii s then asciiGraphemes s.toList else ucGraphemes s.toList).map String.ofList

/-- `strNewElems` のうち、ASCII の文字列だけのもの（正規表現）。 -/
def strNewElemsAscii (s : String) (f : String) (vs : List Value) : Option (List String) :=
  let cs := s.toList
  let strs (ls : List (List Char)) : List String := ls.map String.ofList
  match f, vs with
  -- docs/decisions/2026-12-13-regexp-more.md: 正規表現の `partition`・`rpartition`（`rpartition` は後ろから探す）と、
  -- limit つきの `split`（String の区切りは `Regexp.escape` した正規表現と同じ。`" "` は空白で分けるので除く）
  | "partition", [.obj "Regexp" fs] =>
    (reProgOf? (.obj "Regexp" fs)).bind (fun p => (p.exec cs 0).map (fun r => match r with
      | some caps => let (b, e) := capWhole caps; strs [cs.take b, (cs.drop b).take (e - b), cs.drop e]
      | none => [s, "", ""]))
  | "rpartition", [.obj "Regexp" fs] =>
    (reProgOf? (.obj "Regexp" fs)).bind (fun p => (p.execBack cs cs.length).map (fun r => match r with
      | some caps => let (b, e) := capWhole caps; strs [cs.take b, (cs.drop b).take (e - b), cs.drop e]
      | none => ["", "", s]))
  | "split", [.obj "Regexp" fs, .int l] =>
    (reProgOf? (.obj "Regexp" fs)).bind (fun p => (reSplitN p cs l).map strs)
  | "split", [.str t, .int l] =>
    if t = " " then none
    else ((rePatOf? (.str t)).bind reProgOf?).bind (fun p => (reSplitN p cs l).map strs)
  | _, _ => none

/-- 文字列を並べた配列を作る `lines`・`partition(t)`・`rpartition(t)`・`scan(t)`（t は文字列）の要素。文字の並びで探すので、
ASCII でない文字を含んでもよい（docs/decisions/2026-12-17-utf8-mutable.md）。正規表現は ASCII の文字列だけ。 -/
def strNewElems (s : String) (f : String) (vs : List Value) : Option (List String) :=
  let cs := s.toList
  let strs (ls : List (List Char)) : List String := ls.map String.ofList
  match f, vs with
  | "lines", [] => some (strs (charsLines cs))
  -- docs/decisions/2026-12-12-string-blocks.md: `lines(sep)`・`lines(nil)`
  | "lines", vs => strLinesArg s vs
  | "partition", [.str t] =>
    some (match charsIndex cs t.toList 0 with
      | some i => strs [cs.take i, t.toList, cs.drop (i + t.length)]
      | none => [s, "", ""])
  | "rpartition", [.str t] =>
    some (match charsRindex cs t.toList cs.length with
      | some i => strs [cs.take i, t.toList, cs.drop (i + t.length)]
      | none => ["", "", s])
  | "scan", [.str t] => some (strs (charsScan t.toList cs))
  -- docs/decisions/2026-12-13-string-misc.md: 書記素
  | "grapheme_clusters", [] => some (strGraphemes s)
  | f, vs => if !isAscii s then none else strNewElemsAscii s f vs

/-- `s.scan(re)`: 組がなければ当たった文字列の配列、組があれば組の文字列（当たっていなければ nil）の配列の配列
（CRuby の `rb_str_scan`・`scan_once`）。 -/
def reScanO (s : String) (re : Value) (st : St) : Outcome Value :=
  match reProgOf? re, (if isAscii s then some s.toList else none) with
  | some p, some cs =>
    match reAll p cs with
    | some all =>
      if p.ng = 0 then allocO "Array" (.arr (all.map (fun caps => mdGroup s caps 0))) st
      else allocRowsO (all.map (fun caps => (List.range p.ng).map (fun g => mdGroup s caps (g + 1)))) st
    | none => (.error (reOom "scan" 1), st)
  | _, _ => (.error (reOom "scan" 1), st)

/-- `s.gsub(pat, hash)`・`s.sub(pat, hash)`（pat は正規表現か String）: 当たったところを、当たった文字列をキーにした
Hash の値（なければ既定値）の `to_s` に置き換える（CRuby の `str_gsub` の Hash の場合）。当たらなければ none。
docs/decisions/2026-12-13-regexp-more.md -/
def reHashSub (h : Heap) (a : Nat) (all : Bool) (s : String) (pat : Value) : Except Error (Option String) :=
  let oom : Error := .outOfModel s!"String#{if all then "gsub" else "sub"} with a Hash and these arguments"
  match hashGetF h a, (rePatOf? pat).bind reProgOf? with
  | some (es, d, _), some p =>
    if !isAscii s then .error oom
    else match reHits p all s.toList with
      | none => .error oom
      | some [] => .ok none
      | some ms =>
        let val (caps : ReCaps) : Value := (hashLookup es (.str (String.ofList ((capStr s.toList caps 0).getD [])))).getD d
        match ms.mapM (fun caps => let v := val caps; if v.isObj then objToS? h v else some v.toS) with
        | some ts => .ok (some (String.ofList (reGsubPieces s.toList 0 (ms.zip (ts.map String.toList)))))
        | none => .error oom
  | none, _ => .error danglingError
  | _, none => .error oom

/-- Hash で置き換える `sub`・`gsub` の呼び出しか（`strSendO` が `strAllocO` に渡す）。 -/
def reHashArgs (f : String) (vs : List Value) : Bool :=
  (f == "sub" || f == "gsub") && (match vs with
    | [_, .ref "Hash" _] => true
    | _ => false)

attribute [simp] reHashArgs

/-- Regexp・MatchData のメソッドのうち、ヒープに置くものを作るもの（`"".%re_alloc("名前", self, …)`。
docs/decisions/2026-12-13-regexp-more.md）: Regexp の `names`・`named_captures`、MatchData の `named_captures` と `m[i]`・`m[i, len]`。 -/
def reAllocO (g : String) (v : Value) (args : List Value) (st : St) : Outcome Value :=
  let oom : Outcome Value := (.error (.outOfModel s!"Regexp or MatchData method {g} with {args.length} argument(s)"), st)
  match g, args with
  | "rx_names", [] => if (regexpOf? v).isSome then allocO "Array" (.arr ((reNamesOf v).map .str)) st else oom
  -- `{"名前" => [番号]}`（名前は重ならない）
  | "rx_named_captures", [] =>
    if (regexpOf? v).isNone then oom
    else
      let ns := (reNamesOf v).zipIdx
      let n := st.heap.length
      allocO "Hash" (.hash (ns.map (fun (nm, i) => (.str nm, .ref "Array" (n + i)))) .nil 0)
        { st with heap := st.heap ++ ns.map (fun (_, i) => .arr [.int (i + 1)]) }
  | "md_named_captures", [] =>
    match mdOf? v with
    | some (re, s, caps) =>
      allocO "Hash" (.hash ((reNamesOf re).zipIdx.map (fun (nm, i) => (.str nm, mdGroup s caps (i + 1)))) .nil 0) st
    | none => oom
  -- `m[i]`（`mdSend`）と `m[i, len]`（`to_a` の部分。CRuby の `match_ary_subseq`）
  | "md_aref", [i, l] =>
    if l = reNoArg then liftE st (mdSend "[]" v [i])
    else match mdOf? v, i, l with
      | some (_, s, caps), .int i, .int l => arySubseqO ((List.range caps.length).map (mdGroup s caps)) i l st
      | _, _, _ => oom
  | _, _ => oom

/-- 配列を作る String のメソッド: `split`・`split(sep)`（sep は String）・`chars` と `strArrNames`。 -/
def strAllocO (s : String) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match f, vs with
  | "split", [] => allocO "Array" (.arr ((strSplit s none).map .str)) st
  | "split", [.str t] => allocO "Array" (.arr ((strSplit s (some t)).map .str)) st
  | "chars", [] => allocO "Array" (.arr ((strChars s).map .str)) st
  -- docs/decisions/2026-12-13-regexp.md: 正規表現の `scan`・`split` と、配列を返す MatchData のメソッド
  | "scan", [.obj "Regexp" fs] => reScanO s (.obj "Regexp" fs) st
  | "split", [.obj "Regexp" fs] =>
    match reProgOf? (.obj "Regexp" fs) with
    | some p =>
      match (if isAscii s then reSplit p s.toList else none) with
      | some ts => allocO "Array" (.arr (ts.map (fun t => .str (String.ofList t)))) st
      | none => (.error (reOom "split" 1), st)
    | none => (.error (reOom "split" 1), st)
  | "%md_arr", .str g :: md :: args =>
    match mdArrElems g md args with
    | .ok xs => allocO "Array" (.arr xs) st
    | .error e => (.error e, st)
  | "%re_alloc", .str g :: v :: args => reAllocO g v args st
  -- docs/decisions/2026-12-13-regexp-more.md: Hash で置き換える `sub`・`gsub`（Hash を読むのでここに置く）
  | "sub", [pat, .ref "Hash" h] | "gsub", [pat, .ref "Hash" h] =>
    liftE st ((reHashSub st.heap h (f = "gsub") s pat).map (fun r => .str (r.getD s)))
  | "unpack", [.str t] =>
    match strUnpackE s t with
    | .ok xs => allocO "Array" (.arr xs) st
    | .error e => (.error e, st)
  -- `s.dup`・`String.new(s)`・`+"..."` は同じ中身の新しい書き換えできる String（docs/decisions/2026-12-07-mutable-string.md）
  | "dup", [] | "%str_new", [] => allocO "String" (.strBuf s) st
  -- docs/decisions/2026-12-12-string-edits.md: `bytes` は UTF-8 のバイト、`codepoints` は文字の番号
  -- （docs/decisions/2026-12-17-utf8-mutable.md）
  | "bytes", [] => allocO "Array" (.arr (strByteVals s)) st
  | "codepoints", [] => allocO "Array" (.arr (s.toList.map (fun c => .int c.toNat))) st
  -- docs/decisions/2026-12-19-byte-strings.md: `byteslice` はバイトで切る。切ったバイトが正しい UTF-8 なら `.str`、文字の途中で
  -- 切れば壊れた UTF-8 のバイト列の String（`mkBytesO`）
  | "byteslice", [.int i] =>
    match bytesSlice1 (strBytes s) i with
    | some r => mkBytesO .utf8 r st
    | none => (.ok .nil, st)
  | "byteslice", [.int i, .int l] =>
    match bytesSlice2 (strBytes s) i l with
    | some r => mkBytesO .utf8 r st
    | none => (.ok .nil, st)
  -- `b` は同じバイトの ASCII-8BIT の新しい String
  | "b", [] => allocO "String" (.byteStr .binary (strBytes s)) st
  | f, vs =>
    match strNewElems s f vs with
    | some ts => allocO "Array" (.arr (ts.map .str)) st
    | none => (.error (.outOfModel s!"String#{f} with {vs.length} argument(s) is not in the semantics"), st)

/-! ## 書き換えできる String（docs/decisions/2026-12-07-mutable-string.md）

ヒープに置いた文字列 `.strBuf s` を `.ref "String" a` で指す。`String.new`・`String.new(s)`・`s.dup`・リテラルに書いた `+"..."` が作り、
`<<`・`concat`・`prepend`・`replace`・`clear` が書き換える。ほかのメソッドは、いまの中身を `.str` にして（引数も）組み込みのメソッドを呼ぶ。
書き換えのない値 `.str`（リテラルや計算の結果）を書き換えるメソッドは意味論の対象外（リテラルは Spinel では凍結していて FrozenError、
CRuby では書き換えられる。計算の結果の文字列は書き換えられるが、意味論はその同一性を持たない）。 -/

/-- 書き換えできる String だけが持つ（ヒープを書き換える・新しく置く）メソッドの名前。 -/
def strOwnNames : List String := ["<<", "concat", "prepend", "replace", "clear", "insert", "upcase!", "downcase!",
  -- docs/decisions/2026-12-12-string-edits.md
  "strip!", "lstrip!", "rstrip!", "chomp!", "chop!", "capitalize!", "swapcase!", "squeeze!", "delete_prefix!",
  "delete_suffix!", "delete!", "tr!", "tr_s!", "sub!", "gsub!", "reverse!", "succ!", "next!", "slice!",
  -- docs/decisions/2026-12-13-string-misc.md
  "[]=", "append_as_bytes", "encode!", "scrub!",
  -- docs/decisions/2026-12-24-byte-literals.md
  "setbyte", "%utf8",
  -- docs/decisions/2026-12-19-byte-strings.md
  "force_encoding",
  -- docs/decisions/2026-12-22-unicode-normalize.md
  "unicode_normalize!",
  -- docs/decisions/2026-12-22-string-block-more.md（書き換えないが、書き換えできる String かを答える）
  "%mut"]

/-- `s << x`・`s.concat(x, ...)` の引数1つが足す文字列: String はそのまま、0〜127 の Integer はその番号の1文字（CRuby の `rb_str_concat`）。
128 以上の Integer は ASCII でない文字か RangeError なので、ほかの値は TypeError なので、意味論の対象外。 -/
def strPiece : Value → Except Error String
  | .str t => .ok t
  | .int n =>
    if 0 ≤ n ∧ n < 128 then .ok (String.singleton (Char.ofNat n.toNat))
    else .error (.outOfModel "String#<< of an Integer outside 0..127 (a non-ASCII character or RangeError)")
  | v => .error (.outOfModel s!"String#<< of a {v.className} (TypeError)")

/-- 引数を順に `strPiece` にしてつないだもの。 -/
def strPieces : List Value → Except Error String
  | [] => .ok ""
  | w :: ws => match strPiece w, strPieces ws with
    | .ok t, .ok u => .ok (t ++ u)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- 引数がどれも String なら、つないだもの（`prepend`。Integer は受け付けない）。 -/
def strArgs : List Value → Option String
  | [] => some ""
  | .str t :: ws => (strArgs ws).map (t ++ ·)
  | _ :: _ => none

/-- 番地 `a` の書き換えできる String の中身を `t` にして、自分（`.ref "String" a`）を返す。 -/
def strSetO (a : Nat) (t : String) (st : St) : Outcome Value :=
  (.ok (.ref "String" a), st.setHeap a (.strBuf t))

/-- `String#insert(i, t)` が t を入れる位置（文字の数え方）。長さ `n` の文字列で、0 ≤ i ≤ n なら i、-(n+1) ≤ i < 0 なら n + 1 + i。
ほかは IndexError。 -/
def strInsertPos (n : Nat) (i : Int) : Option Nat :=
  if 0 ≤ i ∧ i ≤ n then some i.toNat
  else if -(n + 1 : Int) ≤ i ∧ i < 0 then some (n + 1 + i).toNat
  else none

/-- `upcase!`・`downcase!`: 中身の各文字を `g` で写す（ASCII でない文字を含むときは Unicode の写し `u`）。
変わらなければ書き換えずに nil、変われば自分を返す。 -/
def strCaseO (a : Nat) (s : String) (g : Char → Char) (u : Char → List Char) (st : St) : Outcome Value :=
  let t := if isAscii s then String.ofList (s.toList.map g) else String.ofList (s.toList.flatMap u)
  if t = s then (.ok .nil, st) else strSetO a t st

/-- `g!`: 中身に `g`（`strSendMore`）を呼んだ結果に書き換える。結果が元と同じなら書き換えずに nil、違えば自分を返す
（docs/decisions/2026-12-12-string-edits.md）。 -/
def strBangO (a : Nat) (s : String) (g : String) (ws : List Value) (st : St) : Outcome Value :=
  match strSendMore s g ws with
  | .ok (.str t) => if t = s then (.ok .nil, st) else strSetO a t st
  | .ok v => (.ok v, st)
  | .error e => (.error e, st)

/-- `tr!`・`tr_s!`: src の集合に入る文字が1つでもあれば（写して同じ文字になっても）書き換えて自分、なければ nil。
repl が空なら `delete!` と同じ（変わらなければ nil）。 -/
def strTrBangO (a : Nat) (s : String) (g : String) (ws : List Value) (st : St) : Outcome Value :=
  match ws with
  | [.str x, .str y] =>
    if y.isEmpty then strBangO a s "delete" [.str x] st
    else match strSendMore s g ws with
      | .ok (.str t) =>
        let hit := match parseSel x.toList with
          | .ok (neg, sx) => s.toList.any (fun c => (trMap neg sx [' '] c).isSome)
          | .error _ => false
        if hit then strSetO a t st else (.ok .nil, st)
      | .ok v => (.ok v, st)
      | .error e => (.error e, st)
  | ws => strBangO a s g ws st

/-- `slice!(t)`・`slice!(i)`: 取り出した部分を中身から除いて、取り出した部分を返す（なければ書き換えずに nil）。 -/
def strSliceBangO (a : Nat) (s : String) (ws : List Value) (st : St) : Outcome Value :=
  let cs := s.toList
  -- 位置 `i` から `l` 文字（`slice!(i, l)` と Range の引数）
  let part (i l : Int) : Outcome Value :=
    match charsSlice2 cs i l with
    | some r =>
      let j : Nat := (if i < 0 then i + cs.length else i).toNat
      (.ok (.str (String.ofList r)), st.setHeap a (.strBuf (String.ofList (cs.take j ++ cs.drop (j + r.length)))))
    | none => (.ok .nil, st)
  match ws with
  | [.str t] =>
    match charsIndex cs t.toList 0 with
      | some i => (.ok (.str t), st.setHeap a (.strBuf (String.ofList (cs.take i ++ cs.drop (i + t.length)))))
      | none => (.ok .nil, st)
  | [.int i] =>
    match strIndex s i with
    | .str c =>
      let j : Nat := (if i < 0 then i + cs.length else i).toNat
      (.ok (.str c), st.setHeap a (.strBuf (String.ofList (cs.take j ++ cs.drop (j + 1)))))
    | v => (.ok v, st)
  | [.int i, .int l] => part i l
  | [w] =>
    match idxRange? w with
    | some (.ok r) => match strRangeSpan cs.length r with
      | some (b, l) => part b l
      | none => (.ok .nil, st)
    | some (.error e) => (.error e, st)
    | none => (.error (.outOfModel s!"String#slice! with an argument of class {w.className} is not in the semantics"), st)
  | ws => (.error (.outOfModel s!"String#slice! with {ws.length} argument(s) of these classes is not in the semantics"), st)

/-- `s[i] = t`・`s[i, len] = t`・`s[r] = t`（r は Integer の Range）・`s[u] = t`（u は String）の後の中身（CRuby 4.0.4 の
`rb_str_aset`・`rb_str_aset_m`。`StrMiscOps.lean` の `strUpdate`・`rangeBegLen`）。u が現れなければ IndexError。t が String でない
とき（TypeError か `to_str`）と、正規表現・Float の添字は意味論の対象外。 -/
def strAsetE (s : String) (ws : List Value) : Except Error String :=
  let cs := s.toList
  let upd (b l : Int) (t : String) : Except Error String :=
    match strUpdate cs b l t.toList with
    | .ok r => .ok (String.ofList r)
    | .error (c, m) => .error (.exc c m)
  let oom : Except Error String :=
    .error (.outOfModel s!"String#[]= with {ws.length} argument(s) of these classes is not in the semantics")
  -- 正規表現の組 g が当たったところを置き換える（CRuby の `rb_str_subpat_set`）
  let asetRe (re : Value) (g : Int) (v : Value) : Except Error String := do
    match mdOf? (← reMatchV re s 0) with
    | none => .error (.exc "IndexError" "regexp not matched")
    | some (_, _, caps) =>
      let k := if g < 0 then g + caps.length else g
      if caps.length ≤ k ∨ k < 0 ∨ (g < 0 ∧ k = 0) then .error (.exc "IndexError" s!"index {g} out of regexp")
      else match capAt caps k.toNat with
        | none => .error (.exc "IndexError" s!"regexp group {g} not matched")
        | some (b, e) => upd b (e - b : Nat) (← strArgE v)
  let rng (a b : Option Int) (x : Bool) (t : String) (ws : List Value) : Except Error String :=
    match rangeBegLen cs.length a b x with
    | .ok (b, l) => upd b l t
    | .error (c, m) => .error (.exc c s!"{(ws.headD .nil).toS} {m}")
  match ws with
  | [.int i, .str t] => upd i 1 t
  | [.int i, .int l, .str t] => upd i l t
  | [.range a b x, .str t] => rng (some a) (some b) x t ws
  | [.frange (.int a) .nil x, .str t] => rng (some a) none x t ws
  | [.frange .nil (.int b) x, .str t] => rng none (some b) x t ws
  | [.str u, .str t] =>
    match charsIndex cs u.toList 0 with
    | some i => upd i u.length t
    | none => .error (.exc "IndexError" "string not matched")
  | [w, v] =>
    match regexpOf? w with
    | some _ => asetRe w 0 v
    | none =>
      match idxRange? w with
      | some r => do
        let (a, b, x) ← r
        match rangeBegLen cs.length a b x with
        | .ok (b, l) => upd b l (← strArgE v)
        | .error (c, m) => .error (.exc c (s!"{w.toS} {m}"))
      | none =>
        match w with
        | .str u => if (charsIndex cs u.toList 0).isNone then .error (.exc "IndexError" "string not matched") else do let _ ← strArgE v; oom
        | .ref "String" _ => oom
        | w => do let i ← numToLongE w; upd i 1 (← strArgE v)
  | [w, k, v] =>
    match regexpOf? w, k with
    | some _, .int g => asetRe w g v
    | some _, _ => oom
    | none, _ => do let i ← numToLongE w; let l ← numToLongE k; upd i l (← strArgE v)
  | _ => oom

/-- `append_as_bytes` の引数をつないだもの: String はそのまま（意味論の String はどれも UTF-8 なのでバイトを足しても同じ）、
Integer は下位の8ビット（`n mod 256`）が 128 未満ならその1文字。128 以上は正しくない UTF-8 になるので、ほかの値は TypeError なので、
意味論の対象外。 -/
def strBytesPieces : List Value → Except Error String
  | [] => .ok ""
  | w :: ws =>
    let p : Except Error String := match w with
      | .str t => .ok t
      | .int n => if n % 256 < 128 then .ok (String.singleton (Char.ofNat (n % 256).toNat))
        else .error (.outOfModel "String#append_as_bytes of a byte above 127 (an invalid UTF-8 string)")
      | v => .error (.outOfModel s!"String#append_as_bytes of a {v.className}")
    match p, strBytesPieces ws with
    | .ok t, .ok u => .ok (t ++ u)
    | .error e, _ => .error e
    | _, .error e => .error e

/-- `append_as_bytes` の引数のバイトの並び（String はそのバイト、Integer は下位の8ビット）。ほかの値があれば `none`。 -/
def strBytesRaw : List Value → Option (List Nat)
  | [] => some []
  | .str t :: ws => (strBytesRaw ws).map (strBytes t ++ ·)
  | .int n :: ws => (strBytesRaw ws).map ((n % 256).toNat :: ·)
  | _ => none

/-- `append_as_bytes` が足す文字列: `strBytesPieces` のほか、128 以上のバイトも、引数をつないだものが正しい UTF-8 ならその文字列
（足す前の中身も正しい UTF-8 なので、足した後も正しい。docs/decisions/2026-12-22-stringio-close-sides.md）。 -/
def strBytesJoin (ws : List Value) : Except Error String :=
  match strBytesPieces ws with
  | .ok t => .ok t
  | .error e => match (strBytesRaw ws).bind bytesUtf8? with
    | some t => .ok t
    | none => .error e

/-- つなぐ引数 `w` を、エンコーディング `e` の文字列 `bs` の後ろに足す（`<<`・`concat`）。Integer は、ASCII-8BIT ならそのバイト、UTF-8 なら
その番号の文字。ASCII だけの UTF-8 の文字列に 128 以上の Integer を足すのは、もとが US-ASCII か `String.new` のときと区別できないので
意味論の対象外（`none`。もとが UTF-8 だと分かっていれば `u`）。 -/
def byteCat? (u : Bool) (h : Heap) (e : StrEnc) (bs : List Nat) (w : Value) : Option (Except Error (StrEnc × List Nat)) :=
  match w with
  | .int n =>
    match e with
    | .binary =>
      if 0 ≤ n ∧ n < 256 then some (.ok (.binary, bs ++ [n.toNat]))
      else if -(2 ^ 31) ≤ n ∧ n < 2 ^ 31 then some (.error (.exc "RangeError" s!"{n} out of char range"))
      else none
    | .utf8 =>
      if 0 ≤ n ∧ n < 128 then some (.ok (.utf8, bs ++ [n.toNat]))
      else if (u ∨ bytesAscii bs = false) ∧ ((128 ≤ n ∧ n < 0xD800) ∨ (0xE000 ≤ n ∧ n < 0x110000)) then
        some (.ok (.utf8, bs ++ strBytes (String.singleton (Char.ofNat n.toNat))))
      else none
  | w =>
    match strView? h w with
    | some (f, cs) => some (match encJoin e bs f cs with
      | some g => .ok (g, bs ++ cs)
      | none => .error (.exc "Encoding::CompatibilityError" (encClashMsg e f)))
    | none => none

/-- `byteCat?` を引数の並びに順に使う。 -/
def byteCats? (u : Bool) (h : Heap) (e : StrEnc) (bs : List Nat) : List Value → Option (Except Error (StrEnc × List Nat))
  | [] => some (.ok (e, bs))
  | w :: ws =>
    match byteCat? u h e bs w with
    | some (.ok (f, cs)) => byteCats? u h f cs ws
    | r => r

/-- `append_as_bytes` の引数のバイト（バイト列の String も）。 -/
def byteRaws? (h : Heap) : List Value → Option (List Nat)
  | [] => some []
  | .int n :: ws => (byteRaws? h ws).map ((n % 256).toNat :: ·)
  | w :: ws => match strView? h w, byteRaws? h ws with
    | some (_, bs), some r => some (bs ++ r)
    | _, _ => none

/-- 番地 `a` の String を、エンコーディング `e` のバイト `bs` に書き換えて自分を返す。 -/
def byteSetO (a : Nat) (e : StrEnc) (bs : List Nat) (st : St) : Outcome Value :=
  let o := match e, bytesUtf8? bs with
    | .utf8, some t => HeapObj.strBuf t
    | _, _ => .byteStr e bs
  (.ok (.ref "String" a), st.setHeap a o)

/-- バイト列の String がかかわる書き換え（docs/decisions/2026-12-24-byte-literals.md）。`e`・`bs` は番地 `a` の String のいまの中身。
決まらなければ `err`。ASCII だけの UTF-8 の文字列は、もとが US-ASCII か `String.new` かもしれないので、`append_as_bytes`・`setbyte` で
128 以上のバイトを入れるのは意味論の対象外（`u` なら、もとが UTF-8 だと分かっている）。 -/
def byteMutO (u : Bool) (a : Nat) (e : StrEnc) (bs : List Nat) (f : String) (ws : List Value) (err : Error) (st : St) : Outcome Value :=
  let oom : Outcome Value := (.error err, st)
  let known (cs : List Nat) : Bool := u || e == .binary || !bytesAscii bs || bytesAscii cs
  -- `x.%utf8("<<", ...)`（`strOwnO`）
  let (f, ws) := match f, ws with
    | "%utf8", .str g :: ws => (g, ws)
    | _, _ => (f, ws)
  match f, ws with
  | "<<", [_] | "concat", _ =>
    match byteCats? u st.heap e bs ws with
    | some (.ok (g, cs)) => byteSetO a g cs st
    | some (.error x) => (.error x, st)
    | none => oom
  | "append_as_bytes", ws =>
    match byteRaws? st.heap ws with
    | some cs => if known cs then byteSetO a e (bs ++ cs) st else oom
    | none => oom
  | "setbyte", [.int i, .int b] =>
    let j : Int := if i < 0 then i + bs.length else i
    let c := (b % 256).toNat
    if j < 0 ∨ bs.length ≤ j then (.error (.exc "IndexError" s!"index {i} out of string"), st)
    else if known [c] then (.ok (.int b), (byteSetO a e (bs.set j.toNat c) st).2)
    else oom
  | "replace", [w] =>
    match strView? st.heap w with
    -- ASCII だけの UTF-8 の文字列に置き換えると、エンコーディングもその文字列のものになる
    | some (g, cs) => byteSetO a g cs st
    | none => oom
  | "clear", [] => byteSetO a e [] st
  | "prepend", [w] =>
    match strView? st.heap w with
    | some (g, cs) => match encJoin e bs g cs with
      | some r => byteSetO a r (cs ++ bs) st
      | none => (.error (.exc "Encoding::CompatibilityError" (encClashMsg e g)), st)
    | none => oom
  | "scrub!", [] | "scrub!", [.str _] =>
    match e with
    | .binary => (.ok (.ref "String" a), st)
    | .utf8 =>
      let rep := match ws with
        | [.str r] => strBytes r
        | _ => [0xEF, 0xBF, 0xBD]
      byteSetO a .utf8 (scrubBytes rep bs) st
  | _, _ => oom

/-- 書き換えできる String（番地 `a`、中身 `s`）を書き換えるメソッド（`strOwnNames`）。読む前の引数 `raw` は `[]=` の値に使う。引数 `ws` は中身を読んである
（`concat(s, s)` は書き換える前の中身を足す。CRuby と同じ）。書き換えのない値 `.str` への呼び出しは `evalSend` が対象外にする。 -/
def strOwnO (a : Nat) (s : String) (f : String) (raw ws : List Value) (st : St) : Outcome Value :=
  match f, ws with
  -- バイト列の String を足すと、バイト列の String になることがある（`byteMutO`）
  | "<<", [w] => match strPiece w with
    | .ok t => strSetO a (s ++ t) st
    | .error e => byteMutO false a .utf8 (strBytes s) f [w] e st
  | "concat", ws => match strPieces ws with
    | .ok t => strSetO a (s ++ t) st
    | .error e => byteMutO false a .utf8 (strBytes s) f ws e st
  | "prepend", ws => match strArgs ws with
    | some t => strSetO a (t ++ s) st
    | none => byteMutO false a .utf8 (strBytes s) f ws (.outOfModel "String#prepend of a value that is not a String (TypeError)") st
  | "replace", [.str t] => strSetO a t st
  | "replace", [.ref "String" b] =>
    byteMutO false a .utf8 (strBytes s) f [.ref "String" b] (.outOfModel "String#replace with this String") st
  -- docs/decisions/2026-12-24-byte-literals.md: 作り方から UTF-8 だと言える String（`harness/string_encoding.rb`）の
  -- `<<`・`append_as_bytes`・`setbyte` を読んだ形
  | "%utf8", .str g :: ws => byteMutO true a .utf8 (strBytes s) g ws (.outOfModel s!"String#{g} with these arguments") st
  | "setbyte", ws => byteMutO false a .utf8 (strBytes s) f ws (.outOfModel "String#setbyte that makes an ASCII-only String non-ASCII") st
  | "clear", [] => strSetO a "" st
  -- `insert(i, t)`: i 文字目の前に t を入れる。負の i は末尾から数えて、その文字の後ろに入れる（-1 は末尾）
  | "insert", [.int i, .str t] => match strInsertPos s.length i with
    | some k => strSetO a (String.ofList (s.toList.take k ++ t.toList ++ s.toList.drop k)) st
    | none => (.error (.outOfModel "String#insert with an index out of the string (IndexError)"), st)
  -- `upcase!`・`downcase!`: 変わらなければ nil を返す
  | "upcase!", [] => strCaseO a s Char.toUpper ucUpper st
  | "downcase!", [] => strCaseO a s Char.toLower ucLower st
  -- docs/decisions/2026-12-12-string-edits.md: 変わらなければ nil を返すもの
  | "strip!", ws => strBangO a s "strip" ws st
  | "lstrip!", ws => strBangO a s "lstrip" ws st
  | "rstrip!", ws => strBangO a s "rstrip" ws st
  | "chomp!", ws => strBangO a s "chomp" ws st
  | "chop!", ws => strBangO a s "chop" ws st
  | "capitalize!", ws => strBangO a s "capitalize" ws st
  | "swapcase!", ws => strBangO a s "swapcase" ws st
  | "squeeze!", ws => strBangO a s "squeeze" ws st
  | "delete_prefix!", ws => strBangO a s "delete_prefix" ws st
  | "delete_suffix!", ws => strBangO a s "delete_suffix" ws st
  | "delete!", ws => strBangO a s "delete" ws st
  -- `tr!`・`tr_s!` は src の集合に入る文字があれば、同じ中身になっても自分を返す
  | "tr!", ws => strTrBangO a s "tr" ws st
  | "tr_s!", ws => strTrBangO a s "tr_s" ws st
  -- `sub!`・`gsub!` は t が見つからなければ nil（置き換えて同じ中身になっても自分を返す）
  -- docs/decisions/2026-12-13-regexp-more.md: Hash で置き換える `sub!`・`gsub!`（当たらなければ nil）
  | "sub!", [pat, .ref "Hash" h] | "gsub!", [pat, .ref "Hash" h] =>
    match reHashSub st.heap h (f = "gsub!") s pat with
    | .ok (some u) => strSetO a u st
    | .ok none => (.ok .nil, st)
    | .error e => (.error e, st)
  -- docs/decisions/2026-12-13-regexp.md: 正規表現の `sub!`・`gsub!`（当たらなければ nil）
  | "sub!", [.obj "Regexp" fs, .str r] | "gsub!", [.obj "Regexp" fs, .str r] =>
    match reMatchV (.obj "Regexp" fs) s 0 with
    | .ok .nil => (.ok .nil, st)
    | .ok _ => match reStrSend s (if f = "sub!" then "sub" else "gsub") [.obj "Regexp" fs, .str r] with
      | .ok (.str u) => strSetO a u st
      | .ok v => (.ok v, st)
      | .error e => (.error e, st)
    | .error e => (.error e, st)
  | "sub!", [.str t, .str r] | "gsub!", [.str t, .str r] =>
    if charsHas t.toList s.toList = false then (.ok .nil, st)
    else match strSendMore s (if f = "sub!" then "sub" else "gsub") [.str t, .str r] with
      | .ok (.str u) => strSetO a u st
      | .ok v => (.ok v, st)
      | .error e => (.error e, st)
  -- `reverse!`・`succ!`・`next!` はいつも自分を返す
  | "reverse!", [] => strSetO a (String.ofList s.toList.reverse) st
  | "succ!", [] | "next!", [] =>
    match strSucc s with
    | some t => strSetO a t st
    | none => (.error strSuccErr, st)
  | "slice!", ws => strSliceBangO a s ws st
  -- docs/decisions/2026-12-13-string-misc.md: `s[i] = t` などは、代入した値（読む前の引数 `raw` の最後）を返す
  | "[]=", ws => match strAsetE s ws with
    | .ok t => (.ok (raw.getLast?.getD .nil), st.setHeap a (.strBuf t))
    | .error e => (.error e, st)
  | "append_as_bytes", ws => match strBytesJoin ws with
    | .ok t => strSetO a (s ++ t) st
    | .error e => byteMutO false a .utf8 (strBytes s) f ws e st
  -- 意味論の文字列はいつも正しい UTF-8 なので、`encode!`（引数なしか `"UTF-8"`）・`scrub!` は書き換えずに自分を返す
  | "encode!", [] | "encode!", [.str "UTF-8"] | "scrub!", [] | "scrub!", [.str _] => (.ok (.ref "String" a), st)
  -- docs/decisions/2026-12-19-byte-strings.md: `force_encoding` は自分のエンコーディングを書き換える。ASCII-8BIT にすると
  -- バイト列の String になる
  | "force_encoding", [.str n] =>
    match StrEnc.ofName? n with
    | some .utf8 => (.ok (.ref "String" a), st)
    | some .binary => (.ok (.ref "String" a), st.setHeap a (.byteStr .binary (strBytes s)))
    | none => (.error (.outOfModel s!"String#force_encoding({n})"), st)
  | "%mut", [] => (.ok (.bool true), st)
  -- docs/decisions/2026-12-22-unicode-normalize.md: 正規化した中身に置き換えて、いつも自分を返す（`replace(normalize(self, form))`）
  | "unicode_normalize!", ws => match normFormE s ws with
    | .ok n => strSetO a (if isAscii s then s else strNormalize n s) st
    | .error e => (.error e, st)
  | f, ws => (.error (.outOfModel s!"String#{f} with {ws.length} argument(s) is not in the semantics"), st)

/-! ## 新しい String を返す組み込みのメソッド（docs/decisions/2026-12-08-fresh-results.md）

`harness/fresh_strings.rb` は、String を書き換えるプログラムで、いつも新しい String を返す組み込みのメソッドの呼び出し `x.g(ws)` を
内部のメソッド `x.%fresh("g", ws)` に読む。`%fresh` は `g` を組み込みのメソッドとして呼び、結果を書き換えできる新しい String にする
（`split`・`chars` は要素を書き換えできる新しい String にした配列）。 -/

/-- String の値に呼ぶと、いつも新しい String を返す組み込みのメソッド（CRuby 4.0.4 で確かめた。変わらないときも複製を返す）。 -/
def strFreshNames : List String := ["upcase", "downcase", "reverse", "succ", "next",
  -- docs/decisions/2026-12-11-string-queries.md（`slice`・`[]` と、自分か引数を返す `to_str`・`clamp` は入れない）
  "strip", "lstrip", "rstrip", "chomp", "chop", "capitalize", "swapcase", "squeeze", "chr", "ljust", "rjust", "center",
  "delete_prefix", "delete_suffix",
  -- docs/decisions/2026-12-12-string-edits.md
  "delete", "tr", "tr_s", "sub", "gsub", "byteslice",
  -- docs/decisions/2026-12-13-string-misc.md
  "dump", "encode", "scrub"]

/-- Integer・Float の値に呼ぶと新しい String を返す組み込みのメソッド。 -/
def numFreshNames : List String := ["to_s", "inspect"]

/-- 組み込みのメソッドの結果 `r` を、`b` なら書き換えできる新しい String にする（String でない結果と例外はそのまま）。 -/
def freshenO (b : Bool) (r : Except Error Value) (st : St) : Outcome Value :=
  match r with
  | .ok (.str t) => if b then allocO "String" (.strBuf t) st else (.ok (.str t), st)
  | .ok v => (.ok v, st)
  | .error e => (.error e, st)

/-- 文字列の並びを、それぞれ書き換えできる新しい String にしてヒープに置き、その配列を置く。 -/
def allocStrsO (ts : List String) (st : St) : Outcome Value :=
  let n := st.heap.length
  allocO "Array" (.arr ((List.range ts.length).map (fun i => .ref "String" (n + i))))
    { st with heap := st.heap ++ ts.map .strBuf }

/-- 正規表現の `split` と、組のない正規表現の `scan` の要素の並び。 -/
def reElems (s : String) (f : String) (re : Value) : Option (List String) :=
  match reProgOf? re, isAscii s with
  | some p, true =>
    if f = "split" then (reSplit p s.toList).map (·.map String.ofList)
    else if f = "scan" ∧ p.ng = 0 then (reAll p s.toList).map (·.map (fun caps => String.ofList ((capStr s.toList caps 0).getD [])))
    else none
  | _, _ => none

/-- 引数が正規表現1つか（組のある `scan` を `freshO` が `reScanO` に渡す）。 -/
def reGroupScan : List Value → Bool
  | [re] => (reProgOf? re).isSome
  | _ => false

/-- `split`・`chars` の要素の並び（`strAllocO` と同じ引数を受け付ける）。 -/
def strElems (s : String) : String → List Value → Option (List String)
  | "split", [] => some (strSplit s none)
  | "split", [.str t] => some (strSplit s (some t))
  | "chars", [] => some (strChars s)
  -- docs/decisions/2026-12-13-regexp.md
  | "split", [.obj "Regexp" fs] => reElems s "split" (.obj "Regexp" fs)
  | "scan", [.obj "Regexp" fs] => reElems s "scan" (.obj "Regexp" fs)
  | f, vs => strNewElems s f vs

/-- 例外のメッセージの文字の番号（`0xD800`）。 -/
def codeHex (n : Int) : String := "0x" ++ String.ofList ((Nat.toDigits 16 n.toNat).map Char.toUpper)

/-- `n.chr`（128 以上なら ASCII-8BIT）と `n.chr(enc)`（docs/decisions/2026-12-24-byte-literals.md）。`enc` は Encoding かその名前。
`n.chr` の 128 未満は US-ASCII の String で、`intChr` と同じ。文字にならない番号は RangeError。 -/
def intChrO (n : Int) (enc : Option Value) (st : St) : Outcome Value :=
  match enc with
  | none =>
    if 128 ≤ n ∧ n < 256 then allocO "String" (.byteStr .binary [n.toNat]) st
    -- Fixnum に入らない番号のメッセージには値が入らない
    else if n < -2 ^ 62 ∨ 2 ^ 62 ≤ n then (.error (.exc "RangeError" "bignum out of char range"), st)
    else liftE st (intChr n)
  | some enc =>
    match (match strDeref st.heap enc with
      | .str s => some s
      | v => encodingOf? v) with
    | some name =>
      if ["US-ASCII", "ASCII"].contains name.toUpper then
        if 0 ≤ n ∧ n < 128 then liftE st (intChr n)
        else if 0 ≤ n ∧ n < 256 then (.error (.exc "RangeError" s!"invalid codepoint {codeHex n} in US-ASCII"), st)
        else (.error (.exc "RangeError" s!"{n} out of char range"), st)
      else match StrEnc.ofName? name with
      | some .binary =>
        if 0 ≤ n ∧ n < 256 then allocO "String" (.byteStr .binary [n.toNat]) st
        else (.error (.exc "RangeError" s!"{n} out of char range"), st)
      | some .utf8 =>
        if 0 ≤ n ∧ n < 128 then liftE st (intChr n)
        else if n < 0 ∨ 0x110000 ≤ n then
          (.error (if -(2 ^ 62) ≤ n ∧ n < 2 ^ 62 then .exc "RangeError" s!"{n} out of char range" else .outOfModel "Integer#chr of a Bignum"), st)
        else if 0xD800 ≤ n ∧ n < 0xE000 then
          (.error (.exc "RangeError" s!"invalid codepoint {codeHex n} in UTF-8"), st)
        else (.ok (.str (String.singleton (Char.ofNat n.toNat))), st)
      | none => (.error (.outOfModel "Integer#chr with this encoding"), st)
    | none => (.error (.outOfModel "Integer#chr with this encoding"), st)

/-- しまう位置の `n.chr`: 書き換えできる新しい String。 -/
def freshChrO (v : Value) (ws : List Value) (st : St) : Outcome Value :=
  match v, ws with
  | .int n, [] | .int n, [_] =>
    match intChrO n ws.head? st with
    | (.ok (.str t), st1) => allocO "String" (.strBuf t) st1
    | r => r
  | _, _ => (.error (.outOfModel s!"{v.className}#chr with {ws.length} argument(s)"), st)

/-- `v.%fresh("g", ws)`: 組み込みのメソッド `g` を呼んで、新しい String を返すもの（`strFreshNames`・`numFreshNames`）なら
結果を書き換えできる新しい String に、`split`・`chars` なら要素をそうした配列にする。ほかの組み込みのメソッドは結果をそのまま返す
。組み込みでないメソッド（開いたクラスのメソッド）は意味論の対象外。
レシーバが書き換えできる String のときは `strRefSendO` が中身を読んでから呼ぶ。 -/
def freshO (mode : IntMode) (v : Value) (g : String) (ws : List Value) (st : St) : Outcome Value :=
  match v with
  | .str s =>
    match strElems s g ws with
    | some ts => allocStrsO ts st
    | none =>
      -- 組のある正規表現の `scan` は、組の文字列（書き換えのない String）の配列の配列（docs/decisions/2026-12-13-regexp.md）
      if g = "scan" ∧ reGroupScan ws = true then reScanO s (ws.headD .nil) st
      -- docs/decisions/2026-12-22-unicode-normalize.md: ASCII だけの文字列の `unicode_normalize` は、US-ASCII なら CRuby は自分を
      -- 返し、UTF-8 なら新しい String を返す。意味論は区別しないので、しまう位置では対象外
      else if g = "unicode_normalize" then
        if isAscii s then (.error (.outOfModel "storing String#unicode_normalize of an ASCII-only string (UTF-8 or US-ASCII)"), st)
        else freshenO true (evalSend mode v g ws) st
      else if isBuiltinMethod "String" g then freshenO (strFreshNames.contains g) (evalSend mode v g ws) st
      else (.error (.outOfModel s!"String#{g} in a position that stores a new String"), st)
  | .int _ | .float _ =>
    if isBuiltinMethod v.className g then freshenO (numFreshNames.contains g) (evalSend mode v g ws) st
    -- docs/decisions/2026-12-24-byte-literals.md
    else if g = "chr" then freshChrO v ws st
    else (.error (.outOfModel s!"{v.className}#{g} in a position that stores a new String"), st)
  | v => (.error (.outOfModel s!"{v.className}#{g} in a position that stores a new String"), st)

/-- `v.%fresh(g, ...)` の引数の形: 1つ目がメソッドの名前の String。 -/
def freshCallO (mode : IntMode) (v : Value) (vs : List Value) (st : St) : Outcome Value :=
  match vs with
  | .str g :: ws => freshO mode v g ws st
  | _ => (.error (.outOfModel "%fresh without a method name"), st)

/-- 組み込みのクラスの値への呼び出し。Integer・Float・String の値で、組み込みのメソッドの名前でなければ、
そのクラスを開いて足したメソッド `C#f` をレシーバを1つ目の引数にして呼ぶ（`inv`）。ほかは組み込みのメソッド（`evalSend`）。 -/
def primSendO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (v : Value) (f : String)
    (vs : List Value) (st : St) : Outcome Value :=
  match v with
  | .int _ | .float _ | .str _ =>
    if isBuiltinMethod v.className f then liftE st (evalSend mode v f vs)
    -- 組み込みの `<=>`（開いたクラスでは定義させない）
    else if f = "<=>" then liftE st (spaceshipL mode v vs)
    else if f = "%fresh" then freshCallO mode v vs st
    else inv (methodKey v.className f) (v :: vs) st
  | _ => if f = "<=>" then liftE st (spaceshipL mode v vs) else liftE st (evalSend mode v f vs)

/-- String の値 `.str s` への呼び出し: ヒープに置くものを作る String のメソッド（`split`・`chars`・`dup`・`%str_new`。
`strAllocO`）と、ほかの組み込みのメソッド（`primSendO`）。 -/
def strSendO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String) (f : String)
    (vs : List Value) (st : St) : Outcome Value :=
  if f = "split" ∨ f = "chars" ∨ f = "dup" ∨ f = "%str_new" ∨ strArrNames.contains f ∨ reHashArgs f vs then
    strAllocO s f vs st
  -- ブロックなしの `gsub(pat)` は Enumerator（`strGsubEnumrM`）
  else if f = "gsub" ∧ vs.length = 1 then inv (methodKey "String" strGsubEnumrName) (.str s :: vs) st
  else primSendO mode inv (.str s) f vs st

/-! ### nil の `to_a`・`to_h` と Kernel の変換関数（docs/decisions/2026-12-14-kernel-conversions.md）

`Integer(x)`・`Float(x)`・`String(x)`・`Array(x)` は、harness/ast.rb が内部のメソッド `nil.%conv("Integer", x)` などに読む
（`nil.%exc_new` と同じく、Ruby のプログラムからは呼べない名前で nil を受け手にする）。CRuby 4.0.4 の object.c の
`rb_convert_to_integer`・`rb_convert_to_float`・`rb_String`・`rb_Array` を写した。`Integer(x, exception: false)`・
`Float(x, exception: false)` は `nil.%conv("Integer?", x)`・`nil.%conv("Float?", x)`（docs/decisions/2026-12-14-kernel-conversions-more.md）。
ユーザーのクラスのオブジェクトは、`to_int`・`to_str`・`to_i` などを定義していれば呼ぶ（`userConvO`）。 -/

/-- `exception: false` のときは、例外の代わりに nil。 -/
def convOrNil (exc : Bool) (r : Except Error Value) : Except Error Value :=
  match exc, r with
  | false, .error (.exc _ _ _) => .ok .nil
  | _, r => r

/-- 変換できない値の TypeError（`can't convert C into Integer`）。nil・true・false は値の名前、ほかはクラス名。
意味論が `to_int`・`to_i` などを持たないと知っている組み込みの値だけ（ほかは対象外）。 -/
def convTypeErr (into : String) (v : Value) : Except Error Value :=
  let msg (c : String) : Except Error Value := .error (.exc "TypeError" s!"can't convert {c} into {into}")
  match v with
  | .nil => msg "nil"
  | .bool true => msg "true"
  | .bool false => msg "false"
  | .sym _ | .range _ _ _ | .frange _ _ _ => msg v.className
  | .ref c _ => if c = "Array" ∨ c = "Hash" ∨ c = "Proc" then msg c
    else .error (.outOfModel s!"{into}() of an instance of {c}")
  | .exc c _ _ => if isExcClass c then msg c else .error (.outOfModel s!"{into}() of an instance of {c}")
  | v => .error (.outOfModel s!"{into}() of an instance of {v.className}")

/-- `Integer(s, base)` の文字列 s（`rb_str_convert_to_inum` の `badcheck`。`strictInum`）。Spinel モードで int64 に
収まらなければ、`String#to_i` と同じ RangeError（2026-12-14 に Spinel の固定版で確認）。`exc` が偽（`exception: false`）なら、
読めない文字列は nil（基数が 2〜36 でない ArgumentError はそのまま。Spinel モードの収まらない数も nil で、Spinel の固定版と同じ）。 -/
def strIntConv (mode : IntMode) (exc : Bool) (s : String) (base : Int) : Except Error Value :=
  -- NUL を含む文字列は、CRuby の読み取りが `_` の有無で NUL を終わりとみなすかが変わるので意味論の対象外
  if s.toList.contains '\x00' then .error (.outOfModel "Integer() of a string with a NUL character") else
  match strictInum isRubySpace base s.toList with
  | .ok n =>
    match mode with
    | .cruby => .ok (.int n)
    | .spinel => if inInt64 n then .ok (.int n)
      else convOrNil exc (.error (.exc "RangeError" s!"integer overflow parsing {s.quote}"))
  | .radix b => .error (.exc "ArgumentError" s!"invalid radix {b}")
  | .bad => match strInspect? s with
    | some q => convOrNil exc (.error (.exc "ArgumentError" s!"invalid value for Integer(): {q}"))
    | none => .error (.outOfModel "Integer() of a string whose inspect is not in the semantics")

/-- `Integer(v)` と `Integer(v, base)`（`rb_convert_to_integer`）。base を渡すと、v が String でなければ ArgumentError。
Float は `to_i` と同じ（NaN・無限大は FloatDomainError）。base は Integer だけ（nil などは意味論の対象外）。
`exc` が偽なら、変換できない値・NaN・無限大は nil。Spinel モードで int64 に収まらない Float は、Spinel の固定版が
`exception: false` で int64 の最小値を返すので意味論の対象外。 -/
def intConvE (mode : IntMode) (exc : Bool) (v : Value) (base : Option Int) : Except Error Value :=
  match v, base with
  | .str s, b => strIntConv mode exc s (b.getD 0)
  | _, some 0 | _, none =>
    match v with
    | .int n => .ok (.int n)
    | .float x =>
      match exc, floatToIntWith .trunc x, mode with
      | false, none, _ => .ok .nil
      | false, some n, .spinel =>
        if inInt64 n then .ok (.int n) else .error (.outOfModel "Integer(float, exception: false) beyond int64 in Spinel")
      | _, _, _ => floatToInt mode .trunc x
    | v => convOrNil exc (convTypeErr "Integer" v)
  | _, some _ => convOrNil exc (.error (.exc "ArgumentError" "base specified for non string value"))

/-- `Float(s)`（`rb_str_to_dbl` の `badcheck`。`cstrToDbl`）。NUL を含む文字列と読めない文字列は ArgumentError
（`exc` が偽なら nil）。 -/
def strFloatConv (exc : Bool) (s : String) : Except Error Value :=
  if s.toList.contains '\x00' then convOrNil exc (.error (.exc "ArgumentError" "string for Float contains null byte")) else
  match cstrToDbl isRubySpace true s.toList with
  | .ok x => .ok (.float x)
  | .oom => .error (.outOfModel "Float() of a hexadecimal string with more than 53 significant bits")
  | .bad => match strInspect? s with
    | some q => convOrNil exc (.error (.exc "ArgumentError" s!"invalid value for Float(): {q}"))
    | none => .error (.outOfModel "Float() of a string whose inspect is not in the semantics")

/-- `Float(v)`（`rb_convert_to_float`）。Integer は `to_f`、Float は自分、String は `strFloatConv`。`exc` が偽なら、
変換できない値は nil。 -/
def floatConvE (exc : Bool) (v : Value) : Except Error Value :=
  match v with
  | .int n => .ok (.float (intToFloat n))
  | .float x => .ok (.float x)
  | .str s => strFloatConv exc s
  | v => convOrNil exc (convTypeErr "Float" v)

/-! ## Marshal（docs/decisions/2026-12-19-marshal.md）

`Marshal.dump(v)` は CRuby 4.0.4 の marshal.c の `w_object` と同じバイトを書いた ASCII-8BIT の String（`.bin`）、`Marshal.load(s)` は
`r_object` と同じに読む。扱う値は nil・true・false・Integer・Float・String・Symbol・Array・Hash（既定値つきも）・Range。
ほかの値（ユーザーのクラスのオブジェクト・Struct・Proc など）は意味論の対象外。

CRuby は書いたオブジェクトを表に覚え、同じオブジェクトが2回目に出てきたら `@`（番号）で指す。ヒープに置いた値（配列・Hash・
書き換えできる String）は番地で同じかを決める。同一性を持たない値（`.str`・Float・Bignum・Range）は意味論では同じオブジェクトかが
分からない: 中身が同じものが2回出てきたら、`.str` は読み戻した String が共有されるかが変わるので意味論の対象外、Float・Bignum・
Range は読み戻した値は変わらないのでバイトが決まらない（`exact` を偽）にする。意味論は ASCII だけの String のエンコーディングを
区別しない（UTF-8 なら `E` が true、US-ASCII なら false、ASCII-8BIT なら `I` がつかない）ので、それを書いたバイトも決まらない。 -/

/-- `Marshal.dump` の途中: 書いたバイト、書いた Symbol（位置が `;` の番号）、書いたオブジェクト（位置が `@` の番号。ヒープの番地を
持つものは some）、書いた同一性を持たない値、バイトが CRuby のものと同じと決まっているか。 -/
structure MEnc where
  out : List Nat := []
  syms : List String := []
  objs : List (Option Nat) := []
  vals : List Value := []
  exact : Bool := true

/-- バイトを書き足す。 -/
def MEnc.emit (e : MEnc) (bs : List Nat) : MEnc := { e with out := e.out ++ bs }

/-- `w_symbol`: 書いた Symbol なら `;` と番号、そうでなければ `:` と名前のバイト（表に足す）。ASCII でない名前は `I` をつけ、
後ろにエンコーディング（`E` が true）を書く。 -/
def MEnc.sym (e : MEnc) (s : String) : MEnc :=
  match e.syms.idxOf? s with
  | some i => e.emit (59 :: wLong i)
  | none =>
    let bs := strBytes s
    let e' := { e with syms := e.syms ++ [s] }
    if bs.all (· < 128) then e'.emit (58 :: wBytes bs)
    else
      let e'' := e'.emit (73 :: 58 :: wBytes bs ++ wLong 1)
      let e3 := match e''.syms.idxOf? "E" with
        | some i => e''.emit (59 :: wLong i)
        | none => { e'' with syms := e''.syms ++ ["E"] }.emit (58 :: wBytes [69])
      e3.emit [84]

/-- ヒープの番地 `a` のオブジェクトを表で探す（`@` の番号）。 -/
def MEnc.link? (e : MEnc) (a : Nat) : Option Nat := e.objs.idxOf? (some a)

/-- 同一性を持たない値 `v` を表に足す。同じ値を書いていれば、`strict` なら意味論の対象外、そうでなければバイトが決まらない。 -/
def MEnc.val (e : MEnc) (v : Value) (strict : Bool) : Except Error MEnc :=
  if e.vals.any (Value.beq v) then
    if strict then .error (.outOfModel "Marshal.dump of the same String contents twice (whether they are one object is not in the semantics)")
    else .ok { e with objs := e.objs ++ [none], exact := false }
  else .ok { e with objs := e.objs ++ [none], vals := e.vals ++ [v] }

/-- `I"`、文字列のバイト、エンコーディングの印（`E` が true）。ASCII だけの文字列はエンコーディングが決まらないのでバイトも決まらない。 -/
def MEnc.utf8Str (e : MEnc) (t : String) (ascii : Bool) : MEnc :=
  let bs := strBytes t
  let e' := (e.emit (73 :: 34 :: wBytes bs ++ wLong 1)).sym "E"
  { e'.emit [84] with exact := e'.exact && !(ascii && bs.all (· < 128)) }

/-- CRuby の Fixnum（64 ビットの環境で −2^62 ≤ n < 2^62）か。`i` で書けないものは書くたびに新しい Bignum にして書く（重ならない）。 -/
def cFixnum (n : Int) : Bool := decide (-(2 ^ 62) ≤ n ∧ n < 2 ^ 62)

/-- `w_object`。`n` は入れ子の深さの上限（ヒープのオブジェクトは2回目からは `@` なので、ヒープの長さ + 2 で足りる）。 -/
def marshalEnc (h : Heap) : Nat → Value → MEnc → Except Error MEnc
  | 0, _, _ => .error (.outOfModel "Marshal.dump of a structure nested too deep")
  | n + 1, v, e =>
    let range (lo hi : Value) (x : Bool) : Except Error MEnc := do
      let e ← e.val v false
      let e := (((e.emit [111]).sym "Range").emit (wLong 3)).sym "excl"
      let e := (e.emit [if x then 84 else 70]).sym "begin"
      let e ← marshalEnc h n lo e
      marshalEnc h n hi (e.sym "end")
    match v with
    | .nil => .ok (e.emit [48])
    | .bool true => .ok (e.emit [84])
    | .bool false => .ok (e.emit [70])
    | .int i =>
      if mFixnum i then .ok (e.emit (105 :: wLong i))
      else if cFixnum i then .ok ({ e with objs := e.objs ++ [none] }.emit (108 :: wBigBody i))
      else (e.val v false).map (·.emit (108 :: wBigBody i))
    | .float f => (e.val v false).map (·.emit (102 :: wBytes (strBytes (mFloatStr f))))
    | .str t => (e.val v true).map (·.utf8Str t true)
    | .sym s => .ok (e.sym s)
    | .range lo hi x => range (.int lo) (.int hi) x
    | .frange lo hi x => range lo.toValue hi.toValue x
    | .ref c a =>
      match e.link? a with
      | some i => .ok (e.emit (64 :: wLong i))
      | none =>
        let e := { e with objs := e.objs ++ [some a] }
        match c, h[a]? with
        | "Array", some (.arr xs) => xs.foldlM (fun e x => marshalEnc h n x e) (e.emit (91 :: wLong xs.length))
        | "Hash", some (.hash es d _) => do
          let e ← es.foldlM (fun e p => do let e ← marshalEnc h n p.1 e; marshalEnc h n p.2 e)
            (e.emit ((if d matches .nil then 123 else 125) :: wLong es.length))
          if d matches .nil then pure e else marshalEnc h n d e
        -- 書き換えできる String のエンコーディングも区別しない（`String.new` は ASCII-8BIT）のでバイトは決まらない
        | "String", some (.strBuf t) | "String", some (.strLock t) => .ok { e.utf8Str t false with exact := false }
        -- ASCII-8BIT の String は `I` をつけない。壊れた UTF-8 は `I"`、バイト、`E` が true（ASCII でないのでバイトが決まる）
        | "String", some (.byteStr .binary bs) => .ok (e.emit (34 :: wBytes bs))
        | "String", some (.byteStr .utf8 bs) => .ok (((e.emit (73 :: 34 :: wBytes bs ++ wLong 1)).sym "E").emit [84])
        | "String", some (.bin bs) => .ok { e.emit (34 :: wBytes bs) with exact := false }
        | _, _ => .error (.outOfModel s!"Marshal.dump of an instance of {c}")
    | v => .error (.outOfModel s!"Marshal.dump of an instance of {v.className}")

/-- `Marshal.load` の途中: 残りのバイト、読んだ Symbol、読んだオブジェクト（位置が `@` の番号）、ヒープ。 -/
structure MDec where
  rest : List Nat
  syms : List String := []
  objs : List Value := []
  heap : Heap

/-- 読み切る前にバイトがなくなった（`r_byte`・`r_bytes`）。 -/
def mTooShort : Error := .exc "ArgumentError" "marshal data too short"

/-- 意味論が読まない形。 -/
def mUnknown (what : String) : Error := .outOfModel s!"Marshal.load of {what}"

/-- 1バイト読む。 -/
def MDec.byte (d : MDec) : Except Error (Nat × MDec) :=
  match d.rest with
  | b :: r => .ok (b, { d with rest := r })
  | [] => .error mTooShort

/-- `r_long`。 -/
def MDec.long (d : MDec) : Except Error (Int × MDec) :=
  match rLong d.rest with
  | some (n, r) => .ok (n, { d with rest := r })
  | none => .error mTooShort

/-- `r_bytes`。 -/
def MDec.bytes (d : MDec) : Except Error (List Nat × MDec) :=
  match rBytes d.rest with
  | some (bs, r) => .ok (bs, { d with rest := r })
  | none => match rLong d.rest with
    | some (n, _) => .error (if n < 0 then .exc "ArgumentError" "negative string size (or size too big)" else mTooShort)
    | none => .error mTooShort

/-- オブジェクトを表に足す（`r_entry`）。番号を返す。 -/
def MDec.entry (d : MDec) (v : Value) : Nat × MDec := (d.objs.length, { d with objs := d.objs ++ [v] })

/-- 表の `i` 番のオブジェクトを `v` にする（Range は端を読んでから決まる）。 -/
def MDec.setEntry (d : MDec) (i : Nat) (v : Value) : MDec := { d with objs := d.objs.set i v }

/-- Symbol の名前のバイト（ASCII か、エンコーディングが UTF-8 の `I:`）を読んで表に足す。 -/
def MDec.symName (d : MDec) (bs : List Nat) : Except Error (String × MDec) :=
  match utf8Decode bs with
  | some cs => let s := String.ofList cs; .ok (s, { d with syms := d.syms ++ [s] })
  | none => .error (mUnknown "a Symbol that is not UTF-8")

/-- `r_symbol`: `:`・`;`・（`I:`）。`I` は読んであり、`ivar` なら `I:`。 -/
def MDec.symbolAfter (d : MDec) (t : Nat) : Except Error (String × MDec) :=
  if t = 58 then do
    let (bs, d) ← d.bytes
    if bs.all (· < 128) then d.symName bs else .error (mUnknown "a non-ASCII Symbol without an encoding")
  else if t = 59 then do
    let (i, d) ← d.long
    match d.syms[i.toNat]? with
    | some s => if 0 ≤ i then .ok (s, d) else .error (mUnknown "a bad Symbol link")
    | none => .error (mUnknown "a bad Symbol link")
  else .error (mUnknown s!"a Symbol of type {t}")

/-- `r_symbol`（`I` のつかないもの）。 -/
def MDec.plainSymbol (d : MDec) : Except Error (String × MDec) := do
  let (t, d) ← d.byte
  d.symbolAfter t

/-- `r_symbol`。 -/
def MDec.symbol (d : MDec) : Except Error (String × MDec) := do
  let (t, d) ← d.byte
  if t = 73 then
    -- `I:` と名前のバイト、インスタンス変数1つ（`E` が true）
    let (t2, d) ← d.byte
    if t2 ≠ 58 then .error (mUnknown "an object with instance variables in a Symbol's place") else
    let (bs, d) ← d.bytes
    let (s, d) ← d.symName bs
    let (k, d) ← d.long
    let (e, d) ← d.plainSymbol
    let (b, d) ← d.byte
    if k = 1 ∧ e = "E" ∧ b = 84 then .ok (s, d) else .error (mUnknown "a Symbol with an encoding other than UTF-8")
  else d.symbolAfter t

/-- 文字列のバイトを、エンコーディングの印 `enc`（none は ASCII-8BIT、some true は UTF-8、some false は US-ASCII）で
意味論の文字列にする。ASCII でない ASCII-8BIT・US-ASCII と、正しくない UTF-8 は意味論の対象外。 -/
def mStrOf (bs : List Nat) (enc : Option Bool) : Except Error String :=
  if bs.all (· < 128) then .ok (String.ofList (bs.map Char.ofNat))
  else if enc = some true then
    match utf8Decode bs with
    | some cs => .ok (String.ofList cs)
    | none => .error (mUnknown "a String that is not valid UTF-8")
  else .error (mUnknown "a non-ASCII String whose encoding is not UTF-8")

/-- Hash のキーにする値: 読んだ書き換えできる String は中身（CRuby の Hash は String のキーを複製して凍結する）。 -/
def mKey (h : Heap) (k : Value) : Value :=
  match k with
  | .ref "String" a => match strGetF h a with
    | some t => .str t
    | none => k
  | k => k

/-- `r_object`。`n` は入れ子の深さの上限（残りのバイトの数で足りる。どの形も1バイト以上読む）。 -/
def marshalDec : Nat → MDec → Except Error (Value × MDec)
  | 0, _ => .error (mUnknown "a structure nested too deep")
  | n + 1, d => do
    let (t, d) ← d.byte
    -- 文字列の本体: 書き換えできる String を置き、表に足す
    let strBody (d : MDec) : Except Error (List Nat × Nat × MDec) := do
      let (bs, d) ← d.bytes
      let a := d.heap.length
      let (_, d) := d.entry (.ref "String" a)
      pure (bs, a, { d with heap := d.heap ++ [.strBuf ""] })
    if t = 48 then pure (.nil, d)
    else if t = 84 then pure (.bool true, d)
    else if t = 70 then pure (.bool false, d)
    else if t = 105 then do
      let (i, d) ← d.long
      pure (.int i, d)
    else if t = 108 then
      match rBigBody d.rest with
      | some (i, r) => pure (.int i, ({ d with rest := r }.entry (.int i)).2)
      | none => .error mTooShort
    else if t = 102 then do
      let (bs, d) ← d.bytes
      match mFloatParse (String.ofList (bs.map Char.ofNat)) with
      | some f => pure (.float f, (d.entry (.float f)).2)
      | none => .error (mUnknown "a Float whose digits are not in the semantics")
    else if t = 34 then do
      let (bs, a, d) ← strBody d
      -- ASCII でない ASCII-8BIT の String はバイト列の String
      let o := match mStrOf bs none with
        | .ok s => HeapObj.strBuf s
        | .error _ => .byteStr .binary bs
      pure (.ref "String" a, { d with heap := d.heap.set a o })
    else if t = 73 then do
      let (t2, d) ← d.byte
      if t2 = 58 then
        let (s, d) ← MDec.symbol { d with rest := 73 :: 58 :: d.rest }
        pure (.sym s, d)
      else if t2 ≠ 34 then .error (mUnknown "an object with instance variables other than a String or a Symbol")
      else
      let (bs, a, d) ← strBody d
      let (k, d) ← d.long
      let (e, d) ← d.symbol
      let (v, d) ← marshalDec n d
      if k = 1 ∧ e = "E" then
        match v with
        | .bool b =>
          match mStrOf bs (some b), b with
          | .ok s, _ => pure (.ref "String" a, { d with heap := d.heap.set a (.strBuf s) })
          -- 壊れた UTF-8 はバイト列の String
          | .error _, true => pure (.ref "String" a, { d with heap := d.heap.set a (.byteStr .utf8 bs) })
          | .error err, false => .error err
        | _ => .error (mUnknown "a String with an encoding other than UTF-8 or US-ASCII")
      else .error (mUnknown "a String with an encoding other than UTF-8 or US-ASCII")
    else if t = 58 ∨ t = 59 then do
      let (s, d) ← d.symbolAfter t
      pure (.sym s, d)
    else if t = 64 then do
      let (i, d) ← d.long
      match d.objs[i.toNat]? with
      | some v => if 0 ≤ i then pure (v, d) else .error (mUnknown "a bad object link")
      | none => .error (mUnknown "a bad object link")
    else if t = 91 then do
      let (len, d) ← d.long
      if len < 0 then .error (.exc "ArgumentError" "negative array size (or size too big)") else
      if d.rest.length < len.toNat then .error mTooShort else
      let a := d.heap.length
      let (_, d) := d.entry (.ref "Array" a)
      let d := { d with heap := d.heap ++ [.arr []] }
      let (xs, d) ← (List.replicate len.toNat ()).foldlM (fun (p : List Value × MDec) _ => do
          let (x, d) ← marshalDec n p.2
          pure (p.1 ++ [x], d)) ([], d)
      pure (.ref "Array" a, { d with heap := d.heap.set a (.arr xs) })
    else if t = 123 ∨ t = 125 then do
      let (len, d) ← d.long
      if len < 0 then .error (mUnknown "a Hash of negative size") else
      if d.rest.length < len.toNat then .error mTooShort else
      let a := d.heap.length
      let (_, d) := d.entry (.ref "Hash" a)
      let d := { d with heap := d.heap ++ [.hash [] .nil 0] }
      let (es, d) ← (List.replicate len.toNat ()).foldlM (fun (p : List (Value × Value) × MDec) _ => do
          let (k, d) ← marshalDec n p.2
          let (v, d) ← marshalDec n d
          let k := mKey d.heap k
          if hashKeyIn p.1 k then pure (hashInsert p.1 k v, d)
          else .error (mUnknown "a Hash key that is not in the semantics")) ([], d)
      let (dflt, d) ← if t = 125 then marshalDec n d else pure (.nil, d)
      pure (.ref "Hash" a, { d with heap := d.heap.set a (.hash es dflt 0) })
    else if t = 111 then do
      let (c, d) ← d.symbol
      if c ≠ "Range" then .error (mUnknown s!"an instance of {c}") else
      let (i, d) := d.entry .nil
      let (k, d) ← d.long
      if k ≠ 3 then .error (mUnknown "a Range with other instance variables") else
      let (ivs, d) ← (List.replicate 3 ()).foldlM (fun (p : List (String × Value) × MDec) _ => do
          let (s, d) ← p.2.symbol
          let (v, d) ← marshalDec n d
          pure (p.1 ++ [(s, v)], d)) ([], d)
      match ivs.lookup "excl", ivs.lookup "begin", ivs.lookup "end" with
      | some (.bool x), some lo, some hi =>
        if lo.isObj || hi.isObj || lo matches .str _ || hi matches .str _ then
          .error (mUnknown "a Range whose ends are not numbers or nil")
        else do
          let r ← evalRange x lo hi
          pure (r, d.setEntry i r)
      | _, _, _ => .error (mUnknown "a Range with other instance variables")
    else .error (mUnknown s!"type {t}")

/-- `Marshal.dump(v)`: 書いたバイトの ASCII-8BIT の String（版 4.8 の2バイトから）。バイトが決まれば `.byteStr .binary`、
決まらなければ `.bin`。 -/
def marshalDumpO (v : Value) (st : St) : Outcome Value :=
  match marshalEnc st.heap (st.heap.length + 2) v {} with
  | .ok e => allocO "String" (if e.exact then .byteStr .binary ([4, 8] ++ e.out) else .bin ([4, 8] ++ e.out)) st
  | .error err => (.error err, st)

/-- `Marshal.load(s)` が読むバイト: String はその UTF-8 のバイト、バイト列の String と `Marshal.dump` の結果はそのバイト。 -/
def marshalSrc (h : Heap) : Value → Option (List Nat)
  | .str t => some (strBytes t)
  | .ref "String" a => match h[a]? with
    | some (.strBuf t) | some (.strLock t) => some (strBytes t)
    | some (.bin bs) => some bs
    | _ => (byteGet h a).map (·.2)
  | _ => none

/-- `Marshal.load(s)`: 版（4.8。4 で 8 以下の版も読む。`ruby_verbose` でなければ警告もない）を確かめ、`r_object` で読む。
残りのバイトは読まない。 -/
def marshalLoadO (v : Value) (st : St) : Outcome Value :=
  match marshalSrc st.heap v with
  | none => (.error (.outOfModel s!"Marshal.load of an instance of {v.className}"), st)
  | some (mj :: mn :: r) =>
    if mj = 4 ∧ mn ≤ 8 then
      match marshalDec (r.length + 1) { rest := r, heap := st.heap } with
      | .ok (x, d) => (.ok x, { st with heap := d.heap })
      | .error err => (.error err, st)
    else (.error (.exc "TypeError" s!"incompatible marshal file format (can't be read)\n\tformat version 4.8 required; {mj}.{mn} given"), st)
  | some _ => (.error mTooShort, st)

/-- Set（値 `v`）の要素の表の番地。Set は `@h` の表を凍結して、凍結したことにする（`each` の数 `%iter` は書き換え続けるので、Set の
インスタンス変数の表は包まない。docs/decisions/2026-12-23-set-hash-rest.md）。表にある操作の外で書き換えようとしても、凍結した表は書き換わらない。 -/
def setTableAddr (h : Heap) (v : Value) : Option Nat :=
  match v with
  | .ref "Set" a => setHashAddr h a
  | _ => none

/-- Set の `freeze`（ほかの値は意味論の対象外）。 -/
def freezeSetO (msgs : Bool) (v : Value) (st : St) : Outcome Value :=
  match setTableAddr st.heap v with
  | some c =>
    match st.heap[c]? with
    | some (.frozen _ _) => (.ok v, st)
    | some o => (.ok v, st.setHeap c (.frozen o msgs))
    | none => (.error danglingError, st)
  | none => (.error (.outOfModel s!"freeze of an instance of {v.className}"), st)

/-- `v.freeze`（docs/decisions/2026-12-22-freeze.md）: 配列・Hash・書き換えできる String・ユーザーのクラスと Struct のオブジェクトは、
ヒープの中身を凍結の印 `HeapObj.frozen` で包む（浅い凍結。要素は凍結しない）。凍結しているものと、もともと書き換えられない値はそのまま。
`msgs` は FrozenError のメッセージをプログラムが読みうるか。Set は `freezeSetO`。Proc・StringIO などと、ブロックが読んでいる途中の String は意味論の対象外。 -/
def freezeO (msgs : Bool) (v : Value) (st : St) : Outcome Value :=
  match v with
  | .ref c a =>
    match st.heap[a]? with
    | some (.frozen (.frozen o _) _) => (.ok v, st.setHeap a (.frozen o msgs))
    | some (.frozen _ _) => (.ok v, st)
    | some o =>
      if (match o with
          | .arr _ => c == "Array"
          | .hash _ _ _ => c == "Hash"
          | .strBuf _ | .byteStr _ _ => c == "String"
          | .fields _ => userObjClass st.heap c || (structMembersH st.heap c).isSome
          | _ => false) then (.ok v, st.setHeap a (.frozen o msgs))
      else freezeSetO msgs v st
    | none => (.error danglingError, st)
  | .obj c _ =>
    if userObjClass st.heap c || c == "Rational" || c == "Complex" || isDataH st.heap c then (.ok v, st)
    else (.error (.outOfModel s!"freeze of an instance of {c}"), st)
  | .exc _ _ _ => (.error (.outOfModel "freeze of an exception"), st)
  | v => (.ok v, st)

/-- `v.frozen?`: 凍結の印があるか。Integer・Float・Symbol・nil・true・false・Range・Rational・Complex・Data はいつも凍結している。
`.str` は書き換えできる String との同一性を持たない値（リテラルは CRuby と Spinel で違う）、ほかの値オブジェクトも印を持てないので
意味論の対象外。 -/
def frozenQO (v : Value) (st : St) : Outcome Value :=
  match v with
  | .int _ | .float _ | .sym _ | .nil | .bool _ | .range _ _ _ | .frange _ _ _ => (.ok (.bool true), st)
  | .ref c a =>
    match st.heap[a]? with
    -- リテラル（`"\xFF"`）は CRuby と Spinel で違う（`isByteLit`）
    | some (.frozen (.frozen _ _) _) => (.error (.outOfModel "frozen? of a String literal"), st)
    | some (.frozen _ _) => (.ok (.bool true), st)
    | some o =>
      if isDataH st.heap c then (.ok (.bool true), st)
      else if (match o with
          | .arr _ => c == "Array"
          | .hash _ _ _ => c == "Hash"
          | .strBuf _ | .byteStr _ _ => c == "String"
          | .fields _ => userObjClass st.heap c || (structMembersH st.heap c).isSome
          | _ => false) then (.ok (.bool false), st)
      else match setTableAddr st.heap v with
        | some b => (.ok (.bool (isFrozenAt st.heap b)), st)
        | none => (.error (.outOfModel s!"frozen? of an instance of {c}"), st)
    | none => (.error danglingError, st)
  | .obj c _ =>
    if c == "Rational" || c == "Complex" || isDataH st.heap c then (.ok (.bool true), st)
    else (.error (.outOfModel s!"frozen? of an instance of {c}"), st)
  | v => (.error (.outOfModel s!"frozen? of a {v.className} without identity"), st)

/-- 書き換えるメソッドの受け手 `v`（`harness/ast.rb` が、組み込みの本体が Ruby の式のブロックつきのメソッド `map!` などの受け手を
`nil.%conv("%thawed", v)` に読む。CRuby はブロックを呼ぶ前に凍結を調べる）: 凍結していれば FrozenError、そうでなければ `v`。 -/
def thawedO (v : Value) (st : St) : Outcome Value :=
  match v with
  | .ref "Array" a | .ref "Hash" a => if isFrozenAt st.heap a then (.error (frozenErr st.heap v), st) else (.ok v, st)
  | v =>
    match setTableAddr st.heap v with
    | some b => if isFrozenAt st.heap b then (.error (frozenErr st.heap v), st) else (.ok v, st)
    | none => (.ok v, st)

/-- `v.class` の名前（docs/decisions/2026-12-22-class-values.md）。意味論の内部の表し方がそのまま Ruby のクラスにならないもの
（Lazy・chunk の Enumerator など）は none（意味論の対象外）。 -/
def valueClass? (h : Heap) (v : Value) : Option String :=
  match v with
  | .int _ | .bool _ | .nil | .str _ | .float _ | .range _ _ _ | .frange _ _ _ | .sym _ | .exc _ _ _ => some v.className
  | .ref c a =>
    if c = "Enumerator" then
      if (aseqShow? h a).isSome then some "Enumerator::ArithmeticSequence"
      else if (enumrShow? h a).isSome then some "Enumerator" else none
    else plain c
  | .obj c _ => plain c
where
  plain (c : String) : Option String :=
    if ["String", "Array", "Hash", "Proc", "Set", "Rational", "Complex", "Time", "StringIO", "Method", "Regexp", "MatchData",
        "Encoding", "Thread::Mutex", "Thread::Queue", "Class"].contains c || userObjClass h c || (structMembersH h c).isSome
    then some c else none

/-- `c === v`（クラス `c`）: `v` のクラスが `c` か、`c` を祖先に持つ（`Module#===` は `is_a?` と同じ）。 -/
def classCaseEq (h : Heap) (c : String) (v : Value) : Bool := valueClass? h v == some c || isAVH h v c

/-- ASCII だけの中身の String の encoding。`n` は CRuby での名前（作り方から `harness/ast.rb` が決める。
docs/decisions/2026-12-23-string-encoding.md）。Spinel は US-ASCII を持たず UTF-8 と答える（Spinel の docs/limitations.md の仕様差）。 -/
def asciiEncName (mode : IntMode) (n : String) : String :=
  match mode with
  | .cruby => n
  | .spinel => if n = "US-ASCII" then "UTF-8" else n

/-- `s.encoding`（`harness/ast.rb` が `nil.%conv("%string_encoding", n, s)` に読む）: 中身が ASCII だけなら作り方から決まる名前 `n`、
ASCII でない文字を含めば UTF-8、バイト列の String は持っている encoding。 -/
def strEncodingE (mode : IntMode) (h : Heap) (n : String) (v : Value) : Except Error Value :=
  let ofStr (s : String) : Value := encodingVal (if isAscii s then asciiEncName mode n else "UTF-8")
  match v with
  | .str s => .ok (ofStr s)
  | .ref "String" a =>
    match strGetF h a, byteGet h a with
    | some s, _ => .ok (ofStr s)
    | none, some (e, _) => .ok (encodingVal e.name)
    | none, none => .error (.outOfModel "String#encoding of a String that is being read")
  | v => .error (.outOfModel s!"String#encoding of an instance of {v.className}")

/-- `v.to_s.encoding`（`nil.%conv("%to_s_encoding", v)`）: 数・nil・真偽値の `to_s` は US-ASCII、Symbol は名前が ASCII だけなら
US-ASCII（ほかは UTF-8）、String は自分（`harness/ast.rb` が、UTF-8 だと言えるときだけこの形に読む）。 -/
def toSEncodingE (mode : IntMode) (h : Heap) (v : Value) : Except Error Value :=
  match v with
  | .int _ | .float _ | .nil | .bool _ => .ok (encodingVal (asciiEncName mode "US-ASCII"))
  | .sym s => .ok (encodingVal (if isAscii s then asciiEncName mode "US-ASCII" else "UTF-8"))
  | .str _ | .ref "String" _ => strEncodingE mode h "UTF-8" v
  | v => .error (.outOfModel s!"the encoding of to_s of an instance of {v.className}")

/-! ### クラスの値の比較・`superclass`・`new`（docs/decisions/2026-12-23-class-hooks.md） -/

/-- クラス `c` 自身の祖先（`C.ancestors`）。`classAncestorsH` はインスタンスの `is_a?` のためのもので、`Object` と `BasicObject` の
上や、`Numeric`・`Time` の Comparable を持たない。 -/
def classUps (h : Heap) (c : String) : List String :=
  match c with
  | "Object" => objectTail
  | "BasicObject" => ["BasicObject"]
  | "Numeric" => ["Numeric", "Comparable"] ++ objectTail
  | "Time" => ["Time", "Comparable"] ++ objectTail
  | "Class" => ["Class", "Module"] ++ objectTail
  | c => classAncestorsH h c

/-- クラス `a` とクラスかモジュール `b` の `<`・`<=`・`>`・`>=`・`<=>`（CRuby の `rb_class_inherited_p`）。継承の関係がなければ nil。
`mod` は `b` がモジュールか（モジュールの祖先に `Object` は入らない）。 -/
def classCmpE (h : Heap) (mod : Bool) (op a b : String) : Except Error Value :=
  let r : Option Int :=
    if a = b then some 0
    else if (classUps h a).contains b then some (-1)
    else if !mod && (classUps h b).contains a then some 1
    else none
  match op, r with
  | "<=>", some n => .ok (.int n)
  | "<", some n => .ok (.bool (n < 0))
  | "<=", some n => .ok (.bool (n ≤ 0))
  | ">", some n => .ok (.bool (0 < n))
  | ">=", some n => .ok (.bool (0 ≤ n))
  | _, none => .ok .nil
  | op, _ => .error (.outOfModel s!"Class#{op} is not in the semantics")

/-- `C.superclass`。Struct・Data のクラスは、間に名前のないクラスが入ることがある（`class C < Struct.new(:a)`）ので意味論の対象外。 -/
def classSuperE (h : Heap) (c : String) : Except Error Value :=
  if (structMembersH h c).isSome || ["Class", "Module", "Enumerator::ArithmeticSequence"].contains c then
    .error (.outOfModel s!"superclass of {c}")
  else if reservedClassNames.contains c || isExcClass c then
    .ok (match (classUps h c).tail.filter (fun d => !(["Comparable", "Enumerable", "Kernel"].contains d)) with
      | d :: _ => classVal d
      | [] => .nil)
  else .ok (classVal ((userParent h c).getD "Object"))

/-- 組み込みのクラスの値の `new`（ユーザーのクラスは `convO` が initialize を呼ぶ）。例外クラスは `C.new`・`C.new(m)`、
Array・Hash・String は引数なしだけ。`new` を持たないクラスは NoMethodError。 -/
def classNewO (c : String) (vs : List Value) (st : St) : Outcome Value :=
  if (classAncestorsH st.heap c).contains "Exception" && vs.length ≤ 1 then
    match excMsg? c (vs.headD .nil) with
    | some m => (.ok (.exc c m .nil), st)
    | none => (.error (.outOfModel s!"{c}.new with a message other than nil, a String, an Integer or a Symbol"), st)
  else
    match c, vs with
    | "Array", [] => allocO "Array" (.arr []) st
    | "Hash", [] => allocO "Hash" (.hash [] .nil 0) st
    | "String", [] => allocO "String" (.strBuf "") st
    | "Integer", _ | "Float", _ | "Symbol", _ | "NilClass", _ | "TrueClass", _ | "FalseClass", _ =>
      (.error (.exc "NoMethodError" s!"undefined method 'new' for class {c}"), st)
    | _, _ => (.error (.outOfModel s!"new of the class value {c} with {vs.length} argument(s)"), st)

/-- `nilConvO` の続き。クラスの値の比較・`superclass`・`include?`・`new`。1つの `match` の枝が多いと、`simp` が使う等式を作るのに
時間がかかりすぎるので分ける。 -/
def nilClassConvO (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match f, vs with
  -- docs/decisions/2026-12-23-class-hooks.md: クラスの値の比較（右辺がモジュールの名前なら `%class_cmp_mod`）・`superclass`・`new`
  | "%conv", [.str "%class_cmp", .str op, k, w] =>
    match classValOf? k, classValOf? w with
    | some a, some b => liftE st (classCmpE st.heap false op a b)
    | some _, none =>
      if op = "<=>" then (.ok .nil, st) else (.error (.exc "TypeError" "compared with non class/module"), st)
    | none, _ => (.error (.outOfModel s!"{op} of a value that is not a class with a class"), st)
  | "%conv", [.str "%class_cmp_mod", .str op, k, .str m] =>
    match classValOf? k with
    | some a => liftE st (classCmpE st.heap true op a m)
    | none => (.error (.outOfModel s!"{op} of a value that is not a class with a module"), st)
  | "%conv", [.str "%class_include", k, .str m] =>
    match classValOf? k with
    | some a => (.ok (.bool ((classUps st.heap a).contains m)), st)
    | none => (.error (.outOfModel "include? of a value that is not a class with a module"), st)
  | "%conv", [.str "%class_super", k] =>
    match classValOf? k with
    | some a => liftE st (classSuperE st.heap a)
    | none => (.error (.outOfModel "superclass of a value that is not a class"), st)
  | "%conv", .str "%class_new" :: k :: args =>
    match classValOf? k with
    | some c => classNewO c args st
    | none => (.error (.outOfModel "new of a value that is not a class"), st)
  | f, vs => liftE st (coreMissE .nil f vs)

/-- nil の `to_a`・`to_h` と `nil.%conv(...)` のうち、Range と Hash の `Array(v)` 以外（それは `dispatchO` が `to_a` を呼ぶ）。
- `String(v)`: 書き換えできる String は自分。ほかは式展開と同じ `to_s`（`rb_String` は `to_str` の後に `to_s`）
- `Array(v)`: nil は `[]`、配列は自分。`to_ary`・`to_a` を持たない組み込みの値は `[v]`。ほかのオブジェクトは意味論の対象外
- 書き換えできる String を渡した `Integer`・`Float` はいまの中身で読む -/
def nilConvO (mode : IntMode) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match f, vs with
  | "to_a", [] => allocO "Array" (.arr []) st
  | "to_h", [] => allocO "Hash" (.hash [] .nil 0) st
  | "%conv", [.str "String", .ref "String" a] => (.ok (.ref "String" a), st)
  -- `Marshal.dump(v)`・`Marshal.load(s)`（`harness/ast.rb` が `nil.%conv("%marshal_dump", v)` などに読む）
  | "%conv", [.str "%marshal_dump", v] => marshalDumpO v st
  | "%conv", [.str "%marshal_load", v] => marshalLoadO v st
  -- `x.freeze`・`x.frozen?`（docs/decisions/2026-12-22-freeze.md）
  | "%conv", [.str "%freeze", v] => freezeO true v st
  | "%conv", [.str "%freeze_q", v] => freezeO false v st
  | "%conv", [.str "%frozen?", v] => frozenQO v st
  | "%conv", [.str "%thawed", v] => thawedO v st
  -- `x.class`・値として書いたクラスの定数・クラスの `===`・`equal?`・`Array.new(n) { }` の n
  -- （docs/decisions/2026-12-22-class-values.md）
  | "%conv", [.str "%class", v] =>
    match valueClass? st.heap v with
    | some c => (.ok (classVal c), st)
    | none => (.error (.outOfModel s!"the class of an instance of {v.className}"), st)
  | "%conv", [.str "%class_const", .str c] => (.ok (classVal c), st)
  | "%conv", [.str "%class_case", k, v] =>
    match classValOf? k with
    | some c => (.ok (.bool (classCaseEq st.heap c v)), st)
    | none => (.error danglingError, st)
  | "%conv", [.str "%same", v, w] =>
    match sameObj? v w with
    | some b => (.ok (.bool b), st)
    | none => (.error (.outOfModel "equal? of values whose identity is not in the semantics"), st)
  -- `freeze` を書くプログラムの `equal?`（docs/decisions/2026-12-22-freeze.md）
  | "%conv", [.str "%same_frozen", v, w] =>
    match (if frozenStrTie st.heap v w then none else sameObj? v w) with
    | some b => (.ok (.bool b), st)
    | none => (.error (.outOfModel "equal? of values whose identity is not in the semantics"), st)
  -- 2つの配列の要素が、同じ番地か同じ値か（`==` を呼ばず、`1` と `1.0`、`0.0` と `-0.0` も分ける。`enumrArrSnapE` が使う）
  | "%conv", [.str "%same_elems", .ref "Array" a, .ref "Array" b] =>
    match arrGet st.heap a, arrGet st.heap b with
    | some xs, some ys => (.ok (.bool (decide (xs = ys))), st)
    | _, _ => (.error danglingError, st)
  | "%conv", [.str "%array_size", .int n] =>
    if n < 0 then (.error (.exc "ArgumentError" "negative array size"), st)
    else if n > 2 ^ 30 then (.error (.outOfModel "Array.new with a size larger than 2^30"), st)
    else (.ok (.int n), st)
  | "%conv", [.str "%array_size", _] => (.error (.outOfModel "Array.new with a size that is not an Integer"), st)
  -- docs/decisions/2026-12-23-string-encoding.md: 定数 `Encoding::UTF_8` などと、作り方の分かった String の `encoding`
  | "%conv", [.str "%encoding", .str n] => (.ok (encodingVal n), st)
  | "%conv", .str "%bytes" :: vs =>
    match vs.mapM (fun | .int n => some n.toNat | _ => none) with
    | some bs => match bytesUtf8? bs with
      | some t => (.ok (.str t), st)
      | none => allocO "String" (.frozen (.frozen (.byteStr .utf8 bs) false) false) st
    | none => (.error (.outOfModel "a String literal whose bytes are not Integers"), st)
  | "%conv", [.str "%chr", .int n] => intChrO n none st
  | "%conv", [.str "%chr", .int n, enc] => intChrO n (some enc) st
  | "%conv", [.str "%string_encoding", .str n, v] => liftE st (strEncodingE mode st.heap n v)
  | "%conv", [.str "%to_s_encoding", v] => liftE st (toSEncodingE mode st.heap v)
  | "%conv", [.str "String", v] =>
    match (if v.isObj then objToS? st.heap v else some v.toS) with
    | some t => (.ok (.str t), st)
    | none => (.error (.outOfModel "String() of an object (its to_s is not in the semantics)"), st)
  | "%conv", [.str "Integer", v] => liftE st (intConvE mode true (strDeref st.heap v) none)
  | "%conv", [.str "Integer", v, .int b] => liftE st (intConvE mode true (strDeref st.heap v) (some b))
  | "%conv", [.str "Integer?", v] => liftE st (intConvE mode false (strDeref st.heap v) none)
  | "%conv", [.str "Integer?", v, .int b] => liftE st (intConvE mode false (strDeref st.heap v) (some b))
  | "%conv", [.str "Float", v] => liftE st (floatConvE true (strDeref st.heap v))
  | "%conv", [.str "Float?", v] => liftE st (floatConvE false (strDeref st.heap v))
  | "%conv", [.str "Array", v] =>
    match v with
    | .nil => allocO "Array" (.arr []) st
    | .ref "Array" a => (.ok (.ref "Array" a), st)
    | .ref "String" a => allocO "Array" (.arr [.ref "String" a]) st
    | .ref "Proc" a => allocO "Array" (.arr [.ref "Proc" a]) st
    | .int _ | .float _ | .str _ | .sym _ | .bool _ => allocO "Array" (.arr [v]) st
    | .exc c _ _ => if isExcClass c then allocO "Array" (.arr [v]) st
      else (.error (.outOfModel s!"Array() of an instance of {c}"), st)
    | v => (.error (.outOfModel s!"Array() of an instance of {v.className}"), st)
  | f, vs => nilClassConvO f vs st

/-- `Array(v)` で `to_a` を呼ぶ値（Integer の Range と Hash。`dispatchO` はどちらの `to_a` も本体の表のメソッドで呼ぶ）。 -/
def convToARecv : List Value → Option Value
  | [.str "Array", .range a b x] => some (.range a b x)
  | [.str "Array", .ref "Hash" a] => some (.ref "Hash" a)
  | _ => none

/-- 変換関数が `to_int`・`to_str` などを呼ぶ、ユーザーのクラスのオブジェクトのクラス。意味論が組み込みのクラスを表すのに使う
名前（`builtinClassNames`・Regexp・MatchData・`%` で始まる名前）は除く。Ruby の Object は変換のメソッドのうち `to_s` だけを
持つ（`userConvO` が扱う）。 -/
def convUserObj : Value → Option String
  | .obj c _ | .ref c _ =>
    if builtinClassNames.contains c ∨ c = "Regexp" ∨ c = "MatchData" ∨ c.startsWith "%" then none else some c
  | _ => none

/-- ユーザーのクラス c のオブジェクト v でメソッド f を呼ぶ。メソッドの表に `C#f` がなければ `none`（呼んで `missingMethod`
になったとき。定義したメソッドの本体がこの誤りを出すことはない: 名前が同じメソッドはあるので）。 -/
def convCallO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (c f : String) (v : Value) (st : St) :
    Option (Outcome Value) :=
  match inv (methodKey c f) [v] st with
  | (.error (.outOfModel m), s) =>
    match missingMethod mode (methodKey c f) with
    | .outOfModel m' => if m = m' then none else some (.error (.outOfModel m), s)
    | _ => some (.error (.outOfModel m), s)
  | o => some o

/-- 変換のメソッドが別の型の値を返したときの TypeError（`conversion_mismatch`）。 -/
def convMismatch (c tname meth : String) (r : Value) : Error :=
  .exc "TypeError" s!"can't convert {c} to {tname} ({c}#{meth} gives {r.className})"

/-- Ruby の例外か（`rb_protect` が捕まえるもの）。 -/
def Error.isExc : Error → Bool
  | .exc _ _ _ => true
  | _ => false

/-- 値が String（書き換えできる String を含む）なら、いまの中身。 -/
def convStr? (h : Heap) (v : Value) : Option String :=
  match strDeref h v with
  | .str t => some t
  | _ => none

/-- 変換の1つの手順の結果: 終わる（`inl`）か、次のメソッドへ進む（`inr`、そのときの状態）。 -/
abbrev ConvStep := Outcome Value ⊕ St

/-- 変換のメソッドを順に探して呼ぶ（`convCallO`）。手順はメソッドの名前と、呼んだ結果（定義がなければ `none`）と呼ぶ前の状態で
終わるか進むかを決める関数。どの手順も進めば `last`。 -/
def convChain (mode : IntMode) (inv : String → List Value → St → Outcome Value) (c : String) (v : Value) :
    List (String × (Option (Outcome Value) → St → ConvStep)) → (St → Outcome Value) → St → Outcome Value
  | [], last, st => last st
  | (f, k) :: steps, last, st =>
    match k (convCallO mode inv c f v st) st with
    | .inl o => o
    | .inr s => convChain mode inv c v steps last s

/-- ユーザーのクラス c のオブジェクト v の変換関数（`kind` は `Integer`・`Float`・`String`・`Array`、`exc` が偽なら
`exception: false`、`rest` は Integer の基数）。CRuby 4.0.4 の object.c のとおり、次の順にメソッドを探して呼ぶ:
- `Integer(v)`: `to_int`（Integer を返したときだけ使う。例外は捕まえて先へ進む）、`to_str`（String なら読む）、`to_i`
  （ないと TypeError `can't convert C into Integer`、Integer でなければ TypeError）。基数を渡すと `to_str` だけ
- `Float(v)`: `to_f`（ないと TypeError、Float でなければ TypeError）
- `String(v)`: `to_str`（nil なら次へ）、`to_s`（定義がなければ Object#to_s なので意味論の対象外）
- `Array(v)`: `to_ary`（nil なら次へ）、`to_a`（nil かなければ `[v]`）
`exception: false` では、`to_i`・`to_f` の誤り（例外・ない・型が違う）は nil（`rb_protect`）。`to_str` の誤りはそのまま。 -/
def userConvO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (kind : String) (exc : Bool) (c : String)
    (v : Value) (rest : List Value) (st : St) : Outcome Value :=
  let fail (e : Error) (s : St) : Outcome Value := if !exc && e.isExc then (.ok .nil, s) else (.error e, s)
  let noMethod (tname : String) : Error := .exc "TypeError" s!"can't convert {c} into {tname}"
  -- `to_str`（Integer の基数は b）: String なら読み、nil かなければ進む
  let toStrInt (b : Int) (r : Option (Outcome Value)) (s0 : St) : ConvStep :=
    match r with
    | none | some (.ok .nil, _) => .inr s0
    | some (.ok r, s) =>
      match convStr? s.heap r with
      | some t => .inl (liftE s (strIntConv mode exc t b))
      | none => .inl (.error (convMismatch c "String" "to_str" r), s)
    | some (.error e, s) => .inl (.error e, s)
  -- 型 `ok` の値を返したら終わり、`nil` かなければ進むメソッド（`rb_check_convert_type`）
  let check (tname meth : String) (ok : Value → Bool) (r : Option (Outcome Value)) (s0 : St) : ConvStep :=
    match r with
    | none | some (.ok .nil, _) => .inr s0
    | some (.ok r, s) => if ok r then .inl (.ok r, s) else .inl (.error (convMismatch c tname meth r), s)
    | some (.error e, s) => .inl (.error e, s)
  -- 型 `ok` の値でなければ誤りのメソッド（`rb_convert_type`。`exception: false` なら nil）。なければ進む
  let need (tname meth : String) (ok : Value → Bool) (r : Option (Outcome Value)) (s0 : St) : ConvStep :=
    match r with
    | none => .inr s0
    | some (.ok r, s) => if ok r then .inl (.ok r, s) else .inl (fail (convMismatch c tname meth r) s)
    | some (.error e, s) => .inl (fail e s)
  let isInt (r : Value) : Bool := match r with | .int _ => true | _ => false
  let isFloat (r : Value) : Bool := match r with | .float _ => true | _ => false
  let isArr (r : Value) : Bool := match r with | .ref "Array" _ => true | _ => false
  -- `to_int` は Integer を返したときだけ使い、例外は捕まえる（`rb_protect(rb_check_to_int)`）
  let toInt (r : Option (Outcome Value)) (s0 : St) : ConvStep :=
    match r with
    | some (.ok (.int n), s) => .inl (.ok (.int n), s)
    | some (.error e, s) => if e.isExc then .inr s else .inl (.error e, s)
    | some (.ok _, s) => .inr s
    | none => .inr s0
  match kind, rest with
  | "Integer", [] =>
    convChain mode inv c v [("to_int", toInt), ("to_str", toStrInt 0), ("to_i", need "Integer" "to_i" isInt)]
      (fail (noMethod "Integer")) st
  | "Integer", [.int b] =>
    -- 基数 0 は渡さないのと同じ
    if b = 0 then
      convChain mode inv c v [("to_int", toInt), ("to_str", toStrInt 0), ("to_i", need "Integer" "to_i" isInt)]
        (fail (noMethod "Integer")) st
    else
      convChain mode inv c v [("to_str", toStrInt b)] (fail (.exc "ArgumentError" "base specified for non string value")) st
  | "Float", [] => convChain mode inv c v [("to_f", need "Float" "to_f" isFloat)] (fail (noMethod "Float")) st
  | "String", [] =>
    let isStr (r : Value) : Bool := r matches .str _ || r.isStrRef
    convChain mode inv c v [("to_str", check "String" "to_str" isStr), ("to_s", need "String" "to_s" isStr)]
      (fun s => (.error (.outOfModel s!"String() of an instance of {c} without to_s (Object#to_s is not in the semantics)"), s)) st
  | "Array", [] =>
    convChain mode inv c v [("to_ary", check "Array" "to_ary" isArr), ("to_a", check "Array" "to_a" isArr)]
      (fun s => allocO "Array" (.arr [v]) s) st
  | _, _ => (.error (.outOfModel s!"{kind}() with {rest.length + 1} argument(s)"), st)

/-- 変換関数の名前（`nil.%conv` の最初の引数）: 関数と、例外を起こすか（`exception: false` なら名前の後ろに `?`）。 -/
def convKind : String → Option (String × Bool)
  | "Integer" => some ("Integer", true)
  | "Float" => some ("Float", true)
  | "String" => some ("String", true)
  | "Array" => some ("Array", true)
  | "Integer?" => some ("Integer", false)
  | "Float?" => some ("Float", false)
  | _ => none

/-- `nil.%conv("%class_new", k, ...)` の k がユーザーのクラス（Struct・Data・include したものも）の値なら、クラスの名前と引数
（docs/decisions/2026-12-23-class-hooks.md）。組み込みのクラスは `classNewO`。 -/
@[simp] def classNewUser? (h : Heap) : List Value → Option (String × List Value)
  | .str "%class_new" :: k :: args =>
    match classValOf? k with
    | some c =>
      if reservedClassNames.contains c || (classAncestorsH h c).contains "Exception" || c.toList.contains ':' || ["Regexp", "MatchData", "Encoding"].contains c then none
      else some (c, args)
    | none => none
  | _ => none

/-! ## `hash`・`eql?` を定義したクラスのオブジェクトをキーにする Hash（docs/decisions/2026-12-24-value-object-keys.md）

CRuby の Hash は、キー k で探すとき `k.hash` を呼び、覚えた `hash` が同じキー e に `k.eql?(e)` を呼ぶ。`hash` の値そのもの（種つきの数）は
決めず、何から計算したかの **形**（`List Value`）で持つ。形が同じなら同じ数、違えば違う数（ぶつからない）とする。`hash` が Integer を直に
返したら `[%hint, n]`、`hash` の値から計算したら `[%hmix, …]` で、これらは形が違っても、下位の8ビットなどがぶつかって `eql?` が
呼ばれうるので、`eql?` が偽になることを確かめ、真なら意味論の対象外にする（CRuby の結果が表の大きさで変わる）。
呼ぶ回数と順は表の大きさと中の作りで変わるので、呼んだメソッドが出力かヒープを変えたら対象外。 -/

/-- `hash` メソッドが返した値の形。Integer でない値（CRuby は `to_int` を呼ぶか TypeError）と、`hash` の中で作ったオブジェクトの同一性による値は対象外。 -/
def hashResult (n : Nat) : Value → Except Error (List Value)
  | .int i => .ok [rawHashTag, .int i]
  | .obj "Integer" fs =>
    if fs.any (fun p => match p.2 with | .ref c a => !c.startsWith "%" && n ≤ a | _ => false) then
      .error (.outOfModel "hash of an object that is made inside the method hash")
    else .ok (fs.map (·.2))
  | _ => .error (.outOfModel "a method hash that returns a value other than an Integer")

/-- `v.hash` の形。Array は要素の形を並べ、`hash` を定義したクラスのオブジェクトはそのメソッドを呼び、ほかのユーザーのクラスの
オブジェクトは同一性。 -/
def hashFormO (inv : String → List Value → St → Outcome Value) (st : St) : Nat → Value → Except Error (List Value)
  | 0, _ => .error (.outOfModel "hash of an Array nested too deep (or containing itself)")
  | fuel + 1, v =>
    let v := strDeref st.heap v
    if hashKeyIn [] v then (if isNaNKey v then .error (.outOfModel "hash of NaN") else .ok [keyNorm v])
    else match keyForm st.heap (st.heap.length + 1) v with
    | some f => .ok f
    | none =>
      match v with
      | .ref c a =>
        if c = "Array" then
          match arrGetF st.heap a with
          | some xs => (xs.mapM (hashFormO inv st fuel)).map (fun fs => arrKeyTag xs.length :: fs.flatten)
          | none => .error danglingError
        else if definesH st.heap c "hash" then
          match pureCallO inv (methodKey c "hash") [v] st with
          | .ok r => hashResult st.heap.length r
          | .error e => .error e
        else if userObjClass st.heap c then .ok [v]
        else .error (.outOfModel s!"hash of an instance of {c}")
      | v => .error (.outOfModel s!"hash of an instance of {v.className}")

/-- `x.hash` の値。`is_a?(Integer)` などが答えられるように Integer のクラスの値オブジェクトとして持ち、中身（形）を読む操作は対象外。 -/
def hashValue (f : List Value) : Value := .obj "Integer" (f.map (fun v => ("", v)))

/-- 表のキー `k` を入れたときに覚えた `hash` の形。 -/
def storedHash (h : Heap) (k : Value) : Option (List Value) :=
  match k with
  | .ref c a =>
    if refKey k || structKey h k || definesH h c "hash" then
      if c = "Set" then some [k] else
      match akeySnaps h a with
      | s :: ss => if ss.all (fun t => t = s) then some s else none
      | [] => none
    else some [k]
  | k => some [keyNorm k]

/-- `k.eql?(e)`（`k` と `e` は別のオブジェクト。クラスに `eql?` がなければ同一性なので偽）。 -/
def ownEql (inv : String → List Value → St → Outcome Value) (st : St) (k e : Value) : Except Error Bool :=
  match k with
  | .ref c _ => if definesH st.heap c "eql?" then (pureCallO inv (methodKey c "eql?") [k, e] st).map Value.truthy else .ok false
  | _ => .ok false

/-- `hash` の形が `fk` のキー `k` と等しいキーの組を、表の前から探す。 -/
def ownKeyFind (inv : String → List Value → St → Outcome Value) (st : St) (k : Value) (fk : List Value) :
    List (Value × Value) → Except Error (Option (Value × Value))
  | [] => .ok none
  | p :: r =>
    match storedHash st.heap p.1 with
    | none => .error (.outOfModel "a Hash key whose hash at the time it was stored is not determined")
    | some fs =>
      if fs = fk then
        if p.1 = k then .ok (some p)
        else match ownEql inv st k p.1 with
          | .ok true => .ok (some p)
          | .ok false => ownKeyFind inv st k fk r
          | .error e => .error e
      else if hashOpaque fk || hashOpaque fs then
        if p.1 = k then .error (.outOfModel "a Hash key whose hash changed after it was stored")
        else match ownEql inv st k p.1 with
          | .ok true => .error (.outOfModel "eql? is true for keys whose hash differs")
          | .ok false => ownKeyFind inv st k fk r
          | .error e => .error e
      else ownKeyFind inv st k fk r

/-- 最初の引数が、`hash` か `eql?` を定義したクラスのオブジェクトか。 -/
@[simp] def ownKeyArg (h : Heap) : List Value → Bool
  | k :: _ => ownKey h k
  | [] => false

/-- 探して見つかった組 `m` から、Hash（番地 `a`、組 `es`、既定値 `d`、動いている `each` の数 `n`）のメソッドの結果を作る。
新しいキーには、覚えた `hash` の形 `fk` を残す（`akeySnapObj`）。 -/
def ownKeyOpO (a : Nat) (es : List (Value × Value)) (d : Value) (n : Nat) (k : Value) (fk : List Value)
    (m : Option (Value × Value)) (f : String) (r : List Value) (st : St) : Outcome Value :=
  match f, r with
  | "[]", [] => (.ok ((m.map (·.2)).getD d), st)
  | "key?", [] | "has_key?", [] | "include?", [] | "member?", [] => (.ok (.bool m.isSome), st)
  | "fetch", [dv] => (.ok ((m.map (·.2)).getD dv), st)
  | "fetch", [] => match m with
    | some (_, v) => (.ok v, st)
    | none => (.error (hashKeyError st.heap k), st)
  | "delete", [] => match m with
    | some (mk, v) => (.ok v, st.setHeap a (.hash (es.filter (fun p => !(p.1 = mk))) d n))
    | none => (.ok .nil, st)
  | "[]=", [v] | "store", [v] => match m with
    | some (mk, _) => (.ok v, st.setHeap a (.hash (es.map (fun p => if p.1 = mk then (p.1, v) else p)) d n))
    | none =>
      if n ≠ 0 then (.error hashIterAddError, st)
      else if es.any (fun p => p.1 = k) then (.error (.outOfModel "the same object as two keys of a Hash"), st)
      else
        let st' := st.setHeap a (.hash (es ++ [(k, v)]) d n)
        match k with
        | .ref _ b => (.ok v, { st' with heap := st'.heap ++ [akeySnapObj b fk] })
        | _ => (.ok v, st')
  | _, _ => (.error (.outOfModel s!"Hash#{f} with a key whose class defines hash or eql? is not in the semantics"), st)

/-- `hashOwnKeyO` が答えるメソッド。ほかの名前は `hashSendO`。 -/
def ownKeyNames : List String := ["[]", "key?", "has_key?", "include?", "member?", "fetch", "delete", "[]=", "store"]

/-- キーが `hash` か `eql?` を定義したクラスのオブジェクトの、Hash（番地 `a`）のメソッド。凍結した Hash は、探すだけのメソッドだけ。 -/
def hashOwnKeyO (inv : String → List Value → St → Outcome Value) (a : Nat) (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match vs with
  | k :: r =>
    if !ownKeyNames.contains f then hashSendO a f vs st else
    let run (es : List (Value × Value)) (d : Value) (n : Nat) : Outcome Value :=
      match hashFormO inv st (st.heap.length + 1) k with
      | .error e => (.error e, st)
      | .ok fk =>
        match ownKeyFind inv st k fk es with
        | .error e => (.error e, st)
        | .ok m => ownKeyOpO a es d n k fk m f r st
    match hashGet st.heap a with
    | some (es, d, n) => run es d n
    | none =>
      match hashGetF st.heap a with
      | some (es, d, n) => if f = "delete" ∨ f = "[]=" ∨ f = "store" then hashSendO a f vs st else run es d n
      -- 同一性で比べる Set の要素の表
      | none => hashSendO a f vs st
  | [] => hashSendO a f vs st

/-- Hash リテラルの組を、`h[k] = v` で順に入れる（`hash`・`eql?` を定義したクラスのあるプログラムの Hash リテラル）。 -/
def hashFillO (inv : String → List Value → St → Outcome Value) (a : Nat) : List Value → St → Outcome Value
  | k :: v :: r, st =>
    bindO (if ownKey st.heap k then hashOwnKeyO inv a "[]=" [k, v] st else hashSendO a "[]=" [k, v] st) (fun _ st1 => hashFillO inv a r st1)
  | _, st => (.ok (.ref "Hash" a), st)

/-- 内部の呼び出し `nil.%conv(k, …)` のうち、`hash`・`eql?` についてのもの:
- `%hash x`: `x.hash`
- `%hash_lit k v k v …`: Hash リテラル
- `%hash_mix op x y`: `hash` メソッドの中の `x.hash ^ y.hash` などの、`hash` の値からの計算（順を入れ替えた計算は同じ数になりうるので、違う形
  どうしは比べない） -/
@[simp] def hashConvNames : List String := ["%hash", "%hash_lit", "%hash_mix"]

def hashConvO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (k : String) (vs : List Value) (st : St) : Outcome Value :=
  match k, vs with
  | "%hash", [v] =>
    match v with
    | .ref c _ => if c ≠ "Array" ∧ definesH st.heap c "hash" = true then inv (methodKey c "hash") [v] st
      else liftE st ((hashFormO inv st (st.heap.length + 1) v).map hashValue)
    | _ => liftE st ((hashFormO inv st (st.heap.length + 1) v).map hashValue)
  | "%hash_lit", vs => bindO (allocO "Hash" (.hash [] .nil 0) st) (fun _ st1 => hashFillO inv st.heap.length vs st1)
  | "%hash_mix", [.str op, v, w] =>
    match v, w with
    | .obj "Integer" fs, .obj "Integer" gs => (.ok (hashValue (mixHashTag 2 :: .sym op :: fs.map (·.2) ++ mixHashTag 0 :: gs.map (·.2))), st)
    | .obj "Integer" fs, .int n => (.ok (hashValue (mixHashTag 2 :: .sym op :: fs.map (·.2) ++ [mixHashTag 1, .int n])), st)
    | .int n, .obj "Integer" gs => (.ok (hashValue (mixHashTag 2 :: .sym op :: mixHashTag 1 :: .int n :: gs.map (·.2))), st)
    | v, w => match BinOp.ofName? op, v, w with
      | some o, v, w => binopD mode inv o v w st
      | none, .int n, .int m => liftE st (intSendMore mode n op [.int m])
      | none, _, _ => (.error (.outOfModel s!"{v.className}#{op} in a method hash"), st)
  | _, _ => (.error (.outOfModel s!"{k} with {vs.length} argument(s)"), st)

/-- `nil.%conv(k, v, ...)`: ユーザーのクラスのオブジェクトは `userConvO`、Integer の Range と Hash の `Array(v)` は `to_a`、
ほかは `nilConvO`。 -/
def convO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (vs : List Value) (st : St) :
    Outcome Value :=
  match vs with
  | .str k :: v :: rest =>
    match convKind k, convUserObj v with
    | some (kind, exc), some c => userConvO mode inv kind exc c v rest st
    | _, _ =>
      match convToARecv vs with
      | some r => inv (methodKey r.className "to_a") [r] st
      | none =>
        -- クラスの値の `new` は、`C.new(...)`（`Expr.new`）と同じく initialize を呼ぶ
        match classNewUser? st.heap vs with
        | some (c, ws) => inv (ctorName c) (.obj c [] :: ws) st
        | none => if hashConvNames.contains k then hashConvO mode inv k (v :: rest) st else nilConvO mode "%conv" vs st
  | [.str "%hash_lit"] => allocO "Hash" (.hash [] .nil 0) st
  | _ => nilConvO mode "%conv" vs st

/-- 単項の `-x`。書き換えできる String は、いまの中身の書き換えのない String（`String#-@` は凍結して重複をなくした文字列を返す。
docs/decisions/2026-12-13-regexp.md）。ほかは `evalNeg`。 -/
def negO (mode : IntMode) (v : Value) (st : St) : Outcome Value :=
  match v with
  | .ref "String" a => match strGetF st.heap a with
    | some s => (.ok (.str s), st)
    | none => (.error danglingError, st)
  | v => liftE st (evalNeg mode v)

@[simp] theorem negO_int (mode : IntMode) (a : Int) (st : St) : negO mode (.int a) st = liftE st (evalNeg mode (.int a)) := rfl
@[simp] theorem negO_float (mode : IntMode) (x : Float.Model) (st : St) :
    negO mode (.float x) st = liftE st (evalNeg mode (.float x)) := rfl

/-- 書き換えできる String への、ブロックなしで Enumerator を作る呼び出し（`strRefSendO`）。 -/
def strRefEnumrNames : List String := ["each_line", "each_char", "upto"]

/-! ## バイト列の String（docs/decisions/2026-12-19-byte-strings.md）

`.ref "String" a` の a 番地が `.byteStr e bs` のもの。UTF-8 として壊れた文字列（`byteslice` などが作る）と ASCII-8BIT の文字列
（`b`・`force_encoding`）。バイトとエンコーディングだけで決まるメソッドと、壊れた UTF-8 で例外になるメソッドを扱い、ほかは意味論の対象外。 -/

/-- 壊れた UTF-8 の文字列で、`ArgumentError: invalid byte sequence in UTF-8` になるメソッド（正規表現で探すもの、文字の集合を読むもの。
CRuby 4.0.4 で確かめた）。`%tilde` は `=~`、`%match_md` は `match` を ast.rb が読んだ形。 -/
def byteBadSeqNames : List String :=
  ["%tilde", "%match_md", "match", "match?", "scan", "split", "count", "delete", "squeeze", "tr", "tr_s",
   -- docs/decisions/2026-12-22-unicode-normalize.md
   "unicode_normalize", "unicode_normalize!", "unicode_normalized?"]

/-- 壊れた UTF-8 の文字列で `ArgumentError: input string invalid` になるメソッド（Unicode の大文字・小文字）。 -/
def byteBadInputNames : List String := ["upcase", "downcase", "capitalize", "swapcase", "casecmp?"]

/-- 壊れた UTF-8 の文字列で `Encoding::CompatibilityError: invalid byte sequence in UTF-8` になるメソッド（後ろの空白を探すもの）。 -/
def byteBadCompatNames : List String := ["strip", "rstrip"]

/-- 壊れた UTF-8 の受け手で、CRuby がエンコーディングの例外より先に引数を調べて別の例外（引数の数・型の誤り、
`RegexpError`）にすることのない呼び出しの形か（CRuby 4.0.4 で確かめた）。`match` などが正規表現として読む String は、
正規表現の記号を含まないものだけ（含むと先にパターンを読んで `RegexpError` になることがある）。ほかの形は意味論の対象外。 -/
def byteBadArgsOk (f : String) (vs : List Value) : Bool :=
  let isStr : Value → Bool := fun | .str _ => true | _ => false
  let isRe : Value → Bool := fun v => (regexpOf? v).isSome
  let plain : Value → Bool := fun
    | .str s => s.all fun c => c.isAlphanum || c == ' ' || c.toNat ≥ 128
    | v => isRe v
  match f, vs with
  | "%tilde", [v] | "%match_md", [v] | "match", [v] | "match?", [v] => plain v
  | "scan", [v] | "split", [v] => isStr v || isRe v
  | "split", [] | "squeeze", [] | "upcase", [] | "downcase", [] | "capitalize", [] | "swapcase", []
  | "strip", [] | "rstrip", [] => true
  | "casecmp?", [v] => isStr v
  | "unicode_normalize", ws | "unicode_normalize!", ws | "unicode_normalized?", ws =>
    match ws with
    | [] => true
    | [.sym n] => (NormForm.ofName? n).isSome
    | _ => false
  | "count", _ :: _ | "delete", _ :: _ | "squeeze", _ :: _ => vs.all isStr
  | "tr", [v, w] | "tr_s", [v, w] => isStr v && isStr w
  | _, _ => false

/-- `unpack` の値。バイトの文字列は、`unpackVal` が値にしないものも ASCII-8BIT の String にする。 -/
def unpackValO (x : UnpackItem) (st : St) : Outcome Value :=
  match unpackVal x, x with
  | .ok v, _ => (.ok v, st)
  | .error _, .bin xs => allocO "String" (.byteStr .binary xs) st
  | .error e, _ => (.error e, st)

/-- `unpack(t)`（バイト `bs` から。docs/decisions/2026-12-24-byte-literals.md）。 -/
def unpackO (bs : List Nat) (t : String) (st : St) : Outcome Value :=
  match unpackRun bs (strBytes t) with
  | (_, some e) => (.error (unpackErrE e), st)
  | (xs, none) =>
    let r := xs.foldl (fun (acc : Outcome (List Value)) x =>
      bindO acc (fun vs st1 => bindO (unpackValO x st1) (fun v st2 => (.ok (v :: vs), st2)))) (.ok [], st)
    bindO r (fun vs st1 => allocO "Array" (.arr vs.reverse) st1)

/-- `unpack1(t)`（`strUnpack1E` と同じ取り出し方）。 -/
def unpack1O (bs : List Nat) (t : String) (st : St) : Outcome Value :=
  let (xs, e) := unpackRun bs (strBytes t)
  match xs.find? (· != .pad), e with
  | some x, _ => unpackValO x st
  | none, some e => (.error (unpackErrE e), st)
  | none, none => (.ok .nil, st)

/-- バイト列の String `a`（エンコーディング `e`、バイト `bs`）への組み込みのメソッドの呼び出し。引数の書き換えできる String は
中身にしてある（`strDeref`）。 -/
def byteStrSendO (h : Heap) (a : Nat) (e : StrEnc) (bs : List Nat) (f : String) (vs : List Value) (st : St) :
    Outcome Value :=
  let broken := e == .utf8 && (bytesUtf8? bs).isNone
  match f, vs with
  | "valid_encoding?", [] => (.ok (.bool !broken), st)
  | "bytesize", [] => (.ok (.int bs.length), st)
  | "length", [] | "size", [] => (.ok (.int (if e == .utf8 then (u8Pieces bs).length else bs.length)), st)
  | "ascii_only?", [] => (.ok (.bool (bs.all (· < 128))), st)
  | "bytes", [] => allocO "Array" (.arr (bs.map (fun (b : Nat) => Value.int b))) st
  | "getbyte", [.int i] =>
    let j : Int := if i < 0 then i + bs.length else i
    (.ok (if 0 ≤ j ∧ j < bs.length then .int (bs.getD j.toNat 0) else .nil), st)
  | "byteslice", [.int i] =>
    match bytesSlice1 bs i with
    | some r => mkBytesO e r st
    | none => (.ok .nil, st)
  | "byteslice", [.int i, .int l] =>
    match bytesSlice2 bs i l with
    | some r => mkBytesO e r st
    | none => (.ok .nil, st)
  | "b", [] | "dup", [] => allocO "String" (.byteStr (if f = "b" then .binary else e) bs) st
  | "encoding", [] => (.ok (encodingVal e.name), st)
  | "inspect", [] => (.ok (.str (bytesInspect e bs)), st)
  | "eql?", [w] => liftE st ((byteEqE h (.ref "String" a) w).map .bool)
  | "force_encoding", [.str n] =>
    match StrEnc.ofName? n with
    | some e' =>
      let o := match e', bytesUtf8? bs with
        | .utf8, some t => HeapObj.strBuf t
        | _, _ => .byteStr e' bs
      (.ok (.ref "String" a), st.setHeap a o)
    | none => (.error (.outOfModel s!"String#force_encoding({n})"), st)
  -- `scrub`: ASCII-8BIT はいつも正しいので同じ中身の新しい String。UTF-8 は正しくない部分を置き換える（既定は U+FFFD）
  | "scrub", [] | "scrub", [.str _] =>
    match e with
    | .binary => allocO "String" (.byteStr .binary bs) st
    | .utf8 =>
      let rep := match vs with
        | [.str r] => strBytes r
        | _ => [0xEF, 0xBF, 0xBD]
      match bytesUtf8? (scrubBytes rep bs) with
      | some t => (.ok (.str t), st)
      | none => (.error (.outOfModel "String#scrub that leaves invalid bytes"), st)
  -- `=~` の右が String なら、受け手を読む前に TypeError（CRuby の rb_str_match）
  | "%tilde", [.str _] | "%tilde", [.ref "String" _] => (.error (.exc "TypeError" "type mismatch: String given"), st)
  | "codepoints", [] | "ord", [] =>
    if f = "ord" then match u8Pieces bs with
      | .inl c :: _ => (.ok (.int c.toNat), st)
      | _ => (.error (.exc "ArgumentError" "invalid byte sequence in UTF-8"), st)
    else (.error (.exc "ArgumentError" "invalid byte sequence in UTF-8"), st)
  | "unpack", [.str t] => unpackO bs t st
  | "unpack1", [.str t] => unpack1O bs t st
  | "to_sym", [] | "intern", [] =>
    if e = .binary ∧ bs.all (· < 128) then (.ok (.sym (String.ofList (bs.map Char.ofNat))), st)
    else if broken then (.error (.exc "EncodingError" s!"invalid symbol in encoding UTF-8 :{bytesInspect e bs}"), st)
    else (.error (.outOfModel s!"String#{f} of a byte String"), st)
  | f, vs =>
    if broken && byteBadArgsOk f vs then
      if byteBadSeqNames.contains f then (.error (.exc "ArgumentError" "invalid byte sequence in UTF-8"), st)
      else if byteBadInputNames.contains f then (.error (.exc "ArgumentError" "input string invalid"), st)
      else if byteBadCompatNames.contains f then
        (.error (.exc "Encoding::CompatibilityError" "invalid byte sequence in UTF-8"), st)
      else (.error (.outOfModel s!"String#{f} of a byte String"), st)
    -- docs/decisions/2026-12-22-unicode-normalize.md: ASCII-8BIT の文字列は、中身と引数の値によらずエンコーディングの例外
    else if e == .binary && ["unicode_normalize", "unicode_normalize!", "unicode_normalized?"].contains f && vs.length ≤ 1 then
      (.error (.exc "Encoding::CompatibilityError" "Unicode Normalization not appropriate for ASCII-8BIT"), st)
    else (.error (.outOfModel s!"String#{f} of a byte String"), st)

/-- 写し（`mapBytes?`）で `.str` のメソッドを使う、ASCII-8BIT の文字列のメソッド。 -/
def byteMapBinNames : List String :=
  ["[]", "slice", "reverse", "upcase", "downcase", "capitalize", "swapcase", "strip", "lstrip", "rstrip", "chomp", "chop", "squeeze", "chr",
   "ljust", "rjust", "center", "delete", "tr", "tr_s", "delete_prefix", "delete_suffix", "chars", "split", "lines", "partition",
   "rpartition", "sub", "gsub", "index", "rindex", "include?", "start_with?", "end_with?", "count", "empty?", "casecmp", "casecmp?",
   "to_i", "to_f", "hex", "oct"]

/-- 写しで `.str` のメソッドを使う、壊れた UTF-8 の文字列のメソッド（例外になるものは `byteStrSendO`）。 -/
def byteMapBadNames : List String :=
  ["[]", "slice", "reverse", "chomp", "chop", "chr", "ljust", "rjust", "center", "delete_prefix", "delete_suffix", "chars", "sub", "gsub",
   "index", "include?", "start_with?", "end_with?", "empty?", "lstrip", "partition", "to_i", "to_f", "hex", "oct"]

/-- 壊れた UTF-8 の文字列の、空白と NUL の次の文字が正しくないか。`lstrip`・`strip` はここで ArgumentError にする。 -/
def byteBadHead (bs : List Nat) : Bool :=
  match (u8Pieces bs).dropWhile (fun | .inl c => isRubySpace c || c == '\x00' | .inr _ => false) with
  | .inr _ :: _ => true
  | _ => false

/-- 壊れた UTF-8 の文字列 `bs` のメソッド `f` を、写しで計算してよい形か。CRuby の `chop` は最後の文字の始まりを前に探すので、終わりが
正しくないものは対象外。 -/
def byteMapBadOk (bs : List Nat) (f : String) : Bool :=
  byteMapBadNames.contains f && !(f == "chop" && (match (u8Pieces bs).getLast? with | some (.inr _) => true | _ => false))

/-- 引数に UTF-8 として正しくない文字列を含むか。 -/
def byteBadArg (h : Heap) (vs : List Value) : Bool :=
  vs.any fun v => match strView? h v with
    | some (.utf8, cs) => (bytesUtf8? cs).isNone
    | _ => false

/-- 写しで計算するときの引数: 数と数の Range はそのまま、文字列は受け手のエンコーディングのまま合わせられるものだけ
（ASCII だけか、受け手と同じエンコーディング）。ほかは `none`。 -/
def byteMapArg? (h : Heap) (e : StrEnc) (v : Value) : Option Value :=
  match v with
  | .int _ | .range _ _ _ | .frange _ _ _ => some v
  | v =>
    match strView? h v with
    | some (f, cs) => if e = f ∨ bytesAscii cs then (mapBytes? f cs).map .str else none
    | none => none

/-- 写しの文字列を、エンコーディング `e` のバイト列の新しい String に戻す。 -/
def byteUnmapO (e : StrEnc) (t : String) (st : St) : Outcome Value := mkBytesO e (unmapBytes t) st

/-- 写しの文字列の並びを順に戻す。文字列でない要素があれば `none`。 -/
def byteUnmapAll (e : StrEnc) : List Value → St → Option (List Value × St)
  | [], st => some ([], st)
  | .str t :: vs, st =>
    match byteUnmapO e t st with
    | (.ok v, st1) => (byteUnmapAll e vs st1).map fun (ws, st2) => (v :: ws, st2)
    | _ => none
  | _ :: _, _ => none

/-- 写しで計算した結果を戻す: 文字列と、文字列の新しい配列はバイト列に、数・真偽値・nil はそのまま。 -/
def byteBackO (e : StrEnc) (f : String) (st0 : St) (r : Outcome Value) : Outcome Value :=
  match r with
  | (.ok (.str t), st) => byteUnmapO e t st
  | (.ok (.ref "Array" a), st) =>
    match (arrGet st.heap a).bind (fun xs => byteUnmapAll e xs st) with
    | some (ys, st1) => (.ok (.ref "Array" a), st1.setHeap a (.arr ys))
    | none => (.error (.outOfModel s!"String#{f} of a byte String"), st0)
  | (.ok (.int n), st) => (.ok (.int n), st)
  | (.ok (.float x), st) => (.ok (.float x), st)
  | (.ok (.bool b), st) => (.ok (.bool b), st)
  | (.ok .nil, st) => (.ok .nil, st)
  | _ => (.error (.outOfModel s!"String#{f} of a byte String"), st0)

/-- バイト列の String の文字（壊れた所は1バイト）を、それぞれ新しい String にしたもの。 -/
def byteCharItems (a : Nat) (st : St) : Option (List Value × St) :=
  match byteGet st.heap a with
  | some (e, bs) => (mapBytes? e bs).bind fun s => byteUnmapAll e (s.toList.map fun c => .str (String.singleton c)) st
  | none => none

/-- `byteMutO` が書き換えるメソッド。 -/
def byteMutNames : List String := ["%utf8", "<<", "concat", "append_as_bytes", "setbyte", "replace", "clear", "prepend", "scrub!"]

/-- バイト列の String への組み込みのメソッドの呼び出し（`strRefSendO` から）: 書き換えるものは `byteMutO`、文字の操作は写しで `.str` のメソッドを
使い、ほかは `byteStrSendO`。リテラル（凍結の印つき）を書き換えるのは意味論の対象外。 -/
def byteSendMainO (mode : IntMode) (a : Nat) (e : StrEnc) (bs : List Nat) (f : String)
    (vs : List Value) (st : St) : Outcome Value :=
  let oom : Outcome Value := (.error (.outOfModel s!"String#{f} of a byte String"), st)
  if isFrozenAt st.heap a = true ∧ (f = "force_encoding" ∨ byteMutNames.contains f) then
    if isByteLit st.heap a then (.error (.outOfModel s!"String#{f} on a String literal"), st)
    else match ((match f, vs with
        | "force_encoding", [.str _] => (.ok .nil, st)
        | _, _ => byteMutO false a e bs f vs (.outOfModel s!"String#{f} of a byte String") st) : Outcome Value) with
      -- 引数が正しければ、書き換えるものがなくても FrozenError
      | (.ok _, _) => (.error (frozenErr st.heap (.ref "String" a)), st)
      | _ => (.error (.outOfModel s!"String#{f} on a frozen String with arguments that do not modify it"), st)
  else if byteMutNames.contains f then byteMutO false a e bs f vs (.outOfModel s!"String#{f} of a byte String") st
  else if f = "%str_new" ∧ vs.isEmpty then allocO "String" (.byteStr e bs) st
  else if f = "<=>" then
    match vs with
    | [w] => match strView? st.heap w with
      | some (g, cs) =>
        if bytesCmp bs cs = 0 ∧ (encJoin e bs g cs).isNone then oom else (.ok (.int (bytesCmp bs cs)), st)
      | none => oom
    | _ => oom
  else if e = .binary ∧ f = "codepoints" ∧ vs.isEmpty then allocO "Array" (.arr (bs.map (fun (b : Nat) => Value.int b))) st
  else if e = .binary ∧ f = "ord" ∧ vs.isEmpty then
    match bs with
    | b :: _ => (.ok (.int b), st)
    | [] => (.error (.exc "ArgumentError" "empty string"), st)
  else if e = .utf8 ∧ (f = "lstrip" ∨ f = "strip") ∧ vs.isEmpty ∧ byteBadHead bs = true then
    (.error (.exc "ArgumentError" "invalid byte sequence in UTF-8"), st)
  -- 正しくない UTF-8 の文字列は、どこにも見つからない（CRuby の `rb_str_index` の `is_broken_string(sub)`）
  else if e = .utf8 ∧ byteBadArg st.heap vs = true ∧ (f = "include?" ∨ f = "index") ∧ vs.length = 1 then
    (.ok (if f = "index" then .nil else .bool false), st)
  else if e = .utf8 ∧ byteBadArg st.heap vs = true ∧ ["chomp", "partition", "sub", "gsub", "index", "delete_prefix", "delete_suffix"].contains f then oom
  else if (if e = .binary then byteMapBinNames.contains f else byteMapBadOk bs f) then
    match mapBytes? e bs, vs.mapM (byteMapArg? st.heap e) with
    | some s, some ws => byteBackO e f st (strSendO mode (fun g _ st => (.error (.outOfModel s!"{g} of a byte String"), st)) s f ws st)
    | _, _ => byteStrSendO st.heap a e bs f vs st
  else byteStrSendO st.heap a e bs f vs st

/-- 配列の要素のうち書き換えのない文字列を、番地 `n` からの書き換えできる新しい String にしたものと、その中身。 -/
def freshPieces (n : Nat) : List Value → List Value × List HeapObj
  | [] => ([], [])
  | .str t :: vs => let (ys, os) := freshPieces (n + 1) vs; (.ref "String" n :: ys, .strBuf t :: os)
  | v :: vs => let (ys, os) := freshPieces n vs; (v :: ys, os)

/-- `byteSendMainO` に、`%fresh("g", ...)`（`g` の結果を書き換えできる新しい String にする）を足したもの。 -/
def byteSendO (mode : IntMode) (a : Nat) (e : StrEnc) (bs : List Nat) (f : String)
    (vs : List Value) (st : St) : Outcome Value :=
  match f, vs with
  | "%fresh", .str g :: ws =>
    match byteSendMainO mode a e bs g ws st with
    | (.ok (.str t), st1) => allocO "String" (.strBuf t) st1
    | (.ok (.ref "Array" b), st1) =>
      let (ys, os) := freshPieces st1.heap.length ((arrGet st1.heap b).getD [])
      (.ok (.ref "Array" b), { st1 with heap := st1.heap.set b (.arr ys) ++ os })
    | r => r
  | f, vs => byteSendMainO mode a e bs f vs st

/-- 凍結した String を書き換えるメソッド `f`（`strOwnNames` のうち `%mut` は書き換えない）。引数が正しければ、書き換えるものがなくても
FrozenError（CRuby の `str_modify_keep_cr`）。`delete!`・`tr!`・`tr_s!` は空の文字列なら先に nil を返す。 -/
def strFrozenO (a : Nat) (s f : String) (run : St → Outcome Value) (st : St) : Outcome Value :=
  if f = "%mut" then run st
  else match run { st with heap := heapThaw st.heap } with
    | (.ok w, _) =>
      if s = "" ∧ (f = "delete!" ∨ f = "tr!" ∨ f = "tr_s!") then (.ok w, st) else (.error (frozenErr st.heap (.ref "String" a)), st)
    | _ => (.error (.outOfModel s!"String#{f} on a frozen String with arguments that do not modify it"), st)

/-- 書き換えできる String（番地 `a`）への呼び出し。`+s` は自分、`strOwnNames` は `strOwnO`。String を開いて足したメソッドは
自分（参照）を `self` にして呼ぶ。ほかの組み込みのメソッドは、自分と引数をいまの中身にして `.str` と同じに呼ぶ。 -/
def strRefSendO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (a : Nat) (f : String)
    (vs : List Value) (st : St) : Outcome Value :=
  -- `+s`・`s.to_s`・`s.to_str` は自分（`to_s` は新しい String を作らない。docs/decisions/2026-12-07-fresh-strings.md）
  if (f = "+@" ∨ f = "to_s" ∨ f = "to_str") ∧ vs.isEmpty then
    -- 凍結した String の `+s` は凍結していない複製
    match f, strGet st.heap a, strGetF st.heap a with
    | "+@", none, some s => allocO "String" (.strBuf s) st
    | "+@", none, none => match st.heap[a]? with
      | some (.frozen _ _) => match byteGet st.heap a with
        | some (e, bs) => allocO "String" (.byteStr e bs) st
        | none => (.ok (.ref "String" a), st)
      | _ => (.ok (.ref "String" a), st)
    | _, _, _ => (.ok (.ref "String" a), st)
  -- `s.%fresh("to_s")` も自分
  else if f = "%fresh" ∧ vs = [.str "to_s"] then (.ok (.ref "String" a), st)
  -- ブロックなしの `gsub(pat)`・`gsub!(pat)` は Enumerator（受け手の参照を覚え、回すときのいまの中身を読む。`strMutBlkO`）
  else if (f = "gsub" ∨ f = "gsub!") ∧ vs.length = 1 then
    if f = "gsub!" ∧ isFrozenAt st.heap a = true then (.error (frozenErr st.heap (.ref "String" a)), st) else
    inv (methodKey "String" (if f = "gsub" then strGsubEnumrName else strGsubBangEnumrName)) (.ref "String" a :: vs) st
  else if f = "split" ∨ f = "chars" ∨ f = "<=>" ∨ isBuiltinMethod "String" f ∨ f = "%fresh" then
    match strGet st.heap a with
    | none =>
      match strGetF st.heap a with
      -- 凍結した String（docs/decisions/2026-12-22-freeze.md）
      | some s =>
        if strOwnNames.contains f then
          strFrozenO a s f (fun st => strOwnO a s f vs (vs.map (strDeref st.heap)) st) st
        else strSendO mode inv s f (vs.map (strDeref st.heap)) st
      | none =>
      match byteGet st.heap a with
      | some (e, bs) => byteSendO mode a e bs f (vs.map (strDeref st.heap)) st
      | none =>
      -- バイトの決まらない ASCII-8BIT の String（`Marshal.dump` の結果）は意味論の対象外
      match binGet st.heap a with
      | some _ => (.error (.outOfModel s!"String#{f} of the result of Marshal.dump whose bytes are not determined"), st)
      | none => (.error danglingError, st)
    | some s =>
      -- `strUnlock`: 読んでいる途中の String なら、書き換えなかった（`upcase!` などが nil を返した）ときも、書き換えようとした印を残す
      if strOwnNames.contains f then strOwnO a s f vs (vs.map (strDeref st.heap)) (strUnlock st a)
      else strSendO mode inv s f (vs.map (strDeref st.heap)) st
  -- ブロックなしの `each_line`・`each_char`・`upto` は Enumerator（受け手の参照を覚え、回すときに中身を写して読む。CRuby の
  -- `rb_str_enumerate_lines`・`rb_str_enumerate_chars` も回すときの中身の複製を読み、`rb_str_upto_each` は始まりを複製する。
  -- docs/decisions/2026-12-16-struct-regexp-string-rest.md、2026-12-16-struct-string-more.md）
  else if isReservedOpen "String" f = true ∧ strRefEnumrNames.contains f = false then
    (.error (.outOfModel s!"String#{f} without a block on a mutable String"), st)
  else inv (methodKey "String" f) (.ref "String" a :: vs) st

/-- ユーザーのクラスのオブジェクトか（組み込みのクラスの値でも、組み込みのクラスの参照でもない）。 -/
def Value.isUserObj : Value → Bool
  | .obj c _ | .ref c _ => !builtinClassNames.contains c
  | _ => false

/-- 要素がどれもユーザーのクラスのオブジェクトの（空でない）配列への、引数のない呼び出しか。CRuby の `min`・`max`・`sort` は
このとき要素の `<=>` を呼ぶ（`ary_min_generic`・`sort_2`）。 -/
def objCmpRoute (vs : List Value) : Option (List Value) → Bool
  | some xs => vs.isEmpty && !xs.isEmpty && xs.all Value.isUserObj
  | none => false

/-- `Array#sort` が呼ぶ `x <=> y`（`%obj_cmp`）の結果 `r` を、呼ぶ前の状態 `st` と比べる。出力かヒープが変わったら、
例外や `break` などで抜けたら意味論の対象外（CRuby で呼ぶ組と順は libc で決まるので）。fuel 切れはそのまま。 -/
def pureCmpO (r : Outcome Value) (st : St) : Outcome Value :=
  match r with
  | (.ok v, st2) =>
    if st2.out = st.out ∧ heapSame st.heap st2.heap = true then (.ok v, st2)
    else (.error (.outOfModel "Array#sort with a <=> that has a side effect"), st2)
  | (.error .outOfFuel, st2) => (.error .outOfFuel, st2)
  | (.error (.outOfModel m), st2) => (.error (.outOfModel m), st2)
  | (.error _, st2) => (.error (.outOfModel "Array#sort with a <=> that raises an exception or jumps"), st2)

/-- 配列への `%obj_cmp(x, y)`: `x <=> y` をユーザーのクラスのメソッドとして呼ぶ（`pureCmpO`）。 -/
def objCmpO (inv : String → List Value → St → Outcome Value) (vs : List Value) (st : St) : Outcome Value :=
  match vs with
  | [x, y] => pureCmpO (inv (methodKey x.className "<=>") [x, y] st) st
  | _ => (.error (.outOfModel "Array#%obj_cmp with a wrong number of arguments"), st)

/-- ユーザーのクラスのオブジェクトの配列への呼び出しを渡す `Array#%obj_*` の名前（`aryObjMethods`）。
- 引数なしの `min`・`max`・`sort`・`sort!`（`objCmpRoute`）
- Integer の引数1つの `min(n)`・`max(n)`（n が CRuby の「too big size」の上限 `LONG_MAX / 4` 以下のもの）
- `sort_by` が呼ぶ内部の `%sort_by`（キーの配列を渡す）: キーが2つ以上で、どれもユーザーのクラスのオブジェクト（受け手の要素は問わない）
（docs/decisions/2026-12-14-comparable-rest.md） -/
def objRouteName (h : Heap) (f : String) (vs : List Value) (xs : Option (List Value)) : Option String :=
  if objCmpRoute vs xs then some ("%obj_" ++ f)
  else match f, vs with
    | "min", [.int n] | "max", [.int n] =>
      if n ≤ 2305843009213693951 ∧ objCmpRoute [] xs = true then some ("%obj_" ++ f ++ "_n") else none
    | "%sort_by", [.ref "Array" k] =>
      match arrGet h k with
      | some ks => if 2 ≤ ks.length ∧ objCmpRoute [] (some ks) = true then some "%obj_sort_by" else none
      | none => none
    | _, _ => none

/-- 配列への `min`・`max`・`sort`・`sort!`・`%sort_by`・`%obj_cmp`。要素がどれもユーザーのクラスのオブジェクトなら（`objRouteName`）、
Enumerable の本体と同じ形の `Array#%obj_min` などに渡す（`aryObjMethods`）。ほかは `arraySendO`。 -/
def aryObjSendO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (a : Nat) (f : String)
    (vs : List Value) (st : St) : Outcome Value :=
  if f = "%obj_cmp" then objCmpO inv vs st
  else match objRouteName st.heap f vs (arrGet st.heap a) with
    | some g => inv (methodKey "Array" g) (.ref "Array" a :: vs) st
    | none => arraySendO mode a f vs st

/-! ### 要素の `==` を呼ぶ配列のメソッド（docs/decisions/2026-12-24-value-object-keys.md）

`include?`・`count(x)`・`delete(x)`・`rindex`・`assoc`・`rassoc` は、要素 `e` ごとに `rb_equal(e, x)`（同じオブジェクトなら真、違えば `e == x`）で比べる。
比べるものにユーザーのクラスのオブジェクトがあれば、`e == x` をメソッドの呼び出しとして順に行う（`arrSearchO`）。なければ `arraySendO`。 -/

@[simp] def isArrSearch : String → Bool
  | "include?" | "count" | "delete" | "rindex" | "assoc" | "rassoc" => true
  | _ => false

/-- `==` がメソッドの呼び出しになりうる値（組み込みのクラスでないヒープのオブジェクト）か。 -/
def eqMayCall : Value → Bool
  | .ref "Array" _ | .ref "Hash" _ | .ref "Set" _ | .ref "String" _ => false
  | .ref _ _ => true
  | _ => false

/-- 比べる値と、それに対応する要素の並び（`assoc`・`rassoc` は要素の配列の1つ目・2つ目、ほかは要素そのもの）。 -/
def arrSearchCands (h : Heap) (f : String) (xs : List Value) : List (Value × Value) :=
  let part (n : Nat) := xs.filterMap (fun x => match x with
    | .ref "Array" b => ((arrGetF h b).bind (·[n]?)).map (·, x)
    | _ => none)
  match f with
  | "assoc" => part 0
  | "rassoc" => part 1
  | _ => xs.map (fun x => (x, x))

/-- 番地 `a` の配列への `f(vs)` が、要素の `==` を呼びうるか。呼びうるなら、配列の中身と探す値。 -/
def arrSearchRoute (h : Heap) (a : Nat) (f : String) (vs : List Value) : Option (List Value × Value) :=
  match vs, arrGetF h a with
  | [x], some xs => if eqMayCall x || (arrSearchCands h f xs).any (fun p => eqMayCall p.1) then some (xs, x) else none
  | _, _ => none

/-- `rb_equal(e, x)`: 同じオブジェクトなら真、違えば `e == x`。NaN どうしは同じオブジェクトかどうかを決められない。 -/
def rbEqualO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (e x : Value) (st : St) : Outcome Value :=
  match e, x with
  | .float a, .float b => if a.isNaN && b.isNaN then (.error (.outOfModel "== that compares NaN objects by identity"), st)
      else binopD mode inv .eq e x st
  | _, _ => if eqMayCall e && decide (e = x) then (.ok (.bool true), st) else binopD mode inv .eq e x st

/-- 並び `ps` を順に `x` と比べ、等しいものの（要素, 位置）を集める。`first` なら最初の1つで止まる。`==` が配列（番地 `a`、中身 `xs`）を
書き換えたら対象外。 -/
def arrSearchRun (mode : IntMode) (inv : String → List Value → St → Outcome Value) (a : Nat) (xs : List Value) (x : Value) (first : Bool) :
    List ((Value × Value) × Nat) → St → Outcome (List (Value × Nat))
  | [], st => (.ok [], st)
  | ((e, y), i) :: r, st =>
    bindO (rbEqualO mode inv e x st) fun b st1 =>
      if arrGetF st1.heap a ≠ some xs then (.error (.outOfModel "== that changes the Array being searched"), st1)
      else if b.truthy then
        if first then (.ok [(y, i)], st1)
        else bindO (arrSearchRun mode inv a xs x first r st1) fun l st2 => (.ok ((y, i) :: l), st2)
      else arrSearchRun mode inv a xs x first r st1

/-- 見つかったものの並び `l` から、メソッド `f` の結果を作る。 -/
def arrSearchRes (a : Nat) (xs : List Value) (f : String) (l : List (Value × Nat)) (st : St) : Outcome Value :=
  match f with
  | "include?" => (.ok (.bool !l.isEmpty), st)
  | "count" => (.ok (.int l.length), st)
  | "rindex" => (.ok ((l.head?.map (fun p => Value.int p.2)).getD .nil), st)
  | "delete" =>
    if l.isEmpty then (.ok .nil, st)
    else match arrGet st.heap a with
      | some _ => (.ok ((l.getLast?.map (·.1)).getD .nil),
          st.setHeap a (.arr ((xs.zipIdx.filter (fun p => !(l.any (fun q => q.2 == p.2)))).map (·.1))))
      | none => (.error (.outOfModel "Array#delete on a frozen Array"), st)
  | _ => (.ok ((l.head?.map (·.1)).getD .nil), st)

/-- 配列への `isArrSearch` のメソッド。 -/
def arrSearchO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (a : Nat) (f : String) (vs : List Value) (st : St) :
    Outcome Value :=
  match arrSearchRoute st.heap a f vs with
  | some (xs, x) =>
    let ps := (arrSearchCands st.heap f xs).zipIdx
    let first := f != "count" && f != "delete"
    bindO (arrSearchRun mode inv a xs x first (if f = "rindex" then ps.reverse else ps) st) (arrSearchRes a xs f)
  | none => arraySendO mode a f vs st

/-- Proc を呼ぶメソッドの名前: `call` と、その別名の `[]`・`===`・`yield`（CRuby の proc.c の `proc_call`）。 -/
def procCallAlias (f : String) : Bool := f == "call" || f == "[]" || f == "===" || f == "yield"

/-- 番地 `a` の Proc が lambda か（`lambda?`）。合成・`curry` の Proc は作ったときに決めたもの。 -/
def procLambda? (h : Heap) (a : Nat) : Option Bool :=
  match h[a]? with
  | some (.proc lam _ _ _) | some (.procComp lam _ _) | some (.procCurry lam _ _ _) => some lam
  | _ => none

/-- `parameters` の1つの引数の行。`%` で始まる名前（`Hash#to_proc` の Proc の引数）は、CRuby の C の関数の Proc と同じく名前を出さない。 -/
def procParamRow (lam : Bool) (x : String) : List Value :=
  if x.startsWith "%" then [.sym (if lam then "req" else "opt")] else [.sym (if lam then "req" else "opt"), .sym x]

/-- Proc のメソッド（docs/decisions/2026-12-13-proc-compose-curry.md）。`call` と同じ `[]`・`===`・`yield`、自分を返す
`to_proc`、`lambda?`・`arity`・`parameters`、合成の `<<`・`>>`（引数は Proc だけ）、`curry`。
`proc { }` で作った Proc の引数はどれも必須の引数（`harness/ast.rb` がほかの形を読まない）なので、`arity` は引数の数、
`parameters` は lambda なら `[:req, :x]`、proc なら `[:opt, :x]` の並び。合成・`curry` の Proc は CRuby では C の関数の Proc で、
`arity` は -1、`parameters` は `[[:rest]]`、`curry` の引数の数は 0（必須の引数がない）。 -/
def procSendO (inv : String → List Value → St → Outcome Value) (a : Nat) (f : String) (vs : List Value) (st : St) :
    Outcome Value :=
  if procCallAlias f then inv procCallName (.ref "Proc" a :: vs) st
  else
    match f, vs, st.heap[a]? with
    | "to_proc", [], _ => (.ok (.ref "Proc" a), st)
    -- `eql?` は `==` と同じ（`proc { }` を書いた場所と環境が同じものだけ等しい。意味論では同じ番地のものだけ）
    | "eql?", [w], _ => (.ok (.bool (w == .ref "Proc" a)), st)
    | "lambda?", [], _ =>
      match procLambda? st.heap a with
      | some lam => (.ok (.bool lam), st)
      | none => (.error danglingError, st)
    | "arity", [], some (.proc _ ps _ _) => (.ok (.int ps.length), st)
    | "arity", [], some (.procComp ..) | "arity", [], some (.procCurry ..) => (.ok (.int (-1)), st)
    | "parameters", [], some (.proc lam ps _ _) =>
      allocRowsO (ps.map fun x => procParamRow lam x) st
    | "parameters", [], some (.procComp ..) | "parameters", [], some (.procCurry ..) => allocRowsO [[.sym "rest"]] st
    | "<<", [.ref "Proc" b], _ =>
      match procLambda? st.heap b with
      | some lam => allocO "Proc" (.procComp lam (.ref "Proc" b) (.ref "Proc" a)) st
      | none => (.error danglingError, st)
    | ">>", [.ref "Proc" b], _ =>
      match procLambda? st.heap a with
      | some lam => allocO "Proc" (.procComp lam (.ref "Proc" a) (.ref "Proc" b)) st
      | none => (.error danglingError, st)
    | "curry", [], some (.proc lam ps _ _) => allocO "Proc" (.procCurry lam ps.length (.ref "Proc" a) []) st
    | "curry", [], some (.procComp lam ..) | "curry", [], some (.procCurry lam ..) => allocO "Proc" (.procCurry lam 0 (.ref "Proc" a) []) st
    | "curry", [.int n], some (.proc lam ps _ _) =>
      -- lambda の引数の数は、もとの引数の数と同じでなければ ArgumentError（CRuby の rb_check_arity）
      if lam ∧ n ≠ ps.length then
        (.error (.exc "ArgumentError" s!"wrong number of arguments (given {n}, expected {ps.length})"), st)
      else allocO "Proc" (.procCurry lam n (.ref "Proc" a) []) st
    -- `o.instance_exec(vs, &p)` は `p.%exec(o, vs)`、`o.instance_exec(*xs, &p)` は `p.%exec_splat(o, xs)`（`harness/ast.rb`）
    | "%exec", s :: ws, _ => inv procCallName (selfMark s :: .ref "Proc" a :: ws) st
    -- トップレベルに書いたレシーバなしの `instance_exec(vs, &p)`。self は main で、`self` と `@x` は意味論の対象外（どのクラスの
    -- オブジェクトでもない印を self にする）
    | "%exec_main", ws, _ =>
      inv procCallName (selfMark (.ref homeClass st.heap.length) :: .ref "Proc" a :: ws) { st with heap := st.heap ++ [.home] }
    | "%exec_splat", [s, .ref "Array" b], _ =>
      match arrGet st.heap b with
      | some ws => inv procCallName (selfMark s :: .ref "Proc" a :: ws) st
      | none => (.error danglingError, st)
    | _, _, _ => (.error (.outOfModel s!"Proc#{f} is not in the semantics"), st)

/-- レシーバつきの呼び出し `v.f(vs)`。値オブジェクトならクラスのインスタンスメソッド `C#f` を、
レシーバを1つ目の引数にして呼ぶ（`inv`）。それ以外は組み込みのメソッド（`evalSend`）。 -/
def dispatchO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (v : Value) (f : String)
    (vs : List Value) (st : St) : Outcome Value :=
  match v with
  | .obj c fs =>
    -- `%alloc` は、ヒープに置くクラスの initialize の先頭で、作りかけの値オブジェクトをヒープに移す。
    -- `%` を含む名前は Ruby のメソッド名にならないので、Ruby のプログラムからは呼べない
    if f = allocName then allocO c (.fields fs) st
    else if f = "initialize" then (.error initPrivate, st) else inv (methodKey c f) (v :: vs) st
  | .ref c a =>
    -- 組み込みのメソッドが扱わない Enumerable のメソッドは、Enumerable の本体（`builtinEnumTable`）
    if c = "Array" then
      (if enumFallback "Array" f false then inv (methodKey "Array" f) (v :: vs) st
       -- ユーザーのクラスのオブジェクトの配列の `min`・`max`・`sort`（`aryObjSendO`）
       else if f = "min" ∨ f = "max" ∨ f = "sort" ∨ f = "sort!" ∨ f = "%sort_by" ∨ f = "%obj_cmp" then aryObjSendO mode inv a f vs st
       else if isArrSearch f then arrSearchO mode inv a f vs st
       else arraySendO mode a f vs st)
    else if c = "Hash" then (if enumFallback "Hash" f false then inv (methodKey "Hash" f) (v :: vs) st else if ownKeyArg st.heap vs then hashOwnKeyO inv a f vs st else hashSendO a f vs st)
    else if c = "Proc" then procSendO inv a f vs st
    -- 書き換えできる String
    else if c = "String" then strRefSendO mode inv a f vs st
    -- すでにヒープにあるオブジェクトの `%alloc`（継承したクラスの initialize が2度移そうとしたとき）は何もしない
    else if f = allocName then (.ok v, st)
    else if f = "initialize" then (.error initPrivate, st) else inv (methodKey c f) (v :: vs) st
  | .str s =>
    -- ヒープに置くものを作る String のメソッド（`split`・`chars` は配列、`dup`・`%str_new` は書き換えできる String）。
    -- ほかは `evalSend`（引数の書き換えできる String は読まない。`evalSend` の多くの場合が対象外にする）
    -- Hash で置き換える `sub`・`gsub` も Hash を読むので `strAllocO`（docs/decisions/2026-12-13-regexp-more.md）
    if f = "split" ∨ f = "chars" ∨ f = "dup" ∨ f = "%str_new" ∨ strArrNames.contains f ∨ reHashArgs f vs then
      strAllocO s f vs st
    -- ブロックなしの `gsub(pat)` は Enumerator（`strGsubEnumrM`。`strSendO` と同じ）
    else if f = "gsub" ∧ vs.length = 1 then inv (methodKey "String" strGsubEnumrName) (v :: vs) st
    else primSendO mode inv v f vs st
  -- Range の Enumerable のメソッド
  -- 数の引数をとる `min(n)`・`max(n)` は Range の本体（`rangeMinM`・`rangeMaxM`。docs/decisions/2026-12-13-range-minmax-n.md）
  | .range _ _ _ => if enumFallback "Range" f false || rangeNArg f vs then inv (methodKey "Range" f) (v :: vs) st else primSendO mode inv v f vs st
  -- Float の Range も同じ（Enumerable の本体は `each` で TypeError になる。`frangeFallback`）
  -- String の Range のブロックなしの `step` は Enumerator（ArithmeticSequence でない）なので本体に渡さない
  | .frange lo hi _ =>
    if frangeFallback hi f && !(lo.isStr && f = "step") then inv (methodKey "Range" f) (v :: vs) st
    -- その `step` は Enumerator を作る `strStepEnumrM`
    else if lo.isStr && f = "step" then inv (methodKey "Range" strStepName) (v :: vs) st
    else primSendO mode inv v f vs st
  -- nil の `to_a`・`to_h` と Kernel の変換関数（`nilConvO`）
  | .nil =>
    if f = "to_a" ∨ f = "to_h" ∨ f = "%conv" then
      if f = "%conv" then convO mode inv vs st else nilConvO mode f vs st
    else primSendO mode inv .nil f vs st
  | _ => primSendO mode inv v f vs st

/-- レシーバの値 `v` でメソッド `f` を呼ぶと、メソッド表のどの名前のメソッドを呼ぶか（ユーザー定義のクラスのオブジェクトのときだけ。
組み込みのクラス・`initialize`・`%alloc` は `none`）。`decide` で計算できる。
`dispatchO` と同じ場合分けで、`bin/spinelean` の文ごとの仕様が使う。意味論の定義には使わない。 -/
def userTarget : Value → String → Option String
  | .obj c _, f => if f = allocName ∨ f = "initialize" then none else some (methodKey c f)
  | .ref c _, f =>
    if c = "String" then
      (if f = "split" ∨ f = "chars" ∨ f = "<=>" ∨ isBuiltinMethod "String" f ∨ isReservedOpen "String" f ∨ f = "%fresh" then none
       else some (methodKey "String" f))
    else if c = "Array" ∨ c = "Hash" ∨ c = "Proc" ∨ f = allocName ∨ f = "initialize" then none else some (methodKey c f)
  -- 組み込みのクラスを開いて足したメソッド
  | .int _, f => if isBuiltinMethod "Integer" f ∨ f = "<=>" ∨ f = "%fresh" then none else some (methodKey "Integer" f)
  | .float _, f => if isBuiltinMethod "Float" f ∨ f = "<=>" ∨ f = "%fresh" then none else some (methodKey "Float" f)
  | .str _, f =>
    if f = "split" ∨ f = "chars" ∨ isBuiltinMethod "String" f ∨ f = "<=>" ∨ f = "%fresh" then none else some (methodKey "String" f)
  | _, _ => none

@[simp] theorem dispatchO_int (mode : IntMode) (inv : String → List Value → St → Outcome Value) (n : Int)
    (f : String) (vs : List Value) (st : St) (hb : isBuiltinMethod "Integer" f = true) :
    dispatchO mode inv (.int n) f vs st = liftE st (evalSend mode (.int n) f vs) := by
  simp only [dispatchO, primSendO, Value.className, hb, ite_true]
/-- Integer を開いて足したメソッド。 -/
theorem dispatchO_int_open (mode : IntMode) (inv : String → List Value → St → Outcome Value) (n : Int)
    (f : String) (vs : List Value) (st : St) (hb : isBuiltinMethod "Integer" f = false) (hf : (f = "<=>") = False)
    (hfr : (f = "%fresh") = False := by simp) :
    dispatchO mode inv (.int n) f vs st = inv (methodKey "Integer" f) (.int n :: vs) st := by
  simp only [dispatchO, primSendO, Value.className, hb, hf, hfr, Bool.false_eq_true, ite_false]
@[simp] theorem dispatchO_float (mode : IntMode) (inv : String → List Value → St → Outcome Value) (x : Float.Model)
    (f : String) (vs : List Value) (st : St) (hb : isBuiltinMethod "Float" f = true) :
    dispatchO mode inv (.float x) f vs st = liftE st (evalSend mode (.float x) f vs) := by
  simp only [dispatchO, primSendO, Value.className, hb, ite_true]
@[simp] theorem dispatchO_bool (mode : IntMode) (inv : String → List Value → St → Outcome Value) (b : Bool)
    (f : String) (vs : List Value) (st : St) (hf : (f = "<=>") = False) :
    dispatchO mode inv (.bool b) f vs st = liftE st (evalSend mode (.bool b) f vs) := by
  simp only [dispatchO, primSendO, hf, ite_false]
@[simp] theorem dispatchO_nil (mode : IntMode) (inv : String → List Value → St → Outcome Value)
    (f : String) (vs : List Value) (st : St) (hf : (f = "<=>") = False) (ha : (f = "to_a") = False)
    (hh : (f = "to_h") = False) (hc : (f = "%conv") = False) :
    dispatchO mode inv .nil f vs st = liftE st (evalSend mode .nil f vs) := by
  simp only [dispatchO, primSendO, hf, ha, hh, hc, or_self, ite_false]
/-- String の組み込みのメソッド（書き換えできる String のメソッド `strOwnNames` でなく、引数に書き換えできる String がないとき）。 -/
@[simp] theorem dispatchO_str (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String)
    (f : String) (vs : List Value) (st : St) (h1 : (f = "split") = False) (h2 : (f = "chars") = False)
    (hb : isBuiltinMethod "String" f = true) (h3 : (f = "dup") = False := by simp)
    (h4 : (f = "%str_new") = False := by simp) (h5 : strArrNames.contains f = false := by decide)
    (h6 : reHashArgs f vs = false := by simp) (h7 : (f = "gsub") = False := by simp) :
    dispatchO mode inv (.str s) f vs st = liftE st (evalSend mode (.str s) f vs) := by
  simp only [dispatchO, primSendO, Value.className, h1, h2, h3, h4, h5, h6, h7, hb, or_self, false_and, Bool.false_eq_true,
    ite_false, ite_true]
/-- 配列を作る String のメソッド。 -/
theorem dispatchO_str_alloc (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String)
    (f : String) (vs : List Value) (st : St) (h : f = "split" ∨ f = "chars") :
    dispatchO mode inv (.str s) f vs st = strAllocO s f vs st := by
  rcases h with rfl | rfl <;> simp [dispatchO]
/-- 書き換えできる String を作る String のメソッド（`dup`・`%str_new`）。 -/
theorem dispatchO_str_new (mode : IntMode) (inv : String → List Value → St → Outcome Value) (s : String)
    (f : String) (st : St) (h : f = "dup" ∨ f = "%str_new") :
    dispatchO mode inv (.str s) f [] st = allocO "String" (.strBuf s) st := by
  rcases h with rfl | rfl <;> simp [dispatchO, strAllocO]

/-- `puts(vs)`。値オブジェクトを出力すると Ruby はアドレスを含む文字列（`#<C:0x...>`）を出すので、意味論の対象外。
Hash は `inspect` の文字列（`objToS?`）を1行として出す。
配列は要素ごとの行（入れ子は平らにする。`putsLinesTop?`）。ほかのオブジェクトは、これまでどおり対象外。 -/
def putsO (vs : List Value) (st : St) : Outcome Value :=
  if vs.any Value.isObj then
    match vs.mapM (fun v => if v.isObj then putsLinesTop? st.heap v else some [v.putsLine]) with
    | some ls => (.ok .nil, { st with out := (ls.flatten.map (· ++ "\n")).reverse ++ st.out })
    | none => (.error (.outOfModel "puts of an object (its to_s shows the address)"), st)
  else
    let lines := if vs.isEmpty then [""] else vs.map Value.putsLine
    (.ok .nil, { st with out := (lines.map (· ++ "\n")).reverse ++ st.out })

/-- 式展開。値オブジェクトを埋め込むのは `puts` と同じ理由で意味論の対象外。 -/
def interpO (vs : List Value) (st : St) : Outcome Value :=
  if vs.any Value.isObj then
    -- Hash は `inspect` の文字列を埋め込む（配列も）
    match vs.mapM (fun v => if v.isObj then objToS? st.heap v else some v.toS) with
    | some ss => (.ok (.str (String.join ss)), st)
    | none => byteJoinO false (vs.map (strDeref st.heap)) none (.outOfModel "interpolation of an object (its to_s shows the address)") st
  else (.ok (.str (interpStr vs)), st)

/-- `p` の値: 引数なしなら nil、1つならその値、2つ以上なら引数を並べた新しい配列（CRuby の `rb_f_p`）。 -/
def pResultO (vs : List Value) (st : St) : Outcome Value :=
  match vs with
  | [] => (.ok .nil, st)
  | [v] => (.ok v, st)
  | vs => allocO "Array" (.arr vs) st

/-- `p(vs)`（docs/decisions/2026-12-01-p.md）。それぞれの `inspect`（`inspectTop?`）を1行ずつ出してから、
`pResultO` の値を返す。`inspect` が意味論で定まらない値（値オブジェクト・Proc・非 ASCII の文字列、
それらを含む配列・Hash）があれば、何も出さずに意味論の対象外にする。 -/
def pO (vs : List Value) (st : St) : Outcome Value :=
  match vs.mapM (inspectTop? st.heap) with
  | some ls => pResultO vs { st with out := (ls.map (· ++ "\n")).reverse ++ st.out }
  | none => (.error (.outOfModel "p of a value whose inspect is not in the semantics"), st)


/-! ### `p` が書くユーザーのクラスのオブジェクト（docs/decisions/2026-12-19-user-inspect.md）

`p` は値ごとに `inspect` を呼んで書く（CRuby の `rb_f_p`・`rb_inspect`）。配列・Hash・Struct の `inspect` は要素の `inspect` を呼び、
ユーザーのクラスのオブジェクトは、クラスに `inspect` があればそれを呼び、なければ既定の `Object#inspect`
（`#<C:0x… @a=1, @b=2>`。インスタンス変数の値も `inspect`）で書く。メソッドを呼ぶので、状態を渡しながら表示する（`showO`）。
ユーザーのクラスのオブジェクトを含まない値は、今までどおり `pO`（`inspectTop?`）。 -/

/-- 表示しているあいだに、表示している配列などをユーザーの `inspect` が書き換えた（意味論の対象外。CRuby は書き換えた後の要素を読む）。 -/
def showMutatedOom (st : St) : Outcome (List String) :=
  (.error (.outOfModel "p of a container changed by inspect while it is printed"), st)

/-- 値を順に表示する（状態を次へ渡す）。途中で失敗したらそこで止まる。値を1つ表示するたびに `keep` を確かめ、偽なら
（表示している配列などが書き換えられた）対象外。 -/
def mapShowO (keep : Heap → Bool) (g : Value → St → Outcome String) : List Value → St → Outcome (List String)
  | [], st => (.ok [], st)
  | x :: xs, st => bindO (g x st) (fun s st1 =>
      if keep st1.heap then bindO (mapShowO keep g xs st1) (fun ss st2 => (.ok (s :: ss), st2)) else showMutatedOom st1)

/-- Hash の組を順に表示する（キーは `gk`、値は `gv`。組の文字列はキーの部分と値をつないだもの）。キーと値を表示するたびに
`keep` を確かめる。 -/
def mapPairsShowO (keep : Heap → Bool) (gk gv : Value → St → Outcome String) : List (Value × Value) → St → Outcome (List String)
  | [], st => (.ok [], st)
  | (k, v) :: es, st =>
    bindO (gk k st) (fun sk st1 => if keep st1.heap then bindO (gv v st1) (fun sv st2 =>
      if keep st2.heap then bindO (mapPairsShowO keep gk gv es st2) (fun ss st3 => (.ok ((sk ++ sv) :: ss), st3))
      else showMutatedOom st2) else showMutatedOom st1)

/-- ユーザーの `inspect` の値を `p` が書く文字列にする（CRuby の `rb_inspect`）。ASCII の String だけ（ASCII でない文字は、
ロケールによって `rb_inspect` がエスケープする）。String でない値は `to_s` を呼ぶので意味論の対象外。 -/
def inspectResult? (h : Heap) : Value → Option String
  | .str s => if isAscii s then some s else none
  | .ref "String" a =>
    match strGetF h a with
    | some s => if isAscii s then some s else none
    | none =>
      -- バイト列の String（`"ok".b` など）も、ASCII のバイトだけなら同じ
      match byteGet h a with
      | some (_, bs) => if bs.all (· < 128) then some (String.ofList (bs.map Char.ofNat)) else none
      | none => none
  | _ => none

/-- `p` の表示が意味論で定まらない。 -/
def showOom (st : St) : Outcome String := (.error (.outOfModel "p of a value whose inspect is not in the semantics"), st)

/-- `p` が書く `inspect`。`inv` はメソッドの呼び出し（ユーザーの `inspect` と、内部の `%inspect`）。`stk` は表示している途中の
配列・Hash・オブジェクトの番地（`inspectV?` と同じ）。配列・Hash・オブジェクトの要素を表示しているあいだに、ユーザーの `inspect`
がその配列などを書き換えたら意味論の対象外（CRuby は書き換えた後の要素を読む）。自分を含むオブジェクトも対象外。
ユーザーのクラスのオブジェクト・配列・Hash・Struct でない値は `inspectV?`。fuel は入れ子の深さの上限で、尽きたら対象外。 -/
def showO (inv : String → List Value → St → Outcome Value) : Nat → List Nat → Value → St → Outcome String
  | 0, _, _, st => showOom st
  | fuel + 1, stk, v, st =>
    let pure? (st : St) : Outcome String :=
      match inspectV? st.heap (st.heap.length + 1) stk v with
      | some t => (.ok t, st)
      | none => showOom st
    -- ユーザーのクラスのオブジェクト（`a?` はヒープの番地。値オブジェクトなら none でインスタンス変数は `fs0`）
    let user (c : String) (a? : Option Nat) (fs0 : List (String × Value)) : Outcome String :=
      bindO (inv (methodKey c "%inspect") [v] st) (fun r st1 =>
        if r = inspectDefaultMark then
          match a? with
          | none =>
            let ivs := ivarsShown fs0
            bindO (mapShowO (fun _ => true) (showO inv fuel stk) (ivs.map (·.2)) st1) (fun ts st2 => (.ok (objInspectShown c ivs ts), st2))
          | some a =>
            if a ∈ stk then showOom st1 else
            match fieldsGetF st1.heap a with
            | none => (.error danglingError, st1)
            | some fs =>
              let ivs := ivarsShown fs
              bindO (mapShowO (fun h => decide (fieldsGetF h a = some fs)) (showO inv fuel (a :: stk)) (ivs.map (·.2)) st1)
                (fun ts st2 => (.ok (objInspectShown c ivs ts), st2))
        else
          match inspectResult? st1.heap r with
          | some t => (.ok t, st1)
          | none => showOom st1)
    match v with
    | .ref "Array" a =>
      if a ∈ stk then (.ok "[...]", st) else
      match arrGetF st.heap a with
      | none => (.error danglingError, st)
      | some xs =>
        bindO (mapShowO (fun h => decide (arrGetF h a = some xs)) (showO inv fuel (a :: stk)) xs st)
          (fun ts st1 => (.ok (arrBrackets ts), st1))
    | .ref "Hash" a =>
      if a ∈ stk then (.ok "{...}", st) else
      match hashGetF st.heap a with
      | none => (.error danglingError, st)
      | some (es, _, _) =>
        -- キーがユーザーのクラスのオブジェクトなら `inspect` の後ろに ` => `、ほかは `inspectV?` と同じ
        let gk (k : Value) (s : St) : Outcome String :=
          if k.userObj s.heap then bindO (showO inv fuel (a :: stk) k s) (fun t s' => (.ok (t ++ " => "), s'))
          else
            match (match k with
              | .ref "Set" b => (inspectV? s.heap (s.heap.length + 1) (a :: stk) (.ref "Set" b)).map (· ++ " => ")
              | .ref "Array" b => (inspectV? s.heap (s.heap.length + 1) (a :: stk) (.ref "Array" b)).map (· ++ " => ")
              | .ref "Hash" b => (inspectV? s.heap (s.heap.length + 1) (a :: stk) (.ref "Hash" b)).map (· ++ " => ")
              | .ref c b =>
                if (structMembersH s.heap c).isSome then (inspectV? s.heap (s.heap.length + 1) (a :: stk) (.ref c b)).map (· ++ " => ")
                else hashKeyShow? k
              | k => hashKeyShow? k) with
            | some t => (.ok t, s)
            | none => showOom s
        bindO (mapPairsShowO (fun h => decide ((hashGetF h a).map (·.1) = some es)) gk (showO inv fuel (a :: stk)) es st)
          (fun ts st1 => (.ok (hashBraces ts), st1))
    | .ref c a =>
      match structMembersH st.heap c with
      | some xs =>
        -- Struct・Data: `#<struct C a=1, b=nil>`（メンバーの値は `inspect`）
        if a ∈ stk then showOom st else
        match fieldsGetF st.heap a with
        | none => (.error danglingError, st)
        | some fs =>
          bindO (mapShowO (fun h => decide (fieldsGetF h a = some fs)) (showO inv fuel (a :: stk)) (xs.map (structField st.heap a)) st)
            (fun ts st1 => (.ok (structHead st1.heap c ++ c ++ " " ++ ", ".intercalate ((xs.zip ts).map (fun (x, t) => x ++ "=" ++ t)) ++ ">"), st1))
      | none => if userObjClass st.heap c then user c (some a) [] else pure? st
    | .obj c fs => if userObjClass st.heap c then user c none fs else pure? st
    | _ => pure? st

/-- `p` の表示の入れ子の深さの上限（ヒープの大きさに足す。値オブジェクトはヒープの外で入れ子になる）。 -/
def showDepth : Nat := 10000

/-- `p(vs)` の行を、値ごとに表示してすぐ書く（CRuby の `rb_f_p` は値ごとに `inspect` して書く）。 -/
def pLinesO (inv : String → List Value → St → Outcome Value) : List Value → St → Outcome Unit
  | [], st => (.ok (), st)
  | v :: vs, st =>
    bindO (showO inv (st.heap.length + showDepth) [] v st) (fun t st1 =>
      pLinesO inv vs { st1 with out := (t ++ "\n") :: st1.out })

/-- `p(vs)` の呼び出し（docs/decisions/2026-12-19-user-inspect.md）。どの値の `inspect` も `inspectTop?` で決まれば `pO`、
決まらなければ（ユーザーのクラスのオブジェクトを含むなど）値ごとに `showO` で表示して書く（`inv` はメソッドの呼び出し）。 -/
def pD (inv : String → List Value → St → Outcome Value) (vs : List Value) (st : St) : Outcome Value :=
  match vs.mapM (inspectTop? st.heap) with
  | some _ => pO vs st
  | none => bindO (pLinesO inv vs st) (fun _ st1 => pResultO vs st1)

/-- `print` が書くオブジェクトの `to_s`: `objToS?` と、ユーザーのクラスのオブジェクトの `Object#to_s`（`#<C:0x…>`。
出力にだけ書くので、アドレスの代わりの文字列でよい。docs/decisions/2026-12-19-user-inspect.md）。ASCII-8BIT の String は
`puts` と同じく中身が正しい UTF-8 ならそのバイトを書く（`objToS?` は式展開と共有するので ASCII だけ）。 -/
def printToS? (h : Heap) (v : Value) : Option String :=
  match objToS? h v with
  | some s => some s
  | none =>
    match v with
    | .ref "String" a => byteText? h a
    | .ref c _ | .obj c _ => if userObjClass h c then some (objToSShown c) else none
    | _ => none

/-- `print(vs)`（docs/decisions/2026-12-03-format-print.md）。それぞれの `to_s`（式展開と同じ。配列と Hash は `inspect`、
値オブジェクトなどは意味論の対象外で何も出さない）を、改行を足さずに続けて出す。値は nil。 -/
def printO (vs : List Value) (st : St) : Outcome Value :=
  match vs.mapM (fun v => if v.isObj then printToS? st.heap v else some v.toS) with
  | some ss => (.ok .nil, { st with out := ss.reverse ++ st.out })
  | none => (.error (.outOfModel "print of an object (its to_s shows the address)"), st)

@[simp] theorem putsO_of_noObj {vs : List Value} (h : vs.any Value.isObj = false) (st : St) :
    putsO vs st = (.ok .nil, { st with out := ((if vs.isEmpty then [""] else vs.map Value.putsLine).map (· ++ "\n")).reverse ++ st.out }) := by
  simp [putsO, h]

@[simp] theorem interpO_of_noObj {vs : List Value} (h : vs.any Value.isObj = false) (st : St) :
    interpO vs st = (.ok (.str (interpStr vs)), st) := by
  simp [interpO, h]

/-! ## ブロック

ブロックは呼び出しの外に出ない（Proc にならない）ので、呼び出した側のローカル変数の上で本体を実行する。
ブロックの引数とブロックの中だけの変数（`ls`、Prism が決める）は、本体の後で呼び出し前の状態に戻す。 -/

/-- ブロックを1回呼ぶ。引数を束縛して本体 `run` を実行し、ブロックの中だけの変数を戻す。
Hash の `each` が渡すキーと値の2つを引数2つのブロックで受けるものは扱う。
docs/decisions/2026-12-03-block-splat.md: 引数が2つ以上のブロックは、`yield` で呼ばれるブロックと同じく、
配列を1つだけ渡されたら要素に分解し（`yieldArgs`。`[[1, 2]].map { |a, b| ... }`）、足りない引数は nil、多い値は捨てる（Ruby の Proc と同じ）。
引数のないブロックは値を捨てる。docs/decisions/2026-12-12-hash-one-param-block.md: 引数が1つのブロックに値を2つ以上渡すと、
最初の値を束縛して残りを捨てる（Ruby の Proc と同じ。CRuby の `rb_yield_values` で呼ぶ Hash の `select`・`keep_if` などはキーを、
`each_with_index`・`inject` は1つ目の値を渡す）。Hash の `each`・`map` など CRuby が組の配列を渡すものは、呼び出しの名前を
`pairBlockName` で組の配列を渡す内部のメソッドに替えるので、ここには来ない。
本体の `next v` は値 v で本体を終え、`break v` は変数を戻してから外（`blockSendO`）に伝える。
docs/decisions/2026-12-05-uniq-receiver-mut.md: 例外で抜けたときも `frames` は本体の後のものを残す。本体の中の `yield`
（Enumerable の本体や、`@xs.each { |x| yield x }` のようにメソッドの中で書いたブロック）が書き戻した呼び出し元の変数を消さない
（例外のときも、本体の中の呼び出しはそれぞれ積んだ分を戻しているので、`frames` の長さは入ったときと同じ）。 -/
def blockO (ps ls : List String) (run : St → Outcome Value) (ws : List Value) (st : St) : Outcome Value :=
  if ps.length ≤ 1 ∧ ws.length ≤ 1 ∨ ps.length = 2 ∧ ws.length = 2 then
    excO (fun st' => { st' with env := restoreVars st.env ls st'.env })
      (handleO (run { st with env := bindParams st.env ps ws })
        (fun v st' => (.ok v, { st' with env := restoreVars st.env ls st'.env }))
        (fun v st' => (.error (.brk v), { st' with env := restoreVars st.env ls st'.env })))
  else
    excO (fun st' => { st' with env := restoreVars st.env ls st'.env })
      (handleO (run { st with env := bindParams st.env ps (yieldArgs ps ws st.heap) })
        (fun v st' => (.ok v, { st' with env := restoreVars st.env ls st'.env }))
        (fun v st' => (.error (.brk v), { st' with env := restoreVars st.env ls st'.env })))

/-- 繰り返しでブロックに渡す次の値（`i` 回目）。なければ繰り返しを終える。 -/
def blockLoop (blk : List Value → St → Outcome Value) (next : Nat → St → Option Value) (i : Nat) :
    Nat → St → Outcome (List Value)
  | 0, st => (.error .outOfFuel, st)
  | n + 1, st =>
    match next i st with
    | none => (.ok [], st)
    | some x =>
      bindO (blk [x] st) (fun v st1 => bindO (blockLoop blk next (i + 1) n st1) (fun vs st2 => (.ok (v :: vs), st2)))

/-- 配列の `i` 番目（`each` と `map` は、毎回いまの長さを読み直す。CRuby も Spinel も同じ）。 -/
def arrNext (a : Nat) (i : Nat) (st : St) : Option Value :=
  match arrGetF st.heap a with
  | some xs => xs[i]?
  | none => none

/-- `n.times` の `i` 回目。 -/
def timesNext (n : Int) (i : Nat) (_ : St) : Option Value := if (i : Int) < n then some (.int i) else none

/-- Range `a..b`（`x` なら `a...b`）の `i` 回目。 -/
def rangeNext (a b : Int) (x : Bool) (i : Nat) (_ : St) : Option Value :=
  if (if x then a + i < b else a + i ≤ b) then some (.int (a + i)) else none

/-- 繰り返しの結果 `x` が正常なら `k` に続け、ブロックの `break v` なら値 v で終える。 -/
def catchBrkO (x : Outcome α) (k : α → St → Outcome Value) : Outcome Value :=
  match x with
  | (.ok a, s) => k a s
  | (.error (.brk v), s) => (.ok v, s)
  | (.error e, s) => (.error e, s)

@[simp] theorem catchBrkO_ok (a : α) (s : St) (k : α → St → Outcome Value) : catchBrkO (.ok a, s) k = k a s := rfl
@[simp] theorem catchBrkO_brk (v : Value) (s : St) (k : α → St → Outcome Value) :
    catchBrkO (.error (.brk v), s) k = (.ok v, s) := rfl
@[simp] theorem catchBrkO_exc (c m : String) (r : Value) (s : St) (k : α → St → Outcome Value) :
    catchBrkO (.error (.exc c m r), s) k = (.error (.exc c m r), s) := rfl
@[simp] theorem catchBrkO_outOfFuel (s : St) (k : α → St → Outcome Value) :
    catchBrkO (.error .outOfFuel, s) k = (.error .outOfFuel, s) := rfl
@[simp] theorem catchBrkO_outOfModel (m : String) (s : St) (k : α → St → Outcome Value) :
    catchBrkO (.error (.outOfModel m), s) k = (.error (.outOfModel m), s) := rfl

/-- Hash の `each` の `i` 回目: いまの `i` 番目の組のキーと値をブロックに渡す（値の書き換えは後の回に見える）。
`each` の間はキーを足せず（RuntimeError）、消せない（対象外）ので、組の数は変わらない。 -/
def hashEntry? (a : Nat) (ws : List Value) (st : St) : Option (Value × Value) :=
  match ws, hashGetF st.heap a with
  | [.int i], some (es, _, _) => es[i.toNat]?
  | _, _ => none

def hashEntryBlk (blk : List Value → St → Outcome Value) (a : Nat) (ws : List Value) (st : St) : Outcome Value :=
  match hashEntry? a ws st with
  | some (k, v) => blk [k, v] st
  | none => (.error danglingError, st)

/-- Enumerable の本体から呼ぶ Hash の `each` の `i` 回目: キーと値の組の新しい配列 `[k, v]` を1つ渡す
（CRuby の `each_pair_i` が `rb_assoc_new` で作る）。 -/
def hashAssocBlk (blk : List Value → St → Outcome Value) (a : Nat) (ws : List Value) (st : St) : Outcome Value :=
  match hashEntry? a ws st with
  | some (k, v) => bindO (allocO "Array" (.arr [k, v]) st) (fun p s => blk [p] s)
  | none => (.error danglingError, st)

/-- 番地 `a` の Hash の動いている `each` の数を `f` で変える。 -/
def hashIterSet (f : Nat → Nat) (a : Nat) (st : St) : St :=
  match st.heap[a]? with
  | some (.hash es d n) => st.setHeap a (.hash es d (f n))
  | _ => st

/-- 繰り返しの間に `delete` で組が消えたときの `i` 回目（docs/decisions/2026-12-17-hash-delete-during-each.md）。
`es₀` は繰り返しを始めたときの組。繰り返しの間は新しいキーを足せない（RuntimeError）ので、組の数が `es₀` と同じなら
何も消えておらず、`i` 回目はいまの `i` 番目の組。減っていれば、`es₀` の `i` 番目のキーをいまの組から探し、あればその位置を
`W` に渡し、なければ（消えた組は）飛ばす（none）。CRuby の st_table も消した組に印をつけて、繰り返しはそれを飛ばす。
`map`・`sum`・`count` なども同じく飛ばし、集めた値からも除く（`hashSkipMark`・`hashDropSkips`。
docs/decisions/2026-12-17-hash-delete-during-map.md）。 -/
def hashSkipArg (es₀ : List (Value × Value)) (a : Nat) (ws : List Value) (st : St) : Option (List Value) :=
  match ws, hashGetF st.heap a with
  | [.int i], some (es, _, _) =>
    if es.length = es₀.length then some ws
    else match es₀[i.toNat]? with
      | some (k, _) => (es.findIdx? (fun p => decide (p.1 = k))).map (fun j => [.int j])
      | none => some ws
  | _, _ => some ws

/-- 飛ばした回の印（繰り返しが集める値の中だけで使い、外には出ない。Ruby のクラス名は `%` で始まらないので、ブロックの値とは重ならない）。 -/
def hashSkipMark : Value := .obj "%skip" []

/-- 飛ばした回の印か。 -/
def isSkipMark : Value → Bool
  | .obj "%skip" [] => true
  | _ => false

/-- `hashSkipArg` が飛ばさなければ `W` を呼ぶ。飛ばすときは何もせず、飛ばした印 `hashSkipMark` を集める。 -/
def hashSkipW (es₀ : List (Value × Value)) (a : Nat) (W : List Value → St → Outcome Value)
    (ws : List Value) (st : St) : Outcome Value :=
  match hashSkipArg es₀ a ws st with
  | some ws' => W ws' st
  | none => (.ok hashSkipMark, st)

/-- 繰り返しが集めた値から飛ばした回の印を除く。組の数が始めたときの組 `es₀` と同じなら（繰り返しの間は新しいキーを
足せないので、何も消えておらず、何も飛ばしていない）そのまま。 -/
def hashDropSkips (es₀ : List (Value × Value)) (a : Nat) (rs : List Value) (st : St) : List Value :=
  if (hashGetF st.heap a).map (·.1.length) = some es₀.length then rs else rs.filter (fun r => !isSkipMark r)

/-- Hash の組ごとの繰り返しの共通の形: `W` に `[.int i]`（`i` 回目）を渡して組の数だけ呼び、集めた値を `k` に渡す。
始める前に `each` の数を1つ増やし、終わったら（`break`・例外・`return` で抜けても）1つ減らす（Ruby の `hash_foreach_ensure` と同じ）。
`map`・`select`・`sum` も CRuby では `each` と同じ `rb_hash_foreach` で回るので、中で新しいキーを足すと RuntimeError になる。 -/
def hashIterO (W : List Value → St → Outcome Value) (bound : Nat) (a : Nat) (k : List Value → St → Outcome Value)
    (st : St) : Outcome Value :=
  match hashGetF st.heap a with
  | none => (.error danglingError, st)
  | some (es, _, _) =>
    let x := catchBrkO (blockLoop (hashSkipW es a W) (timesNext es.length) 0 bound (hashIterSet (· + 1) a st))
      (fun rs s => k (hashDropSkips es a rs s) s)
    (x.1, hashIterSet (· - 1) a x.2)

/-- `h.each { |k, v| ... }`: 組ごとにキーと値をブロックに渡し、`h` を返す。繰り返しの間に消えた組は飛ばす。 -/
def hashEachO (blk : List Value → St → Outcome Value) (bound : Nat) (v : Value) (a : Nat) (st : St) : Outcome Value :=
  hashIterO (hashEntryBlk blk a) bound a (fun _ st' => (.ok v, st')) st

/-! ## map・select・reject・sum（docs/decisions/2026-12-01-map-select-sum.md） -/

/-- ブロックの前後に手を加える。`pre` は繰り返しが渡すもの（添字など）からブロックに渡す値を作り、
`post` はブロックの値から繰り返しが集める値を作る（繰り返しが渡したもの・ブロックに渡した値・ブロックの値・ブロックの後の状態から）。 -/
def postBlk (blk : List Value → St → Outcome Value) (pre : List Value → St → Option (List Value))
    (post : List Value → List Value → Value → St → Value) (ws : List Value) (st : St) : Outcome Value :=
  match pre ws st with
  | some xs => bindO (blk xs st) (fun r s => (.ok (post ws xs r s), s))
  | none => (.error danglingError, st)

/-- `select`・`reject` で残す値の印（繰り返しが集める値の中だけで使い、外には出ない）。残さないものは nil。 -/
def selMark (xs : List Value) : Value := .obj "%sel" (xs.map (fun x => ("", x)))

/-- 集めた値から、残す値（印の中身）を順に取り出す。 -/
def selPicks (rs : List Value) : List (List Value) :=
  rs.filterMap (fun r => match r with
    | .obj "%sel" fs => some (fs.map (·.2))
    | _ => none)

/-- 残す要素（配列・Range の `select`・`reject`）。 -/
def selVals (rs : List Value) : List Value := (selPicks rs).filterMap List.head?

/-- 残す組（Hash の `select`・`reject`）。 -/
def selPairs (rs : List Value) : List (Value × Value) :=
  (selPicks rs).filterMap (fun xs => match xs with
    | [k, v] => some (k, v)
    | _ => none)

/-- 渡されたものをそのままブロックに渡す。 -/
def preId (ws : List Value) (_ : St) : Option (List Value) := some ws

/-- 配列の `i` 番目を添字ごと渡す繰り返し（`select` はブロックの後で要素を読み直すため）。 -/
def arrIdxNext (a : Nat) (i : Nat) (st : St) : Option Value := (arrNext a i st).map (fun _ => .int i)

/-- 添字 `[.int i]` から配列の `i` 番目をブロックに渡す。 -/
def arrIdxPre (a : Nat) (ws : List Value) (st : St) : Option (List Value) :=
  match ws with
  | [.int i] => (arrNext a i.toNat st).map (fun x => [x])
  | _ => none

/-- `ary.select`: ブロックの値が真なら、ブロックの後の `i` 番目（なければ nil）を残す（CRuby の `rb_ary_select` は `rb_ary_elt` で読み直す）。 -/
def arrSelPost (a : Nat) (ws _ : List Value) (r : Value) (st : St) : Value :=
  if r.truthy then
    match ws with
    | [.int i] => selMark [((arrNext a i.toNat st).getD .nil)]
    | _ => .nil
  else .nil

/-- `reject` と Hash・Range の `select`: ブロックに渡した値を、ブロックの値の真偽が `keep` のとき残す
（CRuby の `ary_reject` はブロックの前に読んだ値を使う。Hash は写しを回す。`hashSelO`）。 -/
def keepPost (keep : Bool) (_ xs : List Value) (r : Value) (_ : St) : Value :=
  if r.truthy = keep then selMark xs else .nil

/-- 写しの組の `i` 番目をキーと値の2つにしてブロックに渡す。 -/
def snapPre (es : List (Value × Value)) (ws : List Value) (_ : St) : Option (List Value) :=
  match ws with
  | [.int i] => es[i.toNat]?.map (fun p => [p.1, p.2])
  | _ => none

/-- Hash の `select`・`reject`（`keep` が true なら `select`）。CRuby の `rb_hash_select`・`rb_hash_reject` は Hash の写しを作って、
写しの組を回しながら写しから消していく。だから元の Hash は `each` の数が増えず（ブロックの中で新しいキーを足せる）、
ブロックの中で元の Hash を書き換えても、渡される組と結果は始めたときのまま（2026-12-01 に CRuby 4.0.4 で確認）。
結果は新しい Hash で、既定値は nil。 -/
def hashSelO (blk : List Value → St → Outcome Value) (bound : Nat) (a : Nat) (keep : Bool) (st : St) : Outcome Value :=
  match hashGetF st.heap a with
  | none => (.error danglingError, st)
  | some (es, _, _) =>
    catchBrkO (blockLoop (postBlk blk (snapPre es) (keepPost keep)) (timesNext es.length) 0 bound st)
      (fun rs st' => allocO "Hash" (.hash (selPairs rs) .nil 0) st')

/-! ## Hash の select!・filter!・keep_if・reject!・delete_if（docs/decisions/2026-12-12-hash-bang-dig.md） -/

/-- ブロックの後: ブロックの値の真偽が `keep` と違えば、キー `k` の組をすぐに消す（CRuby の `ST_DELETE`。後の回のブロックからは
消えて見える）。ブロックが自分で消していれば何もしない。 -/
def hashKeepPost (a : Nat) (k : Value) (keep : Bool) (r : Value) (s : St) : Outcome Value :=
  if r.truthy = keep then (.ok .nil, s)
  else match hashGet s.heap a with
    | some (es, d, n) => (.ok .nil, s.setHeap a (.hash (es.filter (fun e => !(e.1 = k))) d n))
    | none => (.error danglingError, s)

/-- Hash の `select!` などの `i` 回目（CRuby 4.0.4 の `keep_if_i`・`delete_if_i`）: 組のキーと値の2つをブロックに渡し、
`hashKeepPost` で組を残すか消すかを決める。組を消した後の位置は `hashIterO` の `hashSkipW` がキーで探し直す。 -/
def hashKeepBlk (blk : List Value → St → Outcome Value) (a : Nat) (keep : Bool) (ws : List Value) (st : St) :
    Outcome Value :=
  match hashEntry? a ws st with
  | some (k, v) => bindO (blk [k, v] st) (hashKeepPost a k keep)
  | none => (.error danglingError, st)

/-- Hash の `select!`・`filter!`・`keep_if`（`keep` が true）と `reject!`・`delete_if`（false）。`bang` なら（`select!`・`filter!`・
`reject!`）、組の数が変わらなければ nil、変われば self（CRuby も組の数で決める）。ほかはいつも self。ブロックが途中で `break`・例外で
抜けても、それまでに消した組は消えたまま。ブロックの中で `delete` した、まだ渡していない組は飛ばす（`each` と同じ）。
ほかの `each` の途中で呼ぶもの（CRuby は組を消せる）は意味論の対象外。 -/
def hashKeepBangO (blk : List Value → St → Outcome Value) (bound : Nat) (v : Value) (a : Nat) (keep bang : Bool)
    (st : St) : Outcome Value :=
  match hashGet st.heap a with
  | none => (.error (if isFrozenAt st.heap a then frozenErr st.heap (.ref "Hash" a) else danglingError), st)
  | some (es, _, n) =>
    if n ≠ 0 then (.error (.outOfModel "Hash#select! and the like during each"), st)
    else hashIterO (hashKeepBlk blk a keep) bound a
      (fun _ st' => (.ok (if bang ∧ (hashGet st'.heap a).map (·.1.length) = some es.length then .nil else v), st')) st

/-- ブロックつきの `sum`: ブロックの値を初期値に足す。Spinel モードで途中であふれると、Spinel はそこで止まって後のブロックを呼ばないが、
意味論はブロックを全部呼んでから足すので、あふれる場合は意味論の対象外にする（CRuby モードではあふれない）。 -/
def blockSumO (mode : IntMode) (init : Value) (rs : List Value) (st : St) : Outcome Value :=
  match sumInts mode init rs with
  | .ok v => (.ok v, st)
  | .error (.exc _ _ _) => (.error (.outOfModel "sum with a block that overflows int64 (Spinel mode)"), st)
  | .error e => (.error e, st)

/-- 初期値つきのブロックつきの `sum`。初期値が Float のときは、配列（`rb_ary_sum`）と Range・Hash（Enumerable）で足し方が違う
（`sumArrInit`・`sumEnumInit`）。それ以外は `blockSumO`。 -/
def blockSumInitO (mode : IntMode) (enum : Bool) (init : Value) (rs : List Value) (st : St) : Outcome Value :=
  match init with
  | .float _ => liftE st (if enum then sumEnumInit mode init rs else sumArrInit mode init rs)
  | _ => blockSumO mode init rs st

/-! ## count・inject（docs/decisions/2026-12-01-count-sort-inject.md） -/

/-- ブロックの値のうち真のものの数（`count { ... }`）。 -/
def countTruthy (rs : List Value) (st : St) : Outcome Value := (.ok (.int (rs.countP Value.truthy)), st)

/-- `inject` の繰り返し: `acc` は途中の値（初期値がなく、まだ要素を1つも見ていなければ none）。
最初の要素は（初期値がなければ）ブロックを呼ばずに途中の値にし、あとは途中の値と要素の2つをブロックに渡して、ブロックの値を次の途中の値にする
（CRuby の `inject_i`。`each` で回るので、配列は毎回いまの長さを読み直す）。終わったら途中の値（空なら nil）。 -/
def injLoop (blk : List Value → St → Outcome Value) (next : Nat → St → Option Value) (i : Nat) :
    Nat → Option Value → St → Outcome Value
  | 0, _, st => (.error .outOfFuel, st)
  | n + 1, acc, st =>
    match next i st with
    | none => (.ok (acc.getD .nil), st)
    | some x =>
      match acc with
      | none => injLoop blk next (i + 1) n (some x) st
      | some m => bindO (blk [m, x] st) (fun v st1 => injLoop blk next (i + 1) n (some v) st1)

/-- `break` を受け止めた `inject` の値。 -/
def injectO (blk : List Value → St → Outcome Value) (next : Nat → St → Option Value) (bound : Nat) (init : Option Value)
    (st : St) : Outcome Value :=
  catchBrkO (injLoop blk next 0 bound init st) (fun v st' => (.ok v, st'))

/-! ## each_with_index（docs/decisions/2026-12-01-each-with-index.md） -/

/-- 繰り返し `next` の `i` 回目があれば、渡すものを添字 `[.int i]` にする（`each_with_index`）。 -/
def idxNext (next : Nat → St → Option Value) (i : Nat) (st : St) : Option Value := (next i st).map (fun _ => .int i)

/-- 添字 `[.int i]` から、`next` の `i` 回目の要素と添字の2つをブロックに渡す（CRuby の `each_with_index_i` は
`rb_yield_values(2, 要素, 添字)`。添字は `each` が要素を渡した回数で、ここでは `i` と同じ）。 -/
def idxPairPre (next : Nat → St → Option Value) (ws : List Value) (st : St) : Option (List Value) :=
  match ws with
  | [.int i] => (next i.toNat st).map (fun x => [x, .int i])
  | _ => none

/-- ブロックの値をそのまま集める。 -/
def valPost (_ _ : List Value) (r : Value) (_ : St) : Value := r

/-- `each_with_index { |x, i| ... }`: `next` の要素ごとに要素と添字をブロックに渡し、`recv` を返す。 -/
def eachIdxO (blk : List Value → St → Outcome Value) (next : Nat → St → Option Value) (bound : Nat) (recv : Value)
    (st : St) : Outcome Value :=
  catchBrkO (blockLoop (postBlk blk (idxPairPre next) valPost) (idxNext next) 0 bound st) (fun _ st' => (.ok recv, st'))

/-! ## upto・downto・each_char・each_slice（docs/decisions/2026-12-02-block-builtins.md） -/

/-- `n.downto(m)` の `i` 回目（n から1つずつ減らして m まで）。 -/
def downNext (n m : Int) (i : Nat) (_ : St) : Option Value := if m ≤ n - i then some (.int (n - i)) else none

/-- `s.each_char` の `i` 回目（1文字の String）。意味論の String はいつも ASCII なので、1文字は1バイト。 -/
def charNext (s : String) (i : Nat) (_ : St) : Option Value := (strChars s)[i]?.map .str

/-- `ary.each_slice(k)` の `i` 回目があれば、渡すものを添字 `[.int i]` にする（`i * k` が、いまの長さより小さいとき）。
CRuby の `each_slice` は `each` で要素を集め、k 個たまるたびにブロックを呼ぶ（最後に残りがあれば残りで呼ぶ）。
要素はブロックを呼ぶ前に読むので、`i` 回目のブロックに渡すのは「`i` 回目の直前のいまの配列」の `i * k` 番目から k 個と同じになる。 -/
def sliceNext (a k : Nat) (i : Nat) (st : St) : Option Value :=
  match arrGetF st.heap a with
  | some xs => if i * k < xs.length then some (.int i) else none
  | none => none

/-- 添字 `[.int i]` から、いまの配列の `i * k` 番目から k 個の新しい配列を作ってブロックに渡す（CRuby も毎回新しい配列を渡す）。
区切りが k 個に満たなければ、それは CRuby では `each` が終わったあとに渡す最後の区切りなので、ブロックが受け手に要素を足しても
もう回らない。そこでブロックが成功したら `break` と同じ形で繰り返しを終え、`recv` を返す（`each_slice` は受け手を返す）。 -/
def sliceBlk (blk : List Value → St → Outcome Value) (recv : Value) (a k : Nat) (ws : List Value) (st : St) :
    Outcome Value :=
  match ws, arrGetF st.heap a with
  | [.int i], some xs =>
    let sl := (xs.drop (i.toNat * k)).take k
    bindO (allocO "Array" (.arr sl) st) (fun r st1 =>
      if sl.length < k then bindO (blk [r] st1) (fun _ st2 => (.error (.brk recv), st2)) else blk [r] st1)
  | _, _ => (.error danglingError, st)

/-- 区切りの大きさ（CRuby の `limit_by_enum_size`）: 呼んだ時点の配列の長さが k より小さく 0 より大きければ、その長さ。
区切りが1つになるとき、CRuby はそれを `each` の途中で満ちた区切りとして渡すので、ブロックが受け手に要素を足すと続きを回る。 -/
def sliceCap (a k : Nat) (st : St) : Nat :=
  match arrGetF st.heap a with
  | some xs => if xs.length < k ∧ 0 < xs.length then xs.length else k
  | none => k

/-- `ary.each_slice(k) { |sl| ... }`: k が正でなければ ArgumentError、そうでなければ受け手を返す（Ruby 3.1 から）。
区切りの大きさは呼んだ時点の長さで抑える（`sliceCap`）。 -/
def eachSliceO (blk : List Value → St → Outcome Value) (bound : Nat) (recv : Value) (a : Nat) (k : Int) (st : St) :
    Outcome Value :=
  if k ≤ 0 then (.error (.exc "ArgumentError" "invalid slice size"), st)
  else
    let k' := sliceCap a k.toNat st
    catchBrkO (blockLoop (sliceBlk blk recv a k') (sliceNext a k') 0 bound st) (fun _ st' => (.ok recv, st'))

/-! ## step・each_with_object（docs/decisions/2026-12-02-enum-more.md） -/

/-- `(a..b).step(s)`（`x` なら `a...b`）・`a.step(b, s)` の `i` 回目（Integer だけ）: `a + i * s`。s が正なら b 以下（`a...b` なら b 未満）の
あいだ、負なら b 以上（`a...b` なら b より大きい）あいだ（CRuby の range_step・num_step の fixnum の場合）。値はいつも a と b のあいだにある。 -/
def stepNext (a b : Int) (x : Bool) (s : Int) (i : Nat) (_ : St) : Option Value :=
  let v := a + i * s
  if (if 0 < s then (if x then v < b else v ≤ b) else (if x then b < v else b ≤ v)) then some (.int v) else none

/-- `step` のブロックつきの呼び出し: s が 0 なら ArgumentError「step can't be 0」、そうでなければ値を順にブロックに渡し、受け手を返す。 -/
def stepO (blk : List Value → St → Outcome Value) (bound : Nat) (recv : Value) (a b : Int) (x : Bool) (s : Int) (st : St) :
    Outcome Value :=
  if s = 0 then (.error (.exc "ArgumentError" "step can't be 0"), st)
  else catchBrkO (blockLoop blk (stepNext a b x s) 0 bound st) (fun _ st' => (.ok recv, st'))

/-- Float の `step` の `i` 回目（`floatStepAt`）。 -/
def fstepNext (beg fin unit n : Float.Model) (i : Nat) (_ : St) : Option Value := (floatStepAt beg fin unit n i).map .float

/-- Float が絡む `step` のブロックつきの呼び出し（docs/decisions/2026-12-02-float-step.md）: 始まり `b`・終わり `e`・幅 `s` の
どれかが Float のとき、CRuby は `ruby_float_step` で回す（Integer は倍精度にする）。幅が 0（`0.0`・`-0.0` を含む）なら
ArgumentError「step can't be 0」（`rb_equal(step, 0)`）。どれかが数でなければ意味論の対象外。受け手を返す。 -/
def fstepO (blk : List Value → St → Outcome Value) (bound : Nat) (recv : Value) (b e s : Value) (x : Bool) (st : St) :
    Outcome Value :=
  match b.toFloat?, e.toFloat?, s.toFloat? with
  | some b', some e', some s' =>
    if isZero s' then (.error (.exc "ArgumentError" "step can't be 0"), st)
    else catchBrkO (blockLoop blk (fstepNext b' e' s' (floatStepSize b' e' s' x)) 0 bound st) (fun _ st' => (.ok recv, st'))
  | _, _, _ => (.error (.outOfModel "step with a non-numeric argument"), st)

/-! ### 終わりのない step とキーワード引数（docs/decisions/2026-12-04-endless-step.md） -/

/-- CRuby の Fixnum の範囲（64 ビットの環境で `-2^62` 以上 `2^62` 未満）。 -/
def fixnumOk (v : Int) : Bool := decide (-(2 ^ 62) ≤ v) && decide (v < 2 ^ 62)

/-- 終わりのない Integer の `step` の `i` 回目: `a + i * s`（終わらない）。 -/
def stepInfNext (a s : Int) (i : Nat) (_ : St) : Option Value := some (.int (a + i * s))

/-- 終わりのない Integer の `step` のブロック。渡す値が Fixnum の範囲を越えたら意味論の対象外にする（CRuby の `num_step` は
C の long で足して `LONG2FIX` するので、`(2**62 - 1).step { ... }` の2回目は `-2**62` になる。2026-12-04 に CRuby 4.0.4 で確かめた）。 -/
def fixBlk (blk : List Value → St → Outcome Value) (ws : List Value) (st : St) : Outcome Value :=
  if ws.all fixVal then blk ws st else (.error (.outOfModel "endless step past the Fixnum range"), st)
where
  fixVal : Value → Bool
    | .int v => fixnumOk v
    | _ => true

/-- Integer の終わりのない `step` のブロックつきの呼び出し: 幅が 0 なら ArgumentError、始まりと幅が Fixnum なら `a + i * s` を渡し続け
（`fixBlk`）、受け手を返す。始まりか幅が Fixnum でなければ、CRuby が Float で回すので意味論の対象外。 -/
def infStepO (blk : List Value → St → Outcome Value) (bound : Nat) (recv : Value) (a d : Int) (st : St) : Outcome Value :=
  if d = 0 then (.error (.exc "ArgumentError" "step can't be 0"), st)
  else if fixnumOk a && fixnumOk d then
    catchBrkO (blockLoop (fixBlk blk) (stepInfNext a d) 0 bound st) (fun _ st' => (.ok recv, st'))
  else (.error (.outOfModel "endless step from or by a Bignum"), st)

/-- 数の `step` のブロックつきの呼び出し（CRuby の `num_step`）。始まりは受け手 `recv`、終わり `lim`、幅 `s`。
- 幅が 0 なら ArgumentError「step can't be 0」（`num_step_scan_args`）
- 終わりが nil なら終わりがない（CRuby は終わりを幅の符号の向きの Float の無限大にする）。始まりと幅が Integer なら
  Integer を `a + i * s` で渡し続け（`fixBlk`）、Float が絡めば `ruby_float_step`（`fstepO`）
- 終わりが幅の向きの Float の無限大で、始まりと幅が Integer のときも Integer を渡す（CRuby の `inf` の場合）
- ほかは`stepO`・`fstepO`。
始まりか幅が Fixnum でない終わりのない列は、CRuby が Float で回すので意味論の対象外。 -/
def numStepO (blk : List Value → St → Outcome Value) (bound : Nat) (recv lim s : Value) (st : St) : Outcome Value :=
  match recv, lim, s with
  | .int a, .nil, .int d => infStepO blk bound recv a d st
  | _, .nil, _ =>
    match s.toFloat? with
    | some u => fstepO blk bound recv recv (.float (if Float.Model.lt u posZero then -Float.Model.inf else Float.Model.inf)) s false st
    | none => (.error (.outOfModel "step with a non-numeric argument"), st)
  | .int a, .int m, .int d => stepO blk bound recv a m false d st
  | .int a, .float m, .int d =>
    if m.isInf && Float.Model.lt m posZero == decide (d < 0) then infStepO blk bound recv a d st
    else fstepO blk bound recv recv lim s false st
  | _, _, _ => fstepO blk bound recv recv lim s false st

/-- ブロックつきのキーワード引数の `step`（`%step_kw`）: `stepKwArgs` で位置の引数にして `numStepO`。 -/
def numStepKwO (blk : List Value → St → Outcome Value) (bound : Nat) (recv : Value) (kvs : List Value) (st : St) :
    Outcome Value :=
  match stepKwArgs kvs with
  | some (m, s) => numStepO blk bound recv m s st
  | none => (.error (.outOfModel "step with keywords other than to: and by:"), st)


/-- 始まりが Integer（`a`）で終わりが Float（`hi`）の Range の `i` 回目に渡す値（CRuby の `range_each_func`:
`r_less(v, e)` が負（端を含めば 0 以下）のうち `v` を渡し、`v.succ` に進む）。 -/
def frangeNext (a : Int) (hi : RangeEnd) (x : Bool) (i : Nat) (_ : St) : Option Value :=
  -- 終わりのない Range（`range_each` の `FIXNUM_P(beg) && NIL_P(end)` の枝）は止まらない
  if hi = .nil then some (.int (a + i)) else
  if (if x then ordLt (numOrd (.int (a + i)) hi.toValue) else ordLe (numOrd (.int (a + i)) hi.toValue)) then
    some (.int (a + i)) else none

/-- String の Range の `each` と `String#upto` の繰り返し（`blockLoop` と同じ形で、添字の代わりに `StrWalk` を進める）。 -/
def walkLoop (blk : List Value → St → Outcome Value) : StrWalk → Nat → St → Outcome (List Value)
  | _, 0, st => (.error .outOfFuel, st)
  | w, n + 1, st =>
    match w.step with
    | .error e => (.error e, st)
    | .ok none => (.ok [], st)
    | .ok (some (s, w')) =>
      bindO (blk [.str s] st) (fun v st1 => bindO (walkLoop blk w' n st1) (fun vs st2 => (.ok (v :: vs), st2)))

/-- `b` から `e` までの String の Range の `each`（`e` が none なら終わりのない Range）と、`b.upto(e, x)` のブロックつきの
呼び出し（CRuby の `range_each` の String の枝と `rb_str_upto`。どちらも `rb_str_upto_each` で回し、受け手を返す）。 -/
def strUptoO (blk : List Value → St → Outcome Value) (bound : Nat) (recv : Value) (b : String) (e : Option String) (x : Bool)
    (st : St) : Outcome Value :=
  match strWalkInit b e x with
  | .error err => (.error err, st)
  | .ok w => catchBrkO (walkLoop blk w bound st) (fun _ st' => (.ok recv, st'))

/-- 整数の幅 `k` の String の Range の `step` の繰り返し（CRuby 4.0.4 の `range_step` の String の枝。`rb_str_upto_each` の
要素ごとに `step_i_iter` が数え `c` を1減らし、0 になった要素だけをブロックに渡して数えを `k` に戻す）。数えは 1 から始まるので最初の
要素は必ず渡す。`k` が 0 以下なら数えが 0 に戻らないので、2つ目からは渡さずに最後まで進む。 -/
def walkEveryLoop (blk : List Value → St → Outcome Value) (k : Int) : StrWalk → Int → Nat → St → Outcome (List Value)
  | _, _, 0, st => (.error .outOfFuel, st)
  | w, c, n + 1, st =>
    match w.step with
    | .error e => (.error e, st)
    | .ok none => (.ok [], st)
    | .ok (some (s, w')) =>
      if c - 1 = 0 then
        bindO (blk [.str s] st) (fun v st1 => bindO (walkEveryLoop blk k w' k n st1) (fun vs st2 => (.ok (v :: vs), st2)))
      else walkEveryLoop blk k w' (c - 1) n st

/-- 整数の幅 `k` の String の Range の `step` のブロックつきの呼び出し（`walkEveryLoop`。受け手を返す）。幅が Fixnum でなければ
CRuby は `String#+` の枝に進むので意味論の対象外。 -/
def strStepO (blk : List Value → St → Outcome Value) (bound : Nat) (recv : Value) (b : String) (e : Option String) (x : Bool)
    (k : Int) (st : St) : Outcome Value :=
  if !fixnumOk k then (.error (.outOfModel "String Range#step with a step past the Fixnum range"), st) else
  match strWalkInit b e x with
  | .error err => (.error err, st)
  | .ok w => catchBrkO (walkEveryLoop blk k w 1 bound st) (fun _ st' => (.ok recv, st'))

/-- String の幅 `t` の String の Range の `step` の `i` 番目（CRuby 4.0.4 の `range_step` の `+` で進む枝）: `b` に `t` を `i` 回
つないだ文字列。終わりのない Range は止まらない。終わりがあれば、`dir`（始まりと終わりの `<=>`）が 0 なら端を含むときだけ始まりを1つ、
`b + t` の向きが `dir` と同じなら、終わりとの `<=>` が `dir` のうち（端を含めば 0 のものまで）渡す。ほかは何も渡さない。 -/
def strPlusNext (b t : String) (e : Option String) (x : Bool) (i : Nat) (_ : St) : Option Value :=
  let v := b ++ String.join (List.replicate i t)
  match e with
  | none => some (.str v)
  | some e =>
    let dir := charsCmp b.toList e.toList
    if dir = 0 then (if !x && i = 0 then some (.str b) else none)
    else if dir = charsCmp b.toList (b ++ t).toList then
      let c := charsCmp v.toList e.toList
      if c = dir || (!x && c = 0) then some (.str v) else none
    else none

/-- `each_with_object(memo)` のブロック: 要素と memo の2つを渡す（CRuby の `rb_yield_values(2, i, memo)`）。 -/
def memoBlk (blk : List Value → St → Outcome Value) (m : Value) (ws : List Value) (st : St) : Outcome Value := blk (ws ++ [m]) st

/-! ## ブロックをとる String のメソッド（docs/decisions/2026-12-12-string-blocks.md） -/

/-- 書き換えのない String `s` のブロックつきのメソッドが、順にブロックに渡す値（`each_byte`・`bytes`・`each_codepoint`・
`codepoints` は文字の番号（`each_byte`・`bytes` は UTF-8 のバイト）、`chars` は1文字の String、`each_line`・`lines` は行、`split`・`scan` は配列にしたときの要素）。
`none` は意味論の対象外。 -/
def strBlockItems (s : String) (f : String) (vs : List Value) : Option (List Value) :=
  match f, vs with
  | "each_byte", [] | "bytes", [] => some (strByteVals s)
  | "each_codepoint", [] | "codepoints", [] => some (s.toList.map (fun c => .int c.toNat))
  | "chars", [] => some ((strChars s).map .str)
  | "each_line", vs | "lines", vs => (strLinesArg s vs).map (·.map .str)
  | "split", [] => some ((strSplit s none).map .str)
  | "split", [.str t] => some ((strSplit s (some t)).map .str)
  | "scan", [.str t] => some ((charsScan t.toList s.toList).map (.str ∘ String.ofList))
  -- docs/decisions/2026-12-13-regexp-more.md: 正規表現の `split`（limit も）
  | "split", [.obj "Regexp" fs] => (reElems s "split" (.obj "Regexp" fs)).map (·.map .str)
  | "split", [x, .int l] => (strNewElems s "split" [x, .int l]).map (·.map .str)
  -- docs/decisions/2026-12-13-string-misc.md
  | "each_grapheme_cluster", [] | "grapheme_clusters", [] =>
    some ((strGraphemes s).map .str)
  | _, _ => none

/-- 値の並び `ys` の `i` 番目（決まった並びを渡す繰り返し）。 -/
def itemNext (ys : List Value) (i : Nat) (_ : St) : Option Value := ys[i]?

/-- 決まった並び `ys`（`none` は意味論の対象外）を順にブロックに渡し、受け手 `v` を返す。 -/
def strItemsO (blk : List Value → St → Outcome Value) (bound : Nat) (v : Value) (f : String) (ys : Option (List Value))
    (st : St) : Outcome Value :=
  match ys with
  | some ys => catchBrkO (blockLoop blk (itemNext ys) 0 bound st) (fun _ st' => (.ok v, st'))
  | none => (.error (.outOfModel s!"String#{f} with a block and these arguments is not in the semantics"), st)

/-- ブロックの値を文字列にする（`gsub`・`sub` のブロック。CRuby の `rb_obj_as_string` は式展開と同じ）。 -/
def blockStrsO : List Value → St → Outcome (List String)
  | [], st => (.ok [], st)
  | v :: vs, st =>
    bindO (interpO [v] st) (fun r st1 =>
      match r with
      | .str t => bindO (blockStrsO vs st1) (fun ts st2 => (.ok (t :: ts), st2))
      | _ => (.error danglingError, st1))

/-- ブロックの値を、呼ぶたびにすぐ文字列にする（CRuby の `rb_obj_as_string(rb_yield(...))`）。同じ書き換えできる String を返して
後の回で書き換えるブロック（`buf << "x"`）でも、置き換えは返したときの中身になる（docs/decisions/2026-12-22-string-block-more.md）。 -/
def strOfBlk (blk : List Value → St → Outcome Value) (ws : List Value) (st : St) : Outcome Value :=
  bindO (blk ws st) (fun v st1 => interpO [v] st1)

/-- `gsub`・`sub` のブロックの繰り返し: 当たったところの値 `hits` を順に渡し、置き換えの文字列から `build` で作った結果を `k` に渡す。
`break` で抜けたらその値。 -/
def gsubRunO (blk : List Value → St → Outcome Value) (bound : Nat) (hits : List Value) (build : List String → String)
    (k : String → St → Outcome Value) (st : St) : Outcome Value :=
  catchBrkO (blockLoop (strOfBlk blk) (itemNext hits) 0 bound st)
    (fun rs st1 => bindO (blockStrsO rs st1) (fun ts st2 => k (build ts) st2))

/-- 置き換えた結果を、書き換えのない新しい String にして返す（`gsubRunO` の `k`）。 -/
def strRetO (t : String) (st : St) : Outcome Value := (.ok (.str t), st)

/-- パターンが文字列 `t` の `gsub`（`all`）・`sub` の、当たったところの値と結果の組み立て: t が現れるたびに（`sub` は最初の1つだけ）
t を渡し、置き換える。文字の並びで探すので、ASCII でない文字を含んでもよい（docs/decisions/2026-12-17-utf8-args.md）。 -/
def strGsubPlan (all : Bool) (s t : String) : List Value × (List String → String) :=
  let ps := gsubPieces t.toList s.toList
  -- `sub` は最初の t の前と後ろの2つに分ける
  let ps := if all || ps.length ≤ 2 then ps else [ps.head!, t.toList.intercalate ps.tail]
  (List.replicate (ps.length - 1) (.str t), fun ts => String.ofList (interleave ps (ts.map String.toList)))

/-- パターンが正規表現の `gsub`・`sub` の、当たったところ（`md` なら MatchData、ほかは当たった文字列）と結果の組み立て
（CRuby の `str_gsub`・`rb_str_sub_bang` のブロックの場合）。ASCII の文字列だけ。docs/decisions/2026-12-13-regexp-more.md -/
def reGsubPlan (md all : Bool) (s : String) (re : Value) : Option (List Value × (List String → String)) :=
  match reProgOf? re with
  | some p =>
    if !isAscii s then none
    else (reHits p all s.toList).map (fun ms =>
      (ms.map (fun caps => if md then mdVal re s caps else mdGroup s caps 0),
       fun ts => String.ofList (reGsubPieces s.toList 0 (ms.zip (ts.map String.toList)))))
  | none => none

/-- `gsub`・`sub` の段取り（パターンが String か Regexp）。 -/
def gsubPlan (md all : Bool) (s : String) : Value → Option (List Value × (List String → String))
  | .str t => if md then none else some (strGsubPlan all s t)
  | .obj "Regexp" fs => reGsubPlan md all s (.obj "Regexp" fs)
  | _ => none

/-- `s.gsub(t) { |m| ... }`・`s.sub(t) { |m| ... }`（t は文字列。正規表現にしない。`strGsubPlan`）: 置き換えた新しい String。
t が現れなければブロックを呼ばずに複製。 -/
def strGsubBlkO (blk : List Value → St → Outcome Value) (bound : Nat) (all : Bool) (s t : String) (st : St) :
    Outcome Value :=
  gsubRunO blk bound (strGsubPlan all s t).1 (strGsubPlan all s t).2 strRetO st

/-- `s.gsub(re) { |m| ... }`・`s.sub(re) { |m| ... }`（`reGsubPlan`）: 置き換えた新しい String。当たらなければブロックを呼ばずに複製。 -/
def reGsubBlkO (blk : List Value → St → Outcome Value) (bound : Nat) (md all : Bool) (s : String) (re : Value) (st : St) :
    Outcome Value :=
  match reGsubPlan md all s re with
  | some pl => gsubRunO blk bound pl.1 pl.2 strRetO st
  | none => (.error (.outOfModel s!"String#{if all then "gsub" else "sub"} with a regular expression and a block"), st)

/-- MatchData `m` を渡された繰り返しで、利用者のブロックに `m` と当たった文字列の2つを渡す（`%gsub_blk` など。`harness/ast.rb` が、
`$~` を読むスコープの `s.gsub(re) { |x| ... }` を、1つ目の引数を `$~` に入れるブロックに読む。
docs/decisions/2026-12-22-string-block-more.md）。 -/
def mdWholeBlk (blk : List Value → St → Outcome Value) (ws : List Value) (st : St) : Outcome Value :=
  match ws with
  | [m] => match mdOf? m with
    | some (_, s, caps) => blk [m, mdGroup s caps 0] st
    | none => (.error danglingError, st)
  | _ => (.error danglingError, st)

/-- MatchData を渡された繰り返しで、利用者のブロックに `scan` の要素を渡す: 組がなければ当たった文字列、あれば組の新しい配列
（CRuby の `scan_once`）。`md` なら MatchData を1つ目の引数に足す。`spread` なら組を配列にせずに並べて渡す（引数が2つ以上のブロックは
配列を分けて受け取るので同じ。`md` のときは分けてくれないので並べる）。 -/
def mdScanBlk (md spread : Bool) (blk : List Value → St → Outcome Value) (ws : List Value) (st : St) : Outcome Value :=
  match ws with
  | [m] => match mdOf? m with
    | some (_, s, caps) =>
      let pre := if md then [m] else []
      let gs := (List.range (caps.length - 1)).map (fun g => mdGroup s caps (g + 1))
      if gs.isEmpty then blk (pre ++ [mdGroup s caps 0]) st
      else if spread then blk (pre ++ gs) st
      else bindO (allocO "Array" (.arr gs) st) (fun r st1 => blk (pre ++ [r]) st1)
    | none => (.error danglingError, st)
  | _ => (.error danglingError, st)

/-- 正規表現の `scan` のブロックつきの呼び出し（CRuby 4.0.4 の `rb_str_scan`）: 当たったところを順に渡し（`mdScanBlk`）、受け手 `v` を返す。 -/
def reScanBlkO (blk : List Value → St → Outcome Value) (bound : Nat) (md spread : Bool) (v : Value) (s : String) (re : Value)
    (st : St) : Outcome Value :=
  strItemsO (mdScanBlk md spread blk) bound v "scan" ((reGsubPlan true true s re).map (·.1)) st

/-- ブロックつきの `s.match(pat, ...)`（CRuby 4.0.4 の `rb_str_match_m`）: 当たれば MatchData を1つブロックに渡してその値、当たらなければ
ブロックを呼ばずに nil。MatchData は呼んだときの中身の複製を持つ。 -/
def strMatchBlkO (blk : List Value → St → Outcome Value) (bound : Nat) (s : String) (vs : List Value) (st : St) :
    Outcome Value :=
  match reStrSend s "match" vs with
  | .ok .nil => (.ok .nil, st)
  | .ok m => catchBrkO (blockLoop blk (itemNext [m]) 0 bound st) (fun ws st' => (.ok (ws.headD .nil), st'))
  | .error e => (.error e, st)

/-- `blockSendO`・`stepMoreO`・`hashBangSendO` のほかの場合に当てはまらない呼び出しのうち、書き換えのない String のブロックつきの
メソッド（`strBlockItems` と `gsub`・`sub`）。ほかは意味論の対象外。 -/
def strValBlockO (blk : List Value → St → Outcome Value) (bound : Nat) (v : Value) (f : String) (vs : List Value)
    (st : St) : Outcome Value :=
  match v, f, vs with
  | .str s, "gsub", [.str t] => strGsubBlkO blk bound true s t st
  | .str s, "sub", [.str t] => strGsubBlkO blk bound false s t st
  | .str s, "gsub", [.obj "Regexp" fs] => reGsubBlkO blk bound false true s (.obj "Regexp" fs) st
  | .str s, "sub", [.obj "Regexp" fs] => reGsubBlkO blk bound false false s (.obj "Regexp" fs) st
  | .str s, "scan", [.obj "Regexp" fs] => reScanBlkO blk bound false false v s (.obj "Regexp" fs) st
  -- docs/decisions/2026-12-22-string-block-more.md: ブロックが `$~` を読むもの
  | .str s, "%gsub_blk", [re] => reGsubBlkO (mdWholeBlk blk) bound true true s re st
  | .str s, "%sub_blk", [re] => reGsubBlkO (mdWholeBlk blk) bound true false s re st
  | .str s, "%scan_blk", [re] => reScanBlkO blk bound true false v s re st
  | .str s, "%scan_blks", [re] => reScanBlkO blk bound true true v s re st
  -- docs/decisions/2026-12-15-string-unpack.md: ブロックつきの `unpack` は値を順に渡して nil
  | .str s, "unpack", [.str t] => strItemsO blk bound .nil "unpack" (strUnpackItems s t) st
  | .str s, "match", vs => strMatchBlkO blk bound s vs st
  | .str s, f, vs => strItemsO blk bound v f (strBlockItems s f vs) st
  | v, f, vs => (.error (.outOfModel s!"{v.className}#{f} with a block and {vs.length} argument(s) is not in the semantics"), st)

/-- ブロックつきの `fetch_values`（docs/decisions/2026-12-22-string-block-more.md）のキー `k`（書き換えできる String なら中身）を、いまの Hash
（番地 `a`）で探す。見つからなければ `none`（CRuby の `rb_hash_fetch_values` は1つずつ `rb_hash_fetch` を呼ぶ）。 -/
def hashFetchKey (a : Nat) (k : Value) (st : St) : Except Error (Option Value) :=
  match hashGetF st.heap a with
  | some (es, _, _) =>
    match hashFind es (strDeref st.heap k) with
    | some r => .ok r
    | none => .error (.outOfModel "a Hash key other than Integer, String or Symbol")
  | none => .error danglingError

/-- 添字 `i` をいまの配列（番地 `a`）で探す。範囲の外なら `none`（array.rb の `indexes.map! { |i| fetch(i, &block) }`）。 -/
def aryFetchIdx (a : Nat) (i : Value) (st : St) : Except Error (Option Value) :=
  match arrGetF st.heap a, i with
  | some xs, .int i =>
    if !inInt64 i then .error (.outOfModel "Array#fetch_values with an Integer that is not a long")
    else
      let j := normIndex xs.length i
      .ok (if 0 ≤ j ∧ j < xs.length then some (xs.getD j.toNat .nil) else none)
  | some _, _ => .error (.outOfModel "Array#fetch_values with an index other than an Integer")
  | none, _ => .error danglingError

/-- 引数を1つ受け取り、`get` が見つけた値か、見つからなければブロックに引数を渡した値を返す。 -/
def fetchBlk (get : Value → St → Except Error (Option Value)) (blk : List Value → St → Outcome Value) (ws : List Value) (st : St) :
    Outcome Value :=
  match get (ws.headD .nil) st with
  | .ok (some v) => (.ok v, st)
  | .ok none => blk ws st
  | .error e => (.error e, st)

/-- ブロックつきの `fetch_values`: 引数を順に `fetchBlk` に渡した値の配列。 -/
def fetchValuesO (blk : List Value → St → Outcome Value) (bound : Nat) (get : Value → St → Except Error (Option Value))
    (ks : List Value) (st : St) : Outcome Value :=
  catchBrkO (blockLoop (fetchBlk get blk) (itemNext ks) 0 bound st) (fun rs st' => allocO "Array" (.arr rs) st')

/-- `blockSendO`・`stepMoreO` のほかの場合に当てはまらない呼び出しのうち、Hash の `select!`・`filter!`・`keep_if`・`reject!`・
`delete_if`（`hashKeepBangO`）。ほかは `strValBlockO`。 -/
def hashBangSendO (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (v : Value) (f : String) (vs : List Value)
    (st : St) : Outcome Value :=
  match v, f, vs with
  | .ref "Hash" a, "select!", [] => hashKeepBangO blk bound v a true true st
  | .ref "Hash" a, "filter!", [] => hashKeepBangO blk bound v a true true st
  | .ref "Hash" a, "keep_if", [] => hashKeepBangO blk bound v a true false st
  | .ref "Hash" a, "reject!", [] => hashKeepBangO blk bound v a false true st
  | .ref "Hash" a, "delete_if", [] => hashKeepBangO blk bound v a false false st
  -- 引数1つのブロックの Hash の `map`・`sum`・`count`（`pairBlockName`）: 組の配列を1つ渡す（`sum` は docs/decisions/2026-12-18-hash-sum-assoc.md）
  | .ref "Hash" a, "%map_assoc", [] => hashIterO (hashAssocBlk blk a) bound a (fun rs st' => allocO "Array" (.arr rs) st') st
  | .ref "Hash" a, "%sum_assoc", [] => hashIterO (hashAssocBlk blk a) bound a (fun rs st' => blockSumO mode (.int 0) rs st') st
  | .ref "Hash" a, "%sum_assoc", [i] => hashIterO (hashAssocBlk blk a) bound a (fun rs st' => blockSumInitO mode true i rs st') st
  | .ref "Hash" a, "%count_assoc", [] => hashIterO (hashAssocBlk blk a) bound a countTruthy st
  -- docs/decisions/2026-12-22-string-block-more.md
  | .ref "Hash" a, "fetch_values", ks => fetchValuesO blk bound (hashFetchKey a) ks st
  | .ref "Array" a, "fetch_values", is => fetchValuesO blk bound (aryFetchIdx a) is st
  | v, f, vs => strValBlockO blk bound v f vs st

/-- `blockSendO` のほかの場合に当てはまらない呼び出しのうち、終わりが Float の `n.step(m)`・`n.step(m, s)`（`numStepO`）と、終わりのない `n.step { ... }`・`n.step(nil, s) { ... }` と
キーワード引数の `n.step(by: s, to: m) { ... }`（`%step_kw`）。ほかは意味論の対象外。 -/
def stepMoreO (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (v : Value) (f : String) (vs : List Value) (st : St) :
    Outcome Value :=
  match v, f, vs with
  | .int _, "step", [.float m] => numStepO blk bound v (.float m) (.int 1) st
  | .int _, "step", [.float m, .int s] => numStepO blk bound v (.float m) (.int s) st
  | .int _, "step", [] => numStepO blk bound v .nil (.int 1) st
  | .int _, "step", [.nil] => numStepO blk bound v .nil (.int 1) st
  | .int _, "step", [.nil, s] => numStepO blk bound v .nil s st
  | .float _, "step", [] => numStepO blk bound v .nil (.int 1) st
  | .float _, "step", [.nil] => numStepO blk bound v .nil (.int 1) st
  | .float _, "step", [.nil, s] => numStepO blk bound v .nil s st
  | .int _, "%step_kw", kvs => numStepKwO blk bound v kvs st
  | .float _, "%step_kw", kvs => numStepKwO blk bound v kvs st
  -- Float の Range の `step` は `ruby_float_step`（`fstepO`）。Integer の Range が繰り返すほかのメソッドは、始まりが Float なら
  -- TypeError（`frangeIterErr`）
  -- 終わりのない Integer の Range の Integer の幅の `step` は終わりのない `a.step(nil, d)` と同じ値を渡す
  -- （`range_step` の `fixnum_endless`。幅が負なら減っていき、0 なら ArgumentError。Fixnum を越えたら意味論の対象外にするのは
  -- `infStepO` と同じ）。値は Range
  | .frange (.int a) .nil _, "step", [.int d] => infStepO blk bound v a d st
  -- 始まりのない Range のブロックつきの `step` は ArgumentError（`range_step` の `NIL_P(b)`）。String の Range の `step` は、
  -- 幅が Integer（省略は 1）なら `rb_str_upto_each` の要素を `k` 個ごとに（`strStepO`）、String なら `+` で進む（`strPlusNext`）
  | .frange .nil _ _, "step", _ => (.error (.exc "ArgumentError" "#step iteration for beginless ranges is meaningless"), st)
  | .frange (.str b) (.str e) x, "step", [] => strStepO blk bound v b (some e) x 1 st
  | .frange (.str b) .nil x, "step", [] => strStepO blk bound v b none x 1 st
  | .frange (.str b) (.str e) x, "step", [.int k] => strStepO blk bound v b (some e) x k st
  | .frange (.str b) .nil x, "step", [.int k] => strStepO blk bound v b none x k st
  | .frange (.str b) (.str e) x, "step", [.str t] =>
    catchBrkO (blockLoop blk (strPlusNext b t (some e) x) 0 bound st) (fun _ st' => (.ok v, st'))
  | .frange (.str b) .nil x, "step", [.str t] =>
    catchBrkO (blockLoop blk (strPlusNext b t none x) 0 bound st) (fun _ st' => (.ok v, st'))
  | .frange lo hi x, "step", [s] => fstepO blk bound v lo.toValue hi.toValue s x st
  -- 始まりが Integer で終わりが Float の Range の `each` は、始まりから1つずつ増やした Integer を、終わりと正確に比べて
  -- 越えない（端を含まなければ届かない）うちに渡す（CRuby の `range_each_func`。終わりが Float の無限大なら止まらない）
  | .frange (.int a) hi x, "each", [] => catchBrkO (blockLoop blk (frangeNext a hi x) 0 bound st) (fun _ st' => (.ok v, st'))
  -- 始まりのない Range の終わりが Integer なら、`reverse_each` は終わり（端を含まなければその1つ前）から1ずつ減らして渡し続ける
  -- （CRuby の `range_reverse_each` の `NIL_P(beg)` の枝。止まらないので値は返らない。Fixnum を越えたら意味論の対象外にするのは
  -- `infStepO` と同じ）。終わりのない Range の `reverse_each` は TypeError（`NIL_P(end)` の枝）
  | .frange .nil (.int b) x, "reverse_each", [] => infStepO blk bound v (if x then b - 1 else b) (-1) st
  -- String の Range の `each`（終わりのない Range も）と `String#upto`（`strUptoO`）
  | .frange (.str b) (.str e) x, "each", [] => strUptoO blk bound v b (some e) x st
  | .frange (.str b) .nil x, "each", [] => strUptoO blk bound v b none x st
  | .str b, "upto", [.str e] => strUptoO blk bound v b (some e) false st
  | .str b, "upto", [.str e, x] => strUptoO blk bound v b (some e) x.truthy st
  | .frange _ .nil _, "reverse_each", [] => (.error (.exc "TypeError" "can't iterate from NilClass"), st)
  | .frange lo _ _, f, vs =>
    if rangeIterBlockNames.contains f then (.error (frangeIterErr lo f), st)
    else (.error (.outOfModel s!"Range#{f} with a block and {vs.length} argument(s) on a Float Range is not in the semantics"), st)
  -- Hash の `select!` などは `hashBangSendO`（場合を増やすと `split` の負担が大きいので、残りの場合で分ける）
  | v, f, vs => hashBangSendO mode blk bound v f vs st

/-! ### ブロックつきの Array#sort・sort!（docs/decisions/2026-12-13-array-rest.md）

CRuby の `sort` はブロックを呼ぶ組と順が libc の `qsort_r` で決まる（`%obj_sort` と同じ。docs/decisions/2026-12-08-user-cmp-sort.md）ので、
意味論は手順を写さず、自分どうしでない組をすべてブロックで比べた符号の表を作り、表が全前順序で、等しい（0）組がどれも同じ値の
ときだけ、その順に並べる。ブロックが出力・ヒープ・変数を変えたら、例外・`break` などで抜けたら、Integer でない値を返したら対象外。 -/

/-- ブロックで `x` と `y` を比べた符号（`rb_cmpint` の Integer の場合）。ブロックが新しいオブジェクトを作ってもよい
（`[a.size, a] <=> [b.size, b]`。前からあったものと変数が同じなら、新しいものはどこからもたどれない）。 -/
def blkCmpO (blk : List Value → St → Outcome Value) (x y : Value) (st : St) : Outcome Int :=
  match blk [x, y] st with
  | (.ok (.int n), st2) =>
    if st2.out = st.out ∧ heapSame st.heap (st2.heap.take st.heap.length) = true ∧ st2.env = st.env ∧ st2.frames = st.frames then
      (.ok (if n < 0 then -1 else if n = 0 then 0 else 1), st2)
    else (.error (.outOfModel "Array#sort with a block that has a side effect"), st2)
  | (.ok _, st2) => (.error (.outOfModel "Array#sort with a block that returns a value other than an Integer"), st2)
  | (.error .outOfFuel, st2) => (.error .outOfFuel, st2)
  | (.error (.outOfModel m), st2) => (.error (.outOfModel m), st2)
  | (.error _, st2) => (.error (.outOfModel "Array#sort with a block that raises an exception or jumps"), st2)

/-- 表の `i` 行（`x` = `xs[i]` と、`j` から先の要素を比べる。自分どうしは呼ばずに 0）。 -/
def blkCmpRowO (blk : List Value → St → Outcome Value) (i : Nat) (x : Value) : Nat → List Value → St → Outcome (List Int)
  | _, [], st => (.ok [], st)
  | j, y :: ys, st =>
    if i = j then bindO (blkCmpRowO blk i x (j + 1) ys st) (fun r st' => (.ok (0 :: r), st'))
    else bindO (blkCmpO blk x y st) (fun c st1 => bindO (blkCmpRowO blk i x (j + 1) ys st1) (fun r st2 => (.ok (c :: r), st2)))

/-- 符号の表（`i` 行から先）。 -/
def blkCmpTableO (blk : List Value → St → Outcome Value) (all : List Value) : Nat → List Value → St → Outcome (List (List Int))
  | _, [], st => (.ok [], st)
  | i, x :: xs, st =>
    bindO (blkCmpRowO blk i x 0 all st) (fun r st1 => bindO (blkCmpTableO blk all (i + 1) xs st1) (fun t st2 => (.ok (r :: t), st2)))

/-- 符号の表 `t` が `xs` の全前順序で、等しい組がどれも同じ値か: 正方形で、反対称、「以下」が推移的、0 の組は同じ値。 -/
def cmpPreorderOk (t : List (List Int)) (xs : List Value) : Bool :=
  let r := List.range t.length
  t.length == xs.length && t.all (·.length == t.length) &&
  r.all (fun i => r.all fun j => i == j ||
    (cmpAt t i j == -cmpAt t j i && (cmpAt t i j != 0 || decide (xs.getD i .nil = xs.getD j .nil)))) &&
  r.all (fun i => r.all fun j => r.all fun k => !(cmpAt t i j ≤ 0 && cmpAt t j k ≤ 0) || cmpAt t i k ≤ 0)

/-- 並べた添字の隣どうしが、どれも表で「以下」か。 -/
def cmpChainLe (t : List (List Int)) : List Nat → Bool
  | i :: j :: r => cmpAt t i j ≤ 0 && cmpChainLe t (j :: r)
  | _ => true

/-- ブロックで比べて並べた列。全前順序で等しい組が同じ値なら、並べた列は1つに決まるので CRuby のどの手順でも同じ列になる。 -/
def sortBlockO (blk : List Value → St → Outcome Value) (xs : List Value) (st : St) : Outcome (List Value) :=
  bindO (blkCmpTableO blk xs 0 xs st) fun t st' =>
    if cmpPreorderOk t xs = true ∧ cmpChainLe t (idxSort t xs.length) = true then
      (.ok ((idxSort t xs.length).map (xs.getD · .nil)), st')
    else (.error (.outOfModel "Array#sort with a block that is not a consistent order (or ties between different values)"), st')

/-! ### Spinel モードのブロックつきの sort（docs/decisions/2026-12-22-sort-enumerator-rest.md）

等しい（0）組の値が違うとき（`sort { |a, b| a.size <=> b.size }`）や、比べ方が順序にならないとき（`sort { |v| v }`）は、
CRuby の結果は libc の `qsort_r` の手順で決まり、環境で変わる。Spinel は並べ替えの手順を生成する C のコードに自分で持つ
（下から幅を倍にしていくマージソートで、右の要素を先に取るのは値が正のときだけ）ので、Spinel モードはその手順どおりに並べる。 -/

/-- 左の列の先頭 `x`（残りは `xs`）を、右の列と突き合わせる。`rest` は `xs` を右の残りと突き合わせる手続き。 -/
def mergeLeftO (cmp : Value → Value → St → Outcome Int) (x : Value) (xs : List Value)
    (rest : List Value → St → Outcome (List Value)) : List Value → St → Outcome (List Value)
  | [], st => (.ok (x :: xs), st)
  | y :: ys, st => bindO (cmp x y st) fun c st1 =>
      if 0 < c then bindO (mergeLeftO cmp x xs rest ys st1) (fun r st2 => (.ok (y :: r), st2))
      else bindO (rest (y :: ys) st1) (fun r st2 => (.ok (x :: r), st2))

/-- 並んだ2つの列を1つにする（右の先頭を先に取るのは、左の先頭と比べた値が正のときだけ）。 -/
def mergeRunO (cmp : Value → Value → St → Outcome Int) : List Value → List Value → St → Outcome (List Value)
  | [], ys, st => (.ok ys, st)
  | x :: xs, ys, st => mergeLeftO cmp x xs (mergeRunO cmp xs) ys st

/-- 隣どうしの列を2つずつ1つにする（余った最後の列はそのまま）。 -/
def mergePassO (cmp : Value → Value → St → Outcome Int) : List (List Value) → St → Outcome (List (List Value))
  | a :: b :: r, st => bindO (mergeRunO cmp a b st) fun m st1 =>
      bindO (mergePassO cmp r st1) (fun ms st2 => (.ok (m :: ms), st2))
  | rs, st => (.ok rs, st)

/-- 列が1つになるまで繰り返す。1回で列の数は半分（切り上げ）になるので、列の数だけ繰り返せば足りる。 -/
def mergeAllO (cmp : Value → Value → St → Outcome Int) : Nat → List (List Value) → St → Outcome (List Value)
  | 0, rs, st => (.ok rs.flatten, st)
  | n + 1, rs, st => bindO (mergePassO cmp rs st) (fun rs' st1 => mergeAllO cmp n rs' st1)

/-- Spinel の手順で並べた列。 -/
def spinelSortO (blk : List Value → St → Outcome Value) (xs : List Value) (st : St) : Outcome (List Value) :=
  mergeAllO (blkCmpO blk) xs.length (xs.map ([·])) st

/-- ブロックで比べて並べた列: どの手順でも同じ列になるなら（`sortBlockO`）それ、ならなければ Spinel モードだけ Spinel の手順の列。 -/
def sortBlockModeO (mode : IntMode) (blk : List Value → St → Outcome Value) (xs : List Value) (st : St) : Outcome (List Value) :=
  match sortBlockO blk xs st with
  | (.error (.outOfModel m), st') => match mode with
    | .cruby => (.error (.outOfModel m), st')
    | .spinel => spinelSortO blk xs st
  | r => r

/-- 番地 `a` の配列のブロックつきの `sort`（新しい配列）・`sort!`（`bang`。長さが 2 以上なら並べた列で置き換えて配列そのもの）。 -/
def arySortBlockO (mode : IntMode) (blk : List Value → St → Outcome Value) (a : Nat) (bang : Bool) (st : St) : Outcome Value :=
  match arrGet st.heap a with
  | some xs => bindO (sortBlockModeO mode blk xs st) (fun ys st' =>
      if bang then (.ok (.ref "Array" a), if xs.length ≤ 1 then st' else st'.setHeap a (.arr ys))
      else allocO "Array" (.arr ys) st')
  | none => match arrGetF st.heap a with
    | some xs =>
      if bang then (.error (frozenErr st.heap (.ref "Array" a)), st)
      else bindO (sortBlockModeO mode blk xs st) (fun ys st' => allocO "Array" (.arr ys) st')
    | none => (.error danglingError, st)

/-- ブロックつきの組み込みメソッド。`bound` は繰り返しの上限（尽きたら fuel 切れ）。
- `ary.each { |x| ... }`: 要素ごとにブロックを呼び、`ary` を返す
- `ary.map { |x| ... }`: ブロックの値を集めた新しい配列を返す
- `n.times { |i| ... }`: 0 から n - 1 までブロックを呼び、`n` を返す
- `(a..b).each { |i| ... }`・`(a..b).map { |i| ... }`
- 配列・Range・Hash の `select`（別名 `filter`）・`reject`・`sum`、Hash の `map`
- 配列・Range・Hash の `count`、配列・Range の `inject`（別名 `reduce`）
- 配列・Range の `each_with_index`
- Integer の `upto`・`downto`、String の `each_char`、配列の `each_slice` -/
def blockSendO (mode : IntMode) (blk : List Value → St → Outcome Value) (bound : Nat) (v : Value) (f : String)
    (vs : List Value) (st : St) : Outcome Value :=
  match v, f, vs with
  | .ref "Array" a, "each", [] => catchBrkO (blockLoop blk (arrNext a) 0 bound st) (fun _ st' => (.ok v, st'))
  | .ref "Array" a, "map", [] => catchBrkO (blockLoop blk (arrNext a) 0 bound st) (fun ws st' => allocO "Array" (.arr ws) st')
  -- ブロックつきの `sort`・`sort!`（`sortBlockO`。`sort!` は長さが 2 以上なら並べた列で置き換える）
  | .ref "Array" a, "sort", [] => arySortBlockO mode blk a false st
  | .ref "Array" a, "sort!", [] => arySortBlockO mode blk a true st
  | .int n, "times", [] => catchBrkO (blockLoop blk (timesNext n) 0 bound st) (fun _ st' => (.ok v, st'))
  -- `(a..b).each { |i| ... }` は a から b まで（`a...b` なら b の手前まで）ブロックを呼び、Range を返す。`map` は値を集めた配列
  | .range a b x, "each", [] => catchBrkO (blockLoop blk (rangeNext a b x) 0 bound st) (fun _ st' => (.ok v, st'))
  | .range a b x, "map", [] =>
    catchBrkO (blockLoop blk (rangeNext a b x) 0 bound st) (fun ws st' => allocO "Array" (.arr ws) st')
  -- `h.each { |k, v| ... }`・`h.each_pair { |k, v| ... }`
  | .ref "Hash" a, "each", [] => hashEachO blk bound v a st
  -- Hash の Enumerable の本体が呼ぶ `each`（組の配列を1つ渡す。`%` を含むので Ruby からは呼べない）
  | .ref "Hash" a, "%each_assoc", [] => hashIterO (hashAssocBlk blk a) bound a (fun _ st' => (.ok v, st')) st
  | .ref "Hash" a, "each_pair", [] => hashEachO blk bound v a st
  -- 配列の `select`・`filter`・`reject`・`sum`
  | .ref "Array" a, "select", [] =>
    catchBrkO (blockLoop (postBlk blk (arrIdxPre a) (arrSelPost a)) (arrIdxNext a) 0 bound st)
      (fun rs st' => allocO "Array" (.arr (selVals rs)) st')
  | .ref "Array" a, "filter", [] =>
    catchBrkO (blockLoop (postBlk blk (arrIdxPre a) (arrSelPost a)) (arrIdxNext a) 0 bound st)
      (fun rs st' => allocO "Array" (.arr (selVals rs)) st')
  | .ref "Array" a, "reject", [] =>
    catchBrkO (blockLoop (postBlk blk preId (keepPost false)) (arrNext a) 0 bound st)
      (fun rs st' => allocO "Array" (.arr (selVals rs)) st')
  | .ref "Array" a, "sum", [] => catchBrkO (blockLoop blk (arrNext a) 0 bound st) (fun rs st' => blockSumO mode (.int 0) rs st')
  | .ref "Array" a, "sum", [i] => catchBrkO (blockLoop blk (arrNext a) 0 bound st) (fun rs st' => blockSumInitO mode false i rs st')
  -- Range の `select`・`filter`・`reject`・`sum`
  | .range a b x, "select", [] =>
    catchBrkO (blockLoop (postBlk blk preId (keepPost true)) (rangeNext a b x) 0 bound st)
      (fun rs st' => allocO "Array" (.arr (selVals rs)) st')
  | .range a b x, "filter", [] =>
    catchBrkO (blockLoop (postBlk blk preId (keepPost true)) (rangeNext a b x) 0 bound st)
      (fun rs st' => allocO "Array" (.arr (selVals rs)) st')
  | .range a b x, "reject", [] =>
    catchBrkO (blockLoop (postBlk blk preId (keepPost false)) (rangeNext a b x) 0 bound st)
      (fun rs st' => allocO "Array" (.arr (selVals rs)) st')
  | .range a b x, "sum", [] =>
    catchBrkO (blockLoop blk (rangeNext a b x) 0 bound st) (fun rs st' => blockSumO mode (.int 0) rs st')
  | .range a b x, "sum", [i] =>
    catchBrkO (blockLoop blk (rangeNext a b x) 0 bound st) (fun rs st' => blockSumInitO mode true i rs st')
  -- Hash の `map`（配列）・`select`・`filter`・`reject`（新しい Hash。既定値は nil）・`sum`
  | .ref "Hash" a, "map", [] => hashIterO (hashEntryBlk blk a) bound a (fun rs st' => allocO "Array" (.arr rs) st') st
  | .ref "Hash" a, "select", [] => hashSelO blk bound a true st
  | .ref "Hash" a, "filter", [] => hashSelO blk bound a true st
  | .ref "Hash" a, "reject", [] => hashSelO blk bound a false st
  | .ref "Hash" a, "sum", [] => hashIterO (hashEntryBlk blk a) bound a (fun rs st' => blockSumO mode (.int 0) rs st') st
  | .ref "Hash" a, "sum", [i] => hashIterO (hashEntryBlk blk a) bound a (fun rs st' => blockSumInitO mode true i rs st') st
  -- `count { ... }`（配列・Range・Hash）、`inject`・`reduce`（配列・Range。初期値はあってもなくてもよい）
  | .ref "Array" a, "count", [] => catchBrkO (blockLoop blk (arrNext a) 0 bound st) countTruthy
  | .range a b x, "count", [] => catchBrkO (blockLoop blk (rangeNext a b x) 0 bound st) countTruthy
  | .ref "Hash" a, "count", [] => hashIterO (hashEntryBlk blk a) bound a countTruthy st
  | .ref "Array" a, "inject", [] => injectO blk (arrNext a) bound none st
  | .ref "Array" a, "inject", [i] => injectO blk (arrNext a) bound (some i) st
  | .ref "Array" a, "reduce", [] => injectO blk (arrNext a) bound none st
  | .ref "Array" a, "reduce", [i] => injectO blk (arrNext a) bound (some i) st
  | .range a b x, "inject", [] => injectO blk (rangeNext a b x) bound none st
  | .range a b x, "inject", [i] => injectO blk (rangeNext a b x) bound (some i) st
  | .range a b x, "reduce", [] => injectO blk (rangeNext a b x) bound none st
  | .range a b x, "reduce", [i] => injectO blk (rangeNext a b x) bound (some i) st
  -- `each_with_index { |x, i| ... }`（配列・Range。レシーバを返す）
  | .ref "Array" a, "each_with_index", [] => eachIdxO blk (arrNext a) bound v st
  | .range a b x, "each_with_index", [] => eachIdxO blk (rangeNext a b x) bound v st
  -- `n.upto(m) { |i| ... }`・`n.downto(m) { |i| ... }`（受け手を返す）、`s.each_char { |c| ... }`（受け手を返す）、
  -- `ary.each_slice(k) { |sl| ... }`
  | .int n, "upto", [.int m] => catchBrkO (blockLoop blk (rangeNext n m false) 0 bound st) (fun _ st' => (.ok v, st'))
  | .int n, "downto", [.int m] => catchBrkO (blockLoop blk (downNext n m) 0 bound st) (fun _ st' => (.ok v, st'))
  | .str s, "each_char", [] => catchBrkO (blockLoop blk (charNext s) 0 bound st) (fun _ st' => (.ok v, st'))
  | .ref "Array" a, "each_slice", [.int k] => eachSliceO blk bound v a k st
  -- `each_with_object(memo) { |x, memo| ... }`（配列・Range。memo を返す）、`(a..b).step(s) { |i| ... }`・
  -- `n.step(m) { |i| ... }`・`n.step(m, s) { |i| ... }`（Integer だけ。受け手を返す）
  | .ref "Array" a, "each_with_object", [m] =>
    catchBrkO (blockLoop (memoBlk blk m) (arrNext a) 0 bound st) (fun _ st' => (.ok m, st'))
  | .range a b x, "each_with_object", [m] =>
    catchBrkO (blockLoop (memoBlk blk m) (rangeNext a b x) 0 bound st) (fun _ st' => (.ok m, st'))
  | .range a b x, "step", [.int s] => stepO blk bound v a b x s st
  -- 幅を省いた `(a..b).step { |i| ... }` は幅 1（CRuby 4.0.4 の `range_step`。docs/decisions/2026-12-12-range-methods.md）
  | .range a b x, "step", [] => stepO blk bound v a b x 1 st
  | .int n, "step", [.int m] => stepO blk bound v n m false 1 st
  | .int n, "step", [.int m, .int s] => stepO blk bound v n m false s st
  -- Float が絡む `step`（`ruby_float_step`）。`(a..b).step(0.5)`・`n.step(2.0)`・`1.0.step(2.0, 0.5)` など
  -- （引数の組み合わせごとに書く。数でない引数は最後の場合で意味論の対象外）
  | .range a b x, "step", [.float s] => fstepO blk bound v (.int a) (.int b) (.float s) x st
  -- `n.step(m)`・`n.step(m, s)`（m は Float、s は Integer）は `stepMoreO`（終わりが幅の向きの Float の無限大なら Integer を渡す）
  | .int n, "step", [.int m, .float s] => fstepO blk bound v (.int n) (.int m) (.float s) false st
  | .int n, "step", [.float m, .float s] => fstepO blk bound v (.int n) (.float m) (.float s) false st
  | .float f, "step", [.int m] => fstepO blk bound v (.float f) (.int m) (.int 1) false st
  | .float f, "step", [.float m] => fstepO blk bound v (.float f) (.float m) (.int 1) false st
  | .float f, "step", [.int m, .int s] => fstepO blk bound v (.float f) (.int m) (.int s) false st
  | .float f, "step", [.int m, .float s] => fstepO blk bound v (.float f) (.int m) (.float s) false st
  | .float f, "step", [.float m, .int s] => fstepO blk bound v (.float f) (.float m) (.int s) false st
  | .float f, "step", [.float m, .float s] => fstepO blk bound v (.float f) (.float m) (.float s) false st
  -- 終わりのない `step` とキーワード引数の `step`（`stepMoreO`。場合を増やすと `split` の負担が大きいので、残りの場合で分ける）
  | v, f, vs => stepMoreO mode blk bound v f vs st

/-! ## yield（docs/decisions/2026-11-30-yield.md）

ユーザー定義のクラスのメソッドにはブロックを渡せる。ブロックは呼び出しの外に出ない（Proc にならない）ので、
呼ばれたメソッドの中の `yield` だけが呼ぶ。

- 評価器はブロックを「引数の値のリストと状態から結果を返す関数」（`Blk`）として、メソッドの本体の評価に渡す
  （`eval` の最後の引数）。ブロックなしの呼び出しでも、いま持っているブロックをそのまま渡す（使われない）
- ブロックを渡して呼んだメソッドのローカル変数には `blockMarker` が入る（`invokeBlockO`）。`yield` はこれがなければ
  LocalJumpError（ブロックなしで呼ばれた）。ブロックなしの呼び出しはローカル変数を作り直すので、印は引き継がれない
- ブロックの本体は呼び出し元のローカル変数の上で動く。メソッドを呼んでいる間、呼び出し元の変数は `St.frames` に積んでおき、
  `yield` はそれを取り出して本体を実行し、終わったら書き戻す（`yieldBlkO`）。メソッドから戻ったら、積んだ変数を
  呼び出し元の変数に戻す（`callBlockO`） -/

/-- 渡されたブロック（引数の値のリストと状態から結果を返す）。 -/
abbrev Blk := List Value → St → Outcome Value

/-- ブロックなしで呼ばれたメソッドの中の `yield`（CRuby も Spinel も同じ例外。2026-11-30 に確認）。 -/
def noBlockError : Error := .exc "LocalJumpError" "no block given (yield)"

/-- `yield(vs)`: いまのメソッドに渡されたブロックを呼ぶ。 -/
def yieldO (blk : Option Blk) (vs : List Value) (st : St) : Outcome Value :=
  match List.lookup blockMarker st.env with
  | none => (.error noBlockError, st)
  | some _ =>
    match blk with
    | some b => b vs st
    | none => (.error danglingError, st)

/-- `yield` で呼ばれるブロック。呼び出し元のローカル変数（`frames` の先頭）に引数を束縛して本体 `run` を実行し、
ブロックの中だけの変数を戻して `frames` に書き戻す。引数の数が合わなければ、足りない分は nil、多い分は捨てる
（Ruby の Proc と同じ。配列1つの分解は `yieldArgs`）。例外や `break`（本体のものも、本体から伝わってきた外のブロックのものも）で
抜けたときも、同じように変数を戻し、`frames` の残りは本体の後のものを使う（本体の中の `yield` が書き戻した、さらに外の呼び出し元の
変数を消さない）。 -/
def yieldBlkO (ps ls : List String) (run : St → Outcome Value) (ws : List Value) (st : St) : Outcome Value :=
  match st.frames with
  | [] => (.error danglingError, st)
  | E :: F =>
    excO (fun s => { s with env := st.env, frames := restoreVars E ls s.env :: s.frames })
      (handleO (retToO (.retOut F.length) (run { st with env := bindParams E ps (yieldArgs ps ws st.heap), frames := F }))
        (fun v s => (.ok v, { s with env := st.env, frames := restoreVars E ls s.env :: s.frames }))
        (fun v s => (.error (.brkOut F.length v), s)))

/-- 積んだ呼び出し元の変数を戻した状態（例外で抜けたとき）。`frames` は積んだ1つを取り除いた残り（
呼び出しの中の `yield` が書き戻した、さらに外の呼び出し元の変数を消さない。例外のときも呼び出しの中は積んだ分を戻しているので、
残りの長さは呼び出す前と同じ。docs/decisions/2026-12-05-uniq-receiver-mut.md）。 -/
def popFrameSt (st s : St) : St := { s with env := s.frames.headD st.env, frames := s.frames.tail }

/-- ブロックを渡した呼び出しから値 `v` で戻る: 積んだ（ブロックが書き換えたかもしれない）呼び出し元の変数を戻す。 -/
def popFrameO (v : Value) (s : St) : Outcome Value :=
  match s.frames with
  | E :: F => (.ok v, { s with env := E, frames := F })
  | [] => (.error danglingError, s)

/-- ブロックを渡してメソッドを呼ぶ（`inv` がメソッドの呼び出し）。呼んでいる間は呼び出し元のローカル変数を
`frames` に積み、戻ったら（ブロックが書き換えたかもしれない）積んだ変数を呼び出し元の変数にする。
ブロックの `break v` は、`yieldBlkO` が `brkOut d v`（`d` はブロックの中の `frames` の長さ）にして伝える。`d` がこの呼び出しの直前の
`frames` の長さと同じなら、このブロックを渡した呼び出しなので、値 v で戻る。 -/
def callBlockO (inv : St → Outcome Value) (st : St) : Outcome Value :=
  match inv { st with frames := st.env :: st.frames } with
  | (.ok v, s) => popFrameO v s
  | (.error (.brkOut d v), s) => if d = st.frames.length then popFrameO v s else (.error (.brkOut d v), popFrameSt st s)
  | (.error (.retOut d v), s) => (.error (if d = st.frames.length then .ret v else .retOut d v), popFrameSt st s)
  -- 例外などで抜けたら、積んだ呼び出し元の変数を戻す（ブロックを渡したメソッドのローカル変数は `invokeBlockO` では戻さず、ここで戻す）
  | (.error e, s) => (.error e, excFix (popFrameSt st) e s)

/-- 書き換えできる String（番地 `a`）の `each_byte` などの `i` 回目: いまの中身の UTF-8 の `i` 番目のバイト（CRuby の
`rb_str_enumerate_bytes` は毎回いまの長さと中身を読む。呼んだときの中身が ASCII なら `each_codepoint`・`codepoints` も同じ
（`rb_str_enumerate_codepoints` は1バイトの文字だけの文字列なら `rb_str_enumerate_bytes` を呼ぶ）。docs/decisions/2026-12-17-utf8-mutable.md）。 -/
def refByteNext (a : Nat) (i : Nat) (st : St) : Option Value :=
  match strGetF st.heap a with
  | some s => (strByteVals s)[i]?
  | none => match byteGet st.heap a with
    | some (_, bs) => bs[i]?.map fun (b : Nat) => Value.int b
    | none => none

/-- `refByteNext` の繰り返しが止まったあと（長さまで読んだ）: 自分を返す。 -/
def refBytesEndO (a : Nat) (st : St) : Outcome Value :=
  match strGetF st.heap a with
  | some _ => (.ok (.ref "String" a), st)
  | none => if isByteRef st.heap (.ref "String" a) then (.ok (.ref "String" a), st) else (.error danglingError, st)

/-- 書き換えできる String で、呼んだときの中身の複製を回すブロックつきのメソッド（`chars`・`each_line`・`lines`。CRuby の
`rb_str_enumerate_chars`・`rb_str_enumerate_lines` は `rb_str_new_frozen` の複製を読む）が渡す値。 -/
def strSnapItems (s : String) (f : String) (vs : List Value) : Option (List Value) :=
  if f = "chars" ∨ f = "each_line" ∨ f = "lines" ∨ f = "each_grapheme_cluster" ∨ f = "grapheme_clusters" then
    strBlockItems s f vs
  else none

/-! ### 中身を読みながらブロックを呼ぶ String のメソッド（docs/decisions/2026-12-22-string-block-more.md）

`gsub`・`gsub!`・`sub!`・`scan`・`split` は、CRuby ではブロックが受け手を書き換えると RuntimeError（`str_mod_check`: 長さか、中身の
置き場所が変わったか）。置き場所は値からはわからないので、読んでいる間は受け手（と書き換えできる String のパターン）を `strLock` にして
おき、ブロックが書き換えたら意味論の対象外にする。長さが変わった `gsub!`・`sub!`・`scan` だけは、CRuby も Spinel も RuntimeError。 -/

/-- 番地 `as` の String を読んでいる途中にして `run` を動かし、終わったら（例外や `break` で抜けても）戻す。
すでに読んでいる途中のもの（同じ String の入れ子の `gsub`）は、外側が戻す。 -/
def strLockO (as : List Nat) (run : St → Outcome Value) (st : St) : Outcome Value :=
  let new := as.filter (fun a => !strIsLocked st.heap a)
  let r := run (new.foldl strLock st)
  (r.1, new.foldl strUnlock r.2)

/-- 中身を読みながら呼ぶブロック: 戻ったときに、受け手（番地 `a`、呼んだときの中身 `s`）やパターン（番地 `ps`）を書き換えていたら例外。 -/
def strLockBlk (f : String) (a : Nat) (s : String) (ps : List Nat) (blk : List Value → St → Outcome Value) (ws : List Value)
    (st : St) : Outcome Value :=
  bindO (blk ws st) (fun v st1 =>
    if (a :: ps).all (strIsLocked st1.heap) then (.ok v, st1)
    else if ["gsub!", "%gsub_pack!", "sub!", "scan", "%gsub_blk!", "%sub_blk!", "%scan_blk", "%scan_blks"].contains f ∧
        ps.all (strIsLocked st1.heap) ∧ ((strGetF st1.heap a).any (fun t => t.utf8ByteSize ≠ s.utf8ByteSize)) = true then
      (.error (.exc "RuntimeError" "string modified"), st1)
    else (.error (.outOfModel s!"String#{f} with a block that modifies the String"), st1))

/-- `gsub!`・`sub!` のブロックつきの呼び出し: 当たらなければ nil、当たれば置き換えた中身に書き換えて自分を返す
（CRuby 4.0.4 の `str_gsub`・`rb_str_sub_bang`。書き換えるのはブロックをみな呼んだ後）。 -/
def gsubBangO (blk : List Value → St → Outcome Value) (bound : Nat) (a : Nat) (f : String)
    (pl : Option (List Value × (List String → String))) (st : St) : Outcome Value :=
  match pl with
  | some pl => if pl.1.isEmpty then (.ok .nil, st) else gsubRunO blk bound pl.1 pl.2 (strSetO a) st
  | none => (.error (.outOfModel s!"String#{f} with a block and these arguments is not in the semantics"), st)

/-- Enumerator の `%each_pack` が `gsub!` に渡すブロックの値の扱い（docs/decisions/2026-12-22-sort-enumerator-rest.md）。 -/
inductive PackRet where
  /-- 利用者のブロックの値（CRuby の `enumerator_with_index_i` が返すもの） -/
  | user
  /-- nil（CRuby の `collect_all`・`collect_i`・`find_all_i` などが返すもの。置き換えると一致したところが消える） -/
  | discard

/-- `%each_pack` を呼んだメソッドの変数 `caller` と、そのメソッドを呼んだ側の変数 `outer` から、ブロックの値の扱いを決める。
意味論の Enumerable の本体は、CRuby の C の関数が nil を返すところでも自分の計算の値を返すので、値からは区別できない。
- 集める配列 `%r` を持ち、引数 `%a` のない本体（`to_a`・`map`・`select`・`sort_by` など）: nil
- 添字 `%i` を持ち、`%r` も Lazy の前の段 `%s` もない本体（`with_index`・`each_with_index`）: 利用者のブロックの値。ただし、`with_index` を重ねた
  Enumerator から呼ばれた（呼んだ側の self も Enumerator）なら、さらに外のメソッドで決まるので意味論の対象外
- ほか（`each_slice(n)`・`with_object(o)`・`first(n)`・`count` など）は意味論の対象外 -/
def packRet? (h : Heap) (caller outer : Env) : Option PackRet :=
  let isArr : Bool := match List.lookup enumR caller with
    | some (.ref "Array" b) => (arrGet h b).isSome
    | _ => false
  let onEnumr : Bool := match List.lookup selfKey outer with
    | some (.ref "Enumerator" _) => true
    | _ => false
  if isArr && (List.lookup cmpA caller).isNone then some .discard
  else if (List.lookup enumI caller).isSome && (List.lookup enumR caller).isNone &&
      (List.lookup enumS caller).isNone && !onEnumr then some .user
  else none

/-- `strLockO` の中で動かす本体。`vs` は中身を読んである引数。 -/
def strMutRunO (blk : List Value → St → Outcome Value) (bound : Nat) (a : Nat) (s : String) (f : String) (vs : List Value)
    (st : St) : Outcome Value :=
  match f, vs with
  | "gsub!", [p] => gsubBangO blk bound a f (gsubPlan false true s p) st
  | "sub!", [p] => gsubBangO blk bound a f (gsubPlan false false s p) st
  -- `gsub!` の Enumerator の `with_index`・`to_a` など。`frames` の先頭は `%each_pack` を呼んだメソッドの変数で、
  -- その次は、そのメソッドがブロックつきで呼ばれたときの呼び出し元の変数
  | "%gsub_pack!", [p] =>
    match st.frames with
    | caller :: outers =>
      match packRet? st.heap caller (outers.headD []) with
      | some .user => gsubBangO blk bound a f (gsubPlan false true s p) st
      | some .discard => gsubBangO (fun ws s1 => bindO (blk ws s1) (fun _ s2 => (.ok .nil, s2))) bound a f (gsubPlan false true s p) st
      | none => (.error (.outOfModel "this Enumerable method on the Enumerator of String#gsub!"), st)
    | [] => (.error danglingError, st)
  | "%gsub_blk!", [p] => gsubBangO (mdWholeBlk blk) bound a f (gsubPlan true true s p) st
  | "%sub_blk!", [p] => gsubBangO (mdWholeBlk blk) bound a f (gsubPlan true false s p) st
  -- 受け手を返すもの
  | "scan", [.obj "Regexp" fs] => reScanBlkO blk bound false false (.ref "String" a) s (.obj "Regexp" fs) st
  | "%scan_blk", [re] => reScanBlkO blk bound true false (.ref "String" a) s re st
  | "%scan_blks", [re] => reScanBlkO blk bound true true (.ref "String" a) s re st
  | "scan", vs => strItemsO blk bound (.ref "String" a) "scan" (strBlockItems s "scan" vs) st
  | "split", vs => strItemsO blk bound (.ref "String" a) "split" (strBlockItems s "split" vs) st
  -- 新しい値を返すもの
  | "gsub", vs => strValBlockO blk bound (.str s) "gsub" vs st
  | "%gsub_blk", vs => strValBlockO blk bound (.str s) "%gsub_blk" vs st
  | "unpack", vs => strValBlockO blk bound (.str s) "unpack" vs st
  | f, _ => (.error (.outOfModel s!"String#{f} with a block on a mutable String"), st)

/-- 書き換えできる String の番地（引数のパターン）。 -/
def strRefAddrs (vs : List Value) : List Nat :=
  vs.filterMap fun
    | .ref "String" a => some a
    | _ => none

/-- 書き換えできる String（番地 `a`、中身 `s`）の、中身を読みながらブロックを呼ぶメソッド。 -/
def strMutBlkO (blk : List Value → St → Outcome Value) (bound : Nat) (a : Nat) (s : String) (f : String) (vs : List Value)
    (st : St) : Outcome Value :=
  -- 凍結した String: 書き換えるメソッドはブロックを呼ぶ前に FrozenError、読むメソッドは書き換わらないので印をつけずに回す
  if isFrozenAt st.heap a then
    if ["gsub!", "%gsub_pack!", "sub!", "%gsub_blk!", "%sub_blk!"].contains f then (.error (frozenErr st.heap (.ref "String" a)), st)
    else if (strRefAddrs vs).isEmpty then strMutRunO blk bound a s f vs st
    else (.error (.outOfModel s!"String#{f} with a block on a frozen String and a mutable pattern"), st)
  else
  strLockO (a :: strRefAddrs vs)
    (strMutRunO (strLockBlk f a s (strRefAddrs vs) blk) bound a s f (vs.map (strDeref st.heap))) st

/-- 書き換えできる String（番地 `a`）への組み込みのブロックつきのメソッド。`each_char`・`chars`・`each_line`・`lines` は
呼んだときの中身を回し、`each_byte`・`bytes` はいまの中身を読みながら回す。`each_codepoint`・`codepoints` は、呼んだときの中身が
ASCII ならいまの中身のバイトを読みながら、そうでなければ呼んだときの中身の文字の番号を回す（CRuby の `rb_str_enumerate_codepoints` は
1バイトの文字だけでない文字列を `rb_str_new_frozen` で複製する）。どれも自分を返す。
`sub` は呼んだときの中身の複製に置き換える。`split`・`scan`・`gsub` などは `strMutBlkO`。 -/
def strBlockO (blk : List Value → St → Outcome Value) (bound : Nat) (a : Nat) (f : String) (vs : List Value) (st : St) :
    Outcome Value :=
  match f, vs, strGetF st.heap a with
  | "each_char", [], some s => catchBrkO (blockLoop blk (charNext s) 0 bound st) (fun _ st' => (.ok (.ref "String" a), st'))
  | "each_byte", [], some _ | "bytes", [], some _ =>
    catchBrkO (blockLoop blk (refByteNext a) 0 bound st) (fun _ st' => refBytesEndO a st')
  | "each_codepoint", [], some s | "codepoints", [], some s =>
    if isAscii s then catchBrkO (blockLoop blk (refByteNext a) 0 bound st) (fun _ st' => refBytesEndO a st')
    else catchBrkO (blockLoop blk (itemNext (s.toList.map (fun c => .int c.toNat))) 0 bound st)
      (fun _ st' => (.ok (.ref "String" a), st'))
  -- docs/decisions/2026-12-13-string-misc.md: `upto` は呼んだときの中身から始める（CRuby の `rb_str_upto_each` は始まりを複製する）
  | "upto", [e], some s =>
    match strDeref st.heap e with
    | .str e => strUptoO blk bound (.ref "String" a) s (some e) false st
    | _ => (.error (.outOfModel "String#upto with an argument that is not a String"), st)
  | "upto", [e, x], some s =>
    match strDeref st.heap e with
    | .str e => strUptoO blk bound (.ref "String" a) s (some e) x.truthy st
    | _ => (.error (.outOfModel "String#upto with an argument that is not a String"), st)
  | "match", vs, some s => strMatchBlkO blk bound s (vs.map (strDeref st.heap)) st
  -- docs/decisions/2026-12-16-string-to-c-sub-block.md: ブロックつきの `sub` は、呼んだときの中身の複製を書き換えて返す（CRuby 4.0.4 の
  -- `rb_str_sub` は `str_duplicate` した複製に `rb_str_sub_bang` を呼ぶので、ブロックが受け手を書き換えても複製は変わらない）
  | "sub", vs, some s => strValBlockO blk bound (.str s) "sub" (vs.map (strDeref st.heap)) st
  | "%sub_blk", vs, some s => strValBlockO blk bound (.str s) "%sub_blk" vs st
  | f, vs, some s =>
    match strSnapItems s f vs with
    | some ys => catchBrkO (blockLoop blk (itemNext ys) 0 bound st) (fun _ st' => (.ok (.ref "String" a), st'))
    | none => strMutBlkO blk bound a s f vs st
  | "each_byte", [], none =>
    if isByteRef st.heap (.ref "String" a) then catchBrkO (blockLoop blk (refByteNext a) 0 bound st) (fun _ st' => refBytesEndO a st')
    else (.error danglingError, st)
  -- docs/decisions/2026-12-24-byte-literals.md: バイト列の String の `each_char` は、呼んだときの中身の文字（壊れた所は1バイト）を回す
  | "each_char", [], none =>
    match byteCharItems a st with
    | some (cs, st1) => catchBrkO (blockLoop blk (itemNext cs) 0 bound st1) (fun _ st' => (.ok (.ref "String" a), st'))
    | none => (.error (.outOfModel "String#each_char of a byte String"), st)
  | f, _, _ => (.error (.outOfModel s!"String#{f} with a block on a mutable String"), st)

/-- 引数が1つのブロック（`ps` が名前1つ）を Hash の `each`・`each_pair`・`map`・`sum`・`count` に渡すときに呼ぶ名前
（docs/decisions/2026-12-12-hash-one-param-block.md）。CRuby の `each_pair` はブロックの引数が2つ以上ならキーと値の2つを、
そうでなければ組の新しい配列 `[k, v]` を1つ渡す（`rb_block_pair_yield_optimizable`）。`map`・`sum`・`count` は Enumerable の
本体から `each` を呼ぶので、いつも組の配列を渡す。引数が2つ以上のブロックは配列を分解するので、組の配列を渡すのは引数が1つのときだけ
違いが出る。そのときは組の配列を1つ渡す内部のメソッド（`%` を含むので Ruby からは呼べない）に替える。ほかはそのまま。 -/
def pairRename (ps : List String) (v : Value) (f : String) : Option String :=
  match ps, v with
  | [_], .ref "Hash" _ =>
    if f = "each" ∨ f = "each_pair" then some "%each_assoc"
    else if f = "map" then some "%map_assoc"
    else if f = "sum" then some "%sum_assoc"
    else if f = "count" then some "%count_assoc"
    else none
  | _, _ => none

/-- 引数 `ps` のブロックを `v.f` に渡すときに呼ぶ名前（`pairRename`。替えないものはそのまま）。 -/
def pairBlockName (ps : List String) (v : Value) (f : String) : String := (pairRename ps v f).getD f

/-- `pairBlockName ps v f` を `k` に渡す。替えないときは `f` をそのまま渡す（評価器で計算するときに、呼ぶ名前が
文字列のリテラルのまま `blockSendO` の場合分けに届くようにする。届く値は `pairBlockName` と同じ: `withPairName_eq`）。 -/
def withPairName (ps : List String) (v : Value) (f : String) (k : String → α) : α :=
  match pairRename ps v f with
  | some g => k g
  | none => k f

theorem withPairName_eq (ps : List String) (v : Value) (f : String) (k : String → α) :
    withPairName ps v f k = k (pairBlockName ps v f) := by
  unfold withPairName pairBlockName; split <;> simp_all

/-- レシーバが Hash でなければ、名前はそのまま。 -/
@[simp] theorem pairBlockName_ref {ps : List String} {c : String} (a : Nat) (f : String) (h : (c = "Hash") = False) :
    pairBlockName ps (.ref c a) f = f := by
  unfold pairBlockName pairRename; split <;> simp_all

@[simp] theorem pairBlockName_range (ps : List String) (a b : Int) (x : Bool) (f : String) :
    pairBlockName ps (.range a b x) f = f := by
  unfold pairBlockName pairRename; split <;> simp_all
@[simp] theorem pairBlockName_frange (ps : List String) (lo hi : RangeEnd) (x : Bool) (f : String) :
    pairBlockName ps (.frange lo hi x) f = f := by
  unfold pairBlockName pairRename; split <;> simp_all
@[simp] theorem pairBlockName_int (ps : List String) (n : Int) (f : String) : pairBlockName ps (.int n) f = f := by
  unfold pairBlockName pairRename; split <;> simp_all
@[simp] theorem pairBlockName_float (ps : List String) (x : Float.Model) (f : String) :
    pairBlockName ps (.float x) f = f := by
  unfold pairBlockName pairRename; split <;> simp_all
@[simp] theorem pairBlockName_str (ps : List String) (x : String) (f : String) : pairBlockName ps (.str x) f = f := by
  unfold pairBlockName pairRename; split <;> simp_all
@[simp] theorem pairBlockName_obj (ps : List String) (c : String) (fs : List (String × Value)) (f : String) :
    pairBlockName ps (.obj c fs) f = f := by
  unfold pairBlockName pairRename; split <;> simp_all

/-- Hash の Enumerable の本体に渡す名前なら、名前はそのまま。 -/
@[simp] theorem pairBlockName_of_fallback {ps : List String} {a : Nat} {f : String} (h : enumFallback "Hash" f true = true) :
    pairBlockName ps (.ref "Hash" a) f = f := by
  by_cases hc : f = "each" ∨ f = "each_pair" ∨ f = "map" ∨ f = "sum" ∨ f = "count"
  · rcases hc with rfl | rfl | rfl | rfl | rfl <;> simp_all [enumFallback] <;> contradiction
  · simp only [not_or] at hc
    unfold pairBlockName pairRename
    split <;> simp_all

/-- ブロックの引数が1つでなければ、名前はそのまま。 -/
theorem pairBlockName_of_ne {ps : List String} (v : Value) (f : String) (h : ∀ p, ps ≠ [p]) :
    pairBlockName ps v f = f := by
  unfold pairBlockName pairRename; split <;> simp_all

/-- ブロックつきの呼び出し `v.f(vs) { ... }`。ユーザー定義のクラスのオブジェクトなら、ブロックを渡してメソッド `C#f` を呼ぶ
（`inv`。レシーバを1つ目の引数にする）。それ以外（配列・整数など）は組み込みのメソッド（`blockSendO`）。 -/
def blockDispatchO (mode : IntMode) (inv : String → List Value → St → Outcome Value) (builtin : Blk) (bound : Nat) (v : Value)
    (f : String) (vs : List Value) (st : St) : Outcome Value :=
  match v with
  | .obj c _ => if f = "initialize" then (.error initPrivate, st) else callBlockO (inv (blockName (methodKey c f)) (v :: vs)) st
  | .ref c a =>
    if c = "Array" ∨ c = "Hash" then
      -- 組み込みのメソッドが扱わない Enumerable のメソッドは、Enumerable の本体にブロックを渡して呼ぶ
      if enumFallback c f true then callBlockO (inv (blockName (methodKey c f)) (v :: vs)) st
      else blockSendO mode builtin bound v f vs st
    -- 書き換えできる String の組み込みのブロックつきのメソッド（docs/decisions/2026-12-07-fresh-strings.md）。
    -- `each_char { }` は呼んだときの中身の複製を回して自分を返す（CRuby の `rb_str_enumerate_chars` も Spinel も同じ）。
    -- ほか（`upto` など）は意味論の対象外。String を開いて足したメソッドは呼ぶ
    else if c = "String" ∧ isReservedOpen "String" f then strBlockO builtin bound a f vs st
    -- Proc の `call`（と別名）に渡したブロックは使われない（Proc の引数に `&b` はない。docs/decisions/2026-12-14-proc-block-hash-to-proc.md）
    else if c = "Proc" ∧ procCallAlias f = true then inv procCallName (v :: vs) st
    else if f = "initialize" then (.error initPrivate, st) else callBlockO (inv (blockName (methodKey c f)) (v :: vs)) st
  | .range _ _ _ =>
    if enumFallback "Range" f true then callBlockO (inv (blockName (methodKey "Range" f)) (v :: vs)) st
    else blockSendO mode builtin bound v f vs st
  -- Float の Range も Integer の Range と同じに分ける（組み込みのメソッドは `stepMoreO`）
  | .frange lo hi _ =>
    if frangeBlockFallback lo hi f then callBlockO (inv (blockName (methodKey "Range" f)) (v :: vs)) st
    else blockSendO mode builtin bound v f vs st
  | _ => blockSendO mode builtin bound v f vs st

/-- ブロックつきの呼び出し `v.f(vs) { ... }` で、レシーバの値 `v` がユーザー定義のクラスのオブジェクトなら、メソッド表のどの名前の
メソッドを呼ぶか（`blockDispatchO` と同じ場合分け。組み込みのメソッドと `initialize` は `none`）。`decide` で計算できる。
`bin/spinelean` の文ごとの仕様が使う。意味論の定義には使わない。 -/
def userBlockTarget : Value → String → Option String
  | .obj c _, f => if f = "initialize" then none else some (blockName (methodKey c f))
  | .ref c _, f =>
    if c = "Array" ∨ c = "Hash" ∨ (c = "String" ∧ isReservedOpen "String" f) ∨ (c = "Proc" ∧ procCallAlias f) ∨ f = "initialize" then none
    else some (blockName (methodKey c f))
  | _, _ => none

/-- ユーザー定義のクラスのメソッドを呼ぶ値なら、`pairBlockName` は名前を替えない。 -/
theorem pairBlockName_of_userBlockTarget {ps : List String} {v : Value} {f g : String} (h : userBlockTarget v f = some g) :
    pairBlockName ps v f = f := by
  unfold userBlockTarget at h
  unfold pairBlockName pairRename
  split
  · simp at h
  · rfl

/-- Proc を `&` で渡す、レシーバつきの呼び出し `v.f(vs, &pv)`。ユーザー定義のクラスのオブジェクトなら、
`C#f` を `procArgName` の名前で呼ぶ（`inv`。渡すもの、レシーバ、引数の順）。組み込みのメソッドに渡すのは意味論の対象外。 -/
def procDispatchO (inv : String → List Value → St → Outcome Value) (v : Value) (f : String) (vs : List Value) (pv : Value)
    (st : St) : Outcome Value :=
  match v with
  | .obj c _ => if f = "initialize" then (.error initPrivate, st) else inv (procArgName (methodKey c f)) (pv :: v :: vs) st
  | .ref c _ =>
    if c = "Array" ∨ c = "Proc" ∨ c = "Hash" then (.error (.outOfModel s!"passing a Proc with & to {c}#{f}"), st)
    else if f = "initialize" then (.error initPrivate, st) else inv (procArgName (methodKey c f)) (pv :: v :: vs) st
  | _ => (.error (.outOfModel s!"passing a Proc with & to {v.className}#{f}"), st)

/-! ## case/when（docs/decisions/2026-12-01-logic-case.md） -/

/-- `when` のパターン（リテラル）の値。範囲の両端は Integer のリテラルと同じく、Spinel モードで int64 の外なら
意味論の対象外。 -/
def CasePat.eval (_mode : IntMode) : CasePat → Except Error Value
  | .int n => .ok (.int n)
  | .str s => evalStr s
  | .range lo hi x => .ok (.range lo hi x)
  | .sym s => .ok (.sym s)
  -- Float の範囲（端は Integer のリテラルか Float のリテラル。Range を作るのは `evalRange`）
  | .frange lo hi x =>
    match litEval lo, litEval hi with
    | .error e, _ => .error e
    | _, .error e => .error e
    | .ok a, .ok b => evalRange x a b
where
  litEval : RangeLit → Except Error Value
    | .int n => .ok (.int n)
    | .float neg m e => .ok (.float (if neg then -(floatLit m e) else floatLit m e))
    | .nil => .ok .nil
    | .str s => evalStr s

/-- `pat === v`。Integer と String のリテラルは `==` の別名、Range は `Range#===`（`cover?`）。Integer のリテラルと
Rational・Complex の値は `numObjEq?`（CRuby は `v == pat`）。 -/
def caseEq (mode : IntMode) (pv v : Value) : Except Error Value :=
  match pv with
  | .range a b x => (rangeCover a b x v).map .bool
  | .frange a b x => (frangeCover a b x v).map .bool
  | _ =>
    match v with
    | .obj _ _ => (numObjEq? mode pv v).getD (evalBinOp mode .eq pv v)
    | _ => evalBinOp mode .eq pv v

/-- パターンを左から順に評価し、`pat === v`（`caseEq`）を調べる。どれかが合えば true。 -/
def patsMatch (mode : IntMode) (v : Value) : List CasePat → Except Error Bool
  | [] => .ok false
  | p :: ps =>
    match p.eval mode with
    | .error e => .error e
    | .ok pv =>
      match caseEq mode pv v with
      | .error e => .error e
      | .ok r => if r.truthy then .ok true else patsMatch mode v ps

/-- 上の when から順に調べ、最初に合った when の番号。どれも合わなければ when の数（else の本体の番号）。 -/
def caseSelect (mode : IntMode) (v : Value) : List (List CasePat) → Except Error Nat
  | [] => .ok 0
  | a :: as =>
    match patsMatch mode v a with
    | .error e => .error e
    | .ok true => .ok 0
    | .ok false => (caseSelect mode v as).map (· + 1)

/-- 選んだ when の番号 `r` で続きの `k` を実行する（パターンの評価が止まったら、その例外）。 -/
def caseO (r : Except Error Nat) (k : Nat → St → Outcome Value) (st : St) : Outcome Value :=
  match r with
  | .ok i => k i st
  | .error e => (.error e, st)

/-- 本体の並びの i 番目（なければ nil）。 -/
def pickBody : List Expr → Nat → Expr
  | [], _ => .nil
  | b :: _, 0 => b
  | _ :: bs, i + 1 => pickBody bs i

/-! ## 定数と多重代入（docs/decisions/2026-12-02-symbol-const-masgn.md） -/

/-- ヒープに置いた定数 `x` の値（最初に見つかったもの。代入は1回だけなので1つしかない）。 -/
def constGet : Heap → String → Option Value
  | [], _ => none
  | .const y v :: h, x => if y = x then some v else constGet h x
  | _ :: h, x => constGet h x

/-- 定数 `X` の参照。まだ代入されていなければ NameError（CRuby と Spinel で同じ。メソッドの中から、定数の代入より前に
参照したときも）。 -/
def constO (st : St) (x : String) : Outcome Value :=
  match constGet st.heap x with
  | some v => (.ok v, st)
  | none => (.error (.exc "NameError" s!"uninitialized constant {x}"), st)

/-- 定数への代入 `X = v`。ヒープの末尾に `HeapObj.const x v` を置く。代入ずみの定数への代入は意味論の対象外
（CRuby は警告を stderr に出して書き換える）。 -/
def constSetO (st : St) (x : String) (v : Value) : Outcome Value :=
  match constGet st.heap x with
  | some _ => (.error (.outOfModel s!"reassigning the constant {x}"), st)
  | none => (.ok v, { st with heap := st.heap ++ [.const x v] })

/-- 多重代入の右辺の値を、左辺に配る値の並びにする。右辺が1つなら、配列はその要素、ほかの値はその値1つ
（`to_ary` を持つのは配列だけ。spinelean の Ruby のクラスは `to_ary` を定義できない）。 -/
def masgnVals (h : Heap) : List Value → List Value
  | [.ref c a] => match arrGetF h a with
    | some xs => xs
    | none => [.ref c a]
  | vs => vs

/-- 多重代入の左辺の1つに代入する。 -/
def mtargetO (t : MTarget) (v : Value) (st : St) : Outcome Value :=
  match t with
  | .var x => (.ok v, { st with env := st.env.set x v })
  | .cvar x => cassignO st x v
  | .ivar x => ivarSetO st x v

/-- 左辺に左から代入する（左辺が余れば nil）。値は nil（`Expr.masgn` の説明を参照）。 -/
def masgnLoop : List MTarget → List Value → St → Outcome Value
  | [], _, st => (.ok .nil, st)
  | t :: ts, ws, st => bindO (mtargetO t (ws.headD .nil) st) (fun _ st' => masgnLoop ts ws.tail st')

/-- 多重代入 `ts = vs`（右辺は評価ずみ）。 -/
def masgnO (ts : List MTarget) (vs : List Value) (st : St) : Outcome Value :=
  masgnLoop ts (masgnVals st.heap vs) st

/-! ## raise・rescue・ensure（docs/decisions/2026-12-02-raise-rescue-defaults.md） -/

/-- `raise C, msg`。メッセージが String でなければ意味論の対象外（CRuby は `to_s` を呼ぶが、Spinel との一致を確かめていない）。 -/
def raiseCE (c : String) : Value → Except Error Value
  | .str m => .error (.exc c m)
  | _ => .error (.outOfModel "raise with a message that is not a String (or a mutable String)")

/-- `raise v`: String なら RuntimeError、例外のオブジェクトならその例外、ほかの値なら TypeError。 -/
def raiseVE : Value → Except Error Value
  | .str m => .error (.exc "RuntimeError" m)
  | .exc c m r => .error (.exc c m r)
  | .ref "String" _ => .error (strRefPure "raise")
  -- 変数などに入れた例外クラス（`raise klass`）。メッセージはクラスの名前
  | .obj "Class" [("@name", .str n)] =>
    if isExcClass n then .error (.exc n n)
    else .error (.outOfModel "raise with a class that is not a built-in exception class")
  | .obj "Class" _ => .error (.outOfModel "raise with a class that is not written as a constant")
  | _ => .error (.exc "TypeError" "exception class/object expected")

/-- `rescue` の節が、クラス `c` の例外を捕まえるか（クラスを書かない節は `StandardError`）。 -/
def RescueArm.catches (heap : Heap) (c : String) (a : RescueArm) : Bool :=
  (if a.classes.isEmpty then ["StandardError"] else a.classes).any (fun d => (classAncestorsH heap c).contains d)

/-- クラス `c` の例外を捕まえる最初の節の番号と、その節の変数（継承した例外クラスの祖先はヒープの印で調べる）。 -/
def rescueSelect (heap : Heap) (c : String) : List RescueArm → Option (Nat × Option MTarget)
  | [] => none
  | a :: as => if a.catches heap c then some (0, a.var) else (rescueSelect heap c as).map (fun p => (p.1 + 1, p.2))

/-- Spinel モードで `rescue` が整数のオーバーフローの RangeError を捕まえたとき。Spinel は `while` やブロックの中で増える変数を
Bignum にすることがある（`spinelPromotion`）ので、その RangeError が起きるとは限らない。 -/
def spinelOverflowRescue : Error :=
  .outOfModel "rescue of an integer overflow in Spinel mode (Spinel may promote the local to a Bignum)"

/-- `rescue` が LocalJumpError を捕まえる節を持つときに、proc の `break`・`return` が通り抜けようとしたとき。
受け止める呼び出しがなければ Ruby では `break`・`return` のところで LocalJumpError になるが、意味論はトップレベルで読み替える
（`topError`）ので、ここでは決めない。 -/
def ljeRescue : Error := .outOfModel "break or return of a proc through a rescue that catches LocalJumpError"

/-- proc の `break`・`return` が伝わっているところか（受け止められなければ LocalJumpError になりうるもの）。 -/
def Error.procJump : Error → Bool
  | .brkProc _ _ | .retHome _ _ => true
  | _ => false

/-- `harness/ast.rb` が `$!` を戻すために足す節のクラスの並びに入れる印。この節は例外だけを受け、proc の `break`・`return` を通す。
受け止める呼び出しがないときの LocalJumpError は、ほかの節で受ければ `ljeRescue`、受けなければ `topError` が決める。 -/
def passJumpClass : String := "%pass_jump"

/-- proc の `break`・`return` を通す節か。 -/
def RescueArm.passJump (a : RescueArm) : Bool := a.classes.contains passJumpClass

/-- `begin body rescue ... end` の結果。本体の結果 `x` が例外で、合う節があれば、その節の変数に例外のオブジェクトを入れてから
節の本体 `k i` を実行する。 -/
def rescueO (mode : IntMode) (arms : List RescueArm) (x : Outcome Value) (k : Nat → St → Outcome Value) : Outcome Value :=
  match x with
  | (.error (.exc c m r), s) =>
    match rescueSelect s.heap c arms with
    | none => (.error (.exc c m r), s)
    | some (i, t) =>
      if c = "RangeError" ∧ m.startsWith "integer overflow" ∧ mode = .spinel then (.error spinelOverflowRescue, s)
      else
        match t with
        | none => k i s
        | some t => bindO (mtargetO t (.exc c m r) s) (fun _ s' => k i s')
  | (.error e, s) =>
    if e.procJump && (rescueSelect s.heap "LocalJumpError" arms).isSome && !arms.any RescueArm.passJump then (.error ljeRescue, s)
    else (.error e, s)
  | (.ok v, s) => (.ok v, s)

/-- `rescue` の節の本体の結果 `y` が `retry` なら、`k`（本体からやり直す）を続ける。 -/
def retryO (y : Outcome Value) (k : St → Outcome Value) : Outcome Value :=
  match y with
  | (.error .retry, s) => k s
  | r => r

/-- `begin body rescue ... else els end`（`retry` を含む形）の結果。本体の結果 `x` が正常なら `kElse`（`else` の節。
なければ本体の値）、例外なら `rescueO` と同じに節を選び、節の本体が `retry` で終わったら `kRetry`（本体からやり直す）。
本体から出てきた `retry`（外側の `rescue` の節に書いたもの）は、そのまま外へ伝える。 -/
def rescueExO (mode : IntMode) (arms : List RescueArm) (x : Outcome Value) (k : Nat → St → Outcome Value)
    (kElse : Value → St → Outcome Value) (kRetry : St → Outcome Value) : Outcome Value :=
  match x with
  | (.ok v, s) => kElse v s
  | (.error e, s) => rescueO mode arms (.error e, s) (fun i s' => retryO (k i s') kRetry)

/-- fuel 切れと意味論の対象外（`ensure` も実行しない）。 -/
def Error.stops : Error → Bool
  | .outOfFuel | .outOfModel _ => true
  | _ => false

/-- `begin body ensure e end` の結果。本体の結果 `x` のあとで `k`（`e` の評価）を実行し、正常に終われば `x` の結果。
fuel 切れと意味論の対象外は、そのまま（`e` を実行しない）。 -/
def ensureO (x : Outcome Value) (k : St → Outcome Value) : Outcome Value :=
  match x with
  | (.error e, s) => if e.stops then (.error e, s) else bindO (k s) (fun _ s' => (.error e, s'))
  | (.ok v, s) => bindO (k s) (fun _ s' => (.ok v, s'))

mutual
/-- fuel 付きの big-step 評価器。fuel が尽きたら `Error.outOfFuel`。
最後の引数 `blk` は、いま実行しているメソッドに渡されたブロック（省略すると `none`）。 -/
def eval (mode : IntMode) (ms : Methods) : Nat → Expr → St → (blk : Option Blk := none) → Outcome Value
  | 0, _, st, _ => (.error .outOfFuel, st)
  | _ + 1, .int n, st, _ => (.ok (.int n), st)
  | _ + 1, .bool b, st, _ => (.ok (.bool b), st)
  | _ + 1, .nil, st, _ => (.ok .nil, st)
  | _ + 1, .var x, st, _ => (.ok (st.env.lookup x), st)
  | fuel + 1, .assign x e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st') => (.ok v, { st' with env := st'.env.set x v })
    | r => r
  | fuel + 1, .neg e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st') => negO mode v st'
    | r => r
  | fuel + 1, .binop op a b, st, blk =>
    match eval mode ms fuel a st blk with
    | (.ok va, st1) =>
      match eval mode ms fuel b st1 blk with
      | (.ok vb, st2) => binopO mode op va vb st2
      | r => r
    | r => r
  | fuel + 1, .opCall op a b, st, blk =>
    match eval mode ms fuel a st blk with
    | (.ok va, st1) =>
      match eval mode ms fuel b st1 blk with
      | (.ok vb, st2) => binopD mode (fun g ws s => invokeO mode ms (fun m s' => eval mode ms fuel m.body s' blk) g ws s) op va vb st2
      | r => r
    | r => r
  | fuel + 1, .ite c t e, st, blk =>
    match eval mode ms fuel c st blk with
    | (.ok vc, st1) => eval mode ms fuel (if vc.truthy then t else e) st1 blk
    | r => r
  | fuel + 1, .seq a b, st, blk =>
    match eval mode ms fuel a st blk with
    | (.ok _, st1) => eval mode ms fuel b st1 blk
    | r => r
  | fuel + 1, .call f args, st, blk =>
    match evalArgs mode ms fuel args st blk with
    | (.ok vs, st1) => invokeO mode ms (fun m s => eval mode ms fuel m.body s blk) f vs st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .puts args, st, blk =>
    match evalArgs mode ms fuel args st blk with
    | (.ok vs, st1) => putsO vs st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .pOut args, st, blk =>
    match evalArgs mode ms fuel args st blk with
    | (.ok vs, st1) => pD (fun g ws s => invokeO mode ms (fun m s' => eval mode ms fuel m.body s' blk) g ws s) vs st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .printOut args, st, blk =>
    match evalArgs mode ms fuel args st blk with
    | (.ok vs, st1) => printO vs st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .whileLoop c b, st, blk =>
    match eval mode ms fuel c st blk with
    | (.ok vc, st1) =>
      if vc.truthy then
        match eval mode ms fuel b st1 blk with
        | (.ok _, st2) => eval mode ms fuel (.whileLoop c b) st2 blk
        | (.error (.next _), st2) => eval mode ms fuel (.whileLoop c b) st2 blk
        | (.error (.brk v), st2) => (.ok v, st2)
        | r => r
      else (.ok .nil, st1)
    | r => r
  | fuel + 1, .doWhile b c, st, blk =>
    match eval mode ms fuel b st blk with
    | (.ok _, st1) => eval mode ms fuel (.whileLoop c b) st1 blk
    | (.error (.next _), st1) => eval mode ms fuel (.whileLoop c b) st1 blk
    | (.error (.brk v), st1) => (.ok v, st1)
    | r => r
  | _ + 1, .str s, st, _ => liftE st (evalStr s)
  | _ + 1, .float m e, st, _ => (.ok (.float (floatLit m e)), st)
  | fuel + 1, .interp parts, st, blk =>
    match evalArgs mode ms fuel parts st blk with
    | (.ok vs, st1) => interpO vs st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .send r f args, st, blk =>
    match eval mode ms fuel r st blk with
    | (.ok v, st1) =>
      match evalArgs mode ms fuel args st1 blk with
      | (.ok vs, st2) =>
        dispatchO mode (fun g ws s => invokeO mode ms (fun m s' => eval mode ms fuel m.body s' blk) g ws s) v f vs st2
      | (.error e, st2) => (.error e, st2)
    | r => r
  | _ + 1, .self, st, _ => liftE st (evalSelf st.env)
  | _ + 1, .ivar x, st, _ => ivarO st x
  | fuel + 1, .ivarSet x e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st') => ivarSetO st' x v
    | r => r
  | fuel + 1, .new c args, st, blk =>
    match evalArgs mode ms fuel args st blk with
    | (.ok vs, st1) => invokeO mode ms (fun m s => eval mode ms fuel m.body s blk) (ctorName c) (.obj c [] :: vs) st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .arr es, st, blk =>
    match evalArgs mode ms fuel es st blk with
    | (.ok vs, st1) => allocO "Array" (.arr vs) st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .hash es, st, blk =>
    match evalArgs mode ms fuel es st blk with
    | (.ok vs, st1) => hashLitO vs st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .sendBlock r f args ps ls body, st, blk =>
    match eval mode ms fuel r st blk with
    | (.ok v, st1) =>
      match evalArgs mode ms fuel args st1 blk with
      | (.ok vs, st2) =>
        withPairName ps v f (fun f' => blockDispatchO mode
          (fun g ws s => invokeO mode ms
            (fun m s' => eval mode ms fuel m.body s' (some (yieldBlkO ps ls (fun s'' => eval mode ms fuel body s'' blk)))) g ws s)
          (blockO ps ls (fun s => eval mode ms fuel body s blk)) fuel v f' vs st2)
      | (.error e, st2) => (.error e, st2)
    | r => r
  | fuel + 1, .yield args, st, blk =>
    match evalArgs mode ms fuel args st blk with
    | (.ok vs, st1) => yieldO blk vs st1
    | (.error e, st1) => (.error e, st1)
  | _ + 1, .blockGiven, st, _ => (.ok (.bool (List.lookup blockMarker st.env).isSome), st)
  | fuel + 1, .next e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st') => (.error (.next v), st')
    | r => r
  | fuel + 1, .brk e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st') => (.error (.brk v), st')
    | r => r
  | fuel + 1, .ret e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st') => (.error (.ret v), st')
    | r => r
  | fuel + 1, .callBlock f args ps ls body, st, blk =>
    match evalArgs mode ms fuel args st blk with
    | (.ok vs, st1) =>
      callBlockO (invokeO mode ms
        (fun m s' => eval mode ms fuel m.body s' (some (yieldBlkO ps ls (fun s'' => eval mode ms fuel body s'' blk))))
        (blockName f) vs) st1
    | (.error e, st1) => (.error e, st1)
  | _ + 1, .cvar x, st, _ => cvarO st x
  | fuel + 1, .cassign x e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st') => cassignO st' x v
    | r => r
  | _ + 1, .procLit lam ps cs body, st, _ => procLitO lam ps cs body st
  | fuel + 1, .callProc f args pe, st, blk =>
    match evalArgs mode ms fuel args st blk with
    | (.ok vs, st1) =>
      match eval mode ms fuel pe st1 blk with
      | (.ok pv, st2) =>
        homeO pe.isBlockLit pv st2 (invokeO mode ms (fun m s => eval mode ms fuel m.body s blk) (procArgName f) (pv :: vs) st2)
      | r => r
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .sendProc r f args pe, st, blk =>
    match eval mode ms fuel r st blk with
    | (.ok v, st1) =>
      match evalArgs mode ms fuel args st1 blk with
      | (.ok vs, st2) =>
        match eval mode ms fuel pe st2 blk with
        | (.ok pv, st3) =>
          homeO pe.isBlockLit pv st3
            (procDispatchO (fun g ws s => invokeO mode ms (fun m s' => eval mode ms fuel m.body s' blk) g ws s) v f vs pv st3)
        | r => r
      | (.error e, st2) => (.error e, st2)
    | r => r
  | fuel + 1, .andOp a b, st, blk =>
    match eval mode ms fuel a st blk with
    | (.ok va, st1) => if va.truthy then eval mode ms fuel b st1 blk else (.ok va, st1)
    | r => r
  | fuel + 1, .orOp a b, st, blk =>
    match eval mode ms fuel a st blk with
    | (.ok va, st1) => if va.truthy then (.ok va, st1) else eval mode ms fuel b st1 blk
    | r => r
  | fuel + 1, .notOp e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st1) => (.ok (.bool !v.truthy), st1)
    | r => r
  | fuel + 1, .caseWhen sub arms bodies, st, blk =>
    match eval mode ms fuel sub st blk with
    | (.ok v, st1) => caseO (caseSelect mode v arms) (fun i s => eval mode ms fuel (pickBody bodies i) s blk) st1
    | r => r
  | fuel + 1, .range lo hi x, st, blk =>
    match eval mode ms fuel lo st blk with
    | (.ok va, st1) =>
      match eval mode ms fuel hi st1 blk with
      | (.ok vb, st2) => liftE st2 (evalRange x va vb)
      | r => r
    | r => r
  | _ + 1, .sym s, st, _ => (.ok (.sym s), st)
  | _ + 1, .const x, st, _ => constO st x
  | fuel + 1, .constSet x e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st') => constSetO st' x v
    | r => r
  | fuel + 1, .masgn ts rhs, st, blk =>
    match evalArgs mode ms fuel rhs st blk with
    | (.ok vs, st1) => masgnO ts vs st1
    | (.error e, st1) => (.error e, st1)
  | fuel + 1, .isA e c, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st1) => (.ok (.bool (isAVH st1.heap v c)), st1)
    | r => r
  | fuel + 1, .raiseC c e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st1) => liftE st1 (raiseCE c v)
    | r => r
  | fuel + 1, .raiseV e, st, blk =>
    match eval mode ms fuel e st blk with
    | (.ok v, st1) => liftE st1 (raiseVE v)
    | r => r
  | fuel + 1, .rescue body arms handlers, st, blk =>
    rescueO mode arms (eval mode ms fuel body st blk) (fun i s => eval mode ms fuel (pickBody handlers i) s blk)
  | fuel + 1, .rescueEx body arms handlers els hasElse, st, blk =>
    rescueExO mode arms (eval mode ms fuel body st blk) (fun i s => eval mode ms fuel (pickBody handlers i) s blk)
      (fun v s => if hasElse then eval mode ms fuel els s blk else (.ok v, s))
      (fun s => eval mode ms fuel (.rescueEx body arms handlers els hasElse) s blk)
  | _ + 1, .retry, st, _ => (.error .retry, st)
  | fuel + 1, .ensure body e, st, blk =>
    ensureO (eval mode ms fuel body st blk) (fun s => eval mode ms fuel e s blk)

/-- 引数を左から順に評価する。 -/
def evalArgs (mode : IntMode) (ms : Methods) : Nat → List Expr → St → (blk : Option Blk := none) → Outcome (List Value)
  | 0, _, st, _ => (.error .outOfFuel, st)
  | _ + 1, [], st, _ => (.ok [], st)
  | fuel + 1, a :: as, st, blk =>
    match eval mode ms fuel a st blk with
    | (.ok v, st1) =>
      match evalArgs mode ms fuel as st1 blk with
      | (.ok vs, st2) => (.ok (v :: vs), st2)
      | (.error e, st2) => (.error e, st2)
    | (.error e, st1) => (.error e, st1)
end

/-! ## クラスの定義 -/

/-- クラスに定義させないメソッド名。Ruby が暗黙に呼ぶもの（変換 `to_str` / `coerce` など、`method_missing`、
`respond_to?`）と、レシーバなしで書くと組み込みと区別できないもの（`puts` など）。 -/
def reservedMethodNames : List String :=
  ["coerce", "to_str", "to_int", "to_ary", "to_hash", "to_proc", "to_sym", "to_io", "to_path", "to_regexp",
   "method_missing", "respond_to_missing?", "respond_to?", "initialize_copy", "initialize_clone", "initialize_dup",
   "puts", "p", "print", "raise", "new", "class", "send", "__send__", "public_send",
   "instance_variable_get", "instance_variable_set", "freeze", "dup", "clone", "equal?", "object_id", "__id__", "to_s"]

/-- `frozen?` か、クラスの中の `freeze` のあるプログラムで、`harness/ast.rb` がクラスに足す見えない attr_writer の名前。クラスをヒープに置く
（`ClassDef.mutable`）ためだけに使う（値オブジェクトは凍結の印を持てない。docs/decisions/2026-12-22-freeze.md）。 -/
def heapWriterName : String := "%frozen"

/-- 名前の鍵を並べたリテラル。表から作るので、名前を足しても手で直すところはない。 -/
macro "top_reserved_keys_lit" : term => do
  let ks : List (Lean.TSyntax `term) ← topReservedNames.mapM fun (s : String) => `(nat_lit $(Lean.quote (strKey s)))
  `([$(ks.toArray),*])

/-- `topReservedNames` の鍵（同じ順）。 -/
def topReservedKeys : List Nat := top_reserved_keys_lit

/-- トップレベルの `def` の名前として使えるか: spinelean の Ruby のメソッド名で、`topReservedNames` にないこと。
名前の鍵（`strKey`）で探す。文字列で探すのと同じこと: `topNameOk_eq`。 -/
def topNameOk (s : String) : Bool := isMethodName s && !(topReservedKeys.any (Nat.beq (strKey s)))

def topDefOk (m : MethodDef) : Bool := topNameOk m.name

def topDefError (m : MethodDef) : Error :=
  .outOfModel s!"top-level method name {m.name} (Object, Kernel or main already has it, or Ruby calls it implicitly)"

def ClassMember.ok : ClassMember → Bool
  | .reader x => isMethodName x && !(reservedMethodNames.contains x) && x != "initialize"
  | .writer x => x == heapWriterName || isMethodName x && !(reservedMethodNames.contains x) && x != "initialize"
  | .defn m =>
    -- `<=>` も定義できる（Comparable が呼ぶ）。`==` も（docs/decisions/2026-12-24-value-object-keys.md）。代入のメソッド `x=` も（docs/decisions/2026-12-16-rest-setter.md）
    (isMethodName m.name || m.name == "<=>" || m.name == "==" || isSetterName m.name) && !(reservedMethodNames.contains m.name) &&
      m.params.all (fun p => p != selfKey && p != ctorKey)

/-- クラス `c` のメンバーを、メソッド表に入れるメソッドにする。
- `attr_reader :x` は `C#x(self)`、本体は `@x`
- `def initialize(ps)` は `C#initialize(%ctor, ps)`、本体の後に作ったオブジェクト `%ctor` を返す
- `def m(ps)` は `C#m(self, ps)` -/
def ClassMember.toMethod (c : String) : ClassMember → MethodDef
  | .reader x => { name := methodKey c x, params := [selfKey], body := .ivar ("@" ++ x) }
  | .writer x => { name := methodKey c (x ++ "="), params := [selfKey, writerArg], body := .ivarSet ("@" ++ x) (.var writerArg) }
  | .defn m =>
    if m.name = "initialize" then
      { name := ctorName c, params := ctorKey :: m.params, defaults := m.defaults, body := .seq m.body (.var ctorKey),
        blockParam := m.blockParam, rest := m.rest }
    else
      { name := methodKey c m.name, params := selfKey :: m.params, defaults := m.defaults, body := m.body,
        blockParam := m.blockParam, rest := m.rest }

def ClassMember.isInit : ClassMember → Bool
  | .defn m => m.name == "initialize"
  | .reader _ => false
  | .writer _ => false

mutual
/-- 式が `@x = e` を含むか（ヒープに置くクラスの判定）。 -/
def Expr.hasIvarSet : Expr → Bool
  | .int _ | .bool _ | .nil | .var _ | .str _ | .self | .ivar _ | .float _ _ => false
  | .ivarSet _ _ => true
  | .assign _ e | .neg e => e.hasIvarSet
  | .binop _ a b | .opCall _ a b | .seq a b | .whileLoop a b | .doWhile a b => a.hasIvarSet || b.hasIvarSet
  | .ite c t e => c.hasIvarSet || t.hasIvarSet || e.hasIvarSet
  | .call _ args | .puts args | .interp args | .new _ args | .arr args | .yield args | .hash args | .pOut args | .printOut args => Expr.hasIvarSetList args
  | .send r _ args => r.hasIvarSet || Expr.hasIvarSetList args
  | .sendBlock r _ args _ _ body => r.hasIvarSet || Expr.hasIvarSetList args || body.hasIvarSet
  | .blockGiven => false
  | .next e | .brk e | .ret e => e.hasIvarSet
  | .callBlock _ args _ _ body => Expr.hasIvarSetList args || body.hasIvarSet
  | .cvar _ => false
  | .cassign _ e => e.hasIvarSet
  | .procLit _ _ _ body => body.hasIvarSet
  | .callProc _ args pe => Expr.hasIvarSetList args || pe.hasIvarSet
  | .sendProc r _ args pe => r.hasIvarSet || Expr.hasIvarSetList args || pe.hasIvarSet
  | .andOp a b | .orOp a b => a.hasIvarSet || b.hasIvarSet
  | .notOp e => e.hasIvarSet
  | .caseWhen sub _ bodies => sub.hasIvarSet || Expr.hasIvarSetList bodies
  | .range a b _ => a.hasIvarSet || b.hasIvarSet
  | .sym _ | .const _ => false
  | .constSet _ e => e.hasIvarSet
  | .masgn ts args => ts.any (fun t => match t with | .ivar _ => true | _ => false) || Expr.hasIvarSetList args
  | .isA e _ | .raiseC _ e | .raiseV e => e.hasIvarSet
  | .rescue b arms hs =>
    b.hasIvarSet || arms.any (fun a => match a.var with | some (.ivar _) => true | _ => false) || Expr.hasIvarSetList hs
  | .ensure b e => b.hasIvarSet || e.hasIvarSet
  | .rescueEx b arms hs e _ =>
    b.hasIvarSet || arms.any (fun a => match a.var with | some (.ivar _) => true | _ => false) || Expr.hasIvarSetList hs ||
      e.hasIvarSet
  | .retry => false

def Expr.hasIvarSetList : List Expr → Bool
  | [] => false
  | e :: es => e.hasIvarSet || Expr.hasIvarSetList es
end

mutual
/-- 式の中の `yield` が、どれも値を1つ以下しか渡さないか（Enumerable を include したクラスの `each`）。 -/
def Expr.yieldsOk : Expr → Bool
  | .int _ | .bool _ | .nil | .var _ | .str _ | .self | .ivar _ | .float _ _ => true
  | .ivarSet _ e | .assign _ e | .neg e => e.yieldsOk
  | .binop _ a b | .opCall _ a b | .seq a b | .whileLoop a b | .doWhile a b => a.yieldsOk && b.yieldsOk
  | .ite c t e => c.yieldsOk && t.yieldsOk && e.yieldsOk
  | .yield args => args.length ≤ 1 && Expr.yieldsOkList args
  | .call _ args | .puts args | .interp args | .new _ args | .arr args | .hash args | .pOut args | .printOut args => Expr.yieldsOkList args
  | .send r _ args => r.yieldsOk && Expr.yieldsOkList args
  | .sendBlock r _ args _ _ body => r.yieldsOk && Expr.yieldsOkList args && body.yieldsOk
  | .blockGiven => true
  | .next e | .brk e | .ret e => e.yieldsOk
  | .callBlock _ args _ _ body => Expr.yieldsOkList args && body.yieldsOk
  | .cvar _ => true
  | .cassign _ e => e.yieldsOk
  | .procLit _ _ _ body => body.yieldsOk
  | .callProc _ args pe => Expr.yieldsOkList args && pe.yieldsOk
  | .sendProc r _ args pe => r.yieldsOk && Expr.yieldsOkList args && pe.yieldsOk
  | .andOp a b | .orOp a b => a.yieldsOk && b.yieldsOk
  | .notOp e => e.yieldsOk
  | .caseWhen sub _ bodies => sub.yieldsOk && Expr.yieldsOkList bodies
  | .range a b _ => a.yieldsOk && b.yieldsOk
  | .sym _ | .const _ => true
  | .constSet _ e => e.yieldsOk
  | .masgn _ args => Expr.yieldsOkList args
  | .isA e _ | .raiseC _ e | .raiseV e => e.yieldsOk
  | .rescue b _ hs => b.yieldsOk && Expr.yieldsOkList hs
  | .ensure b e => b.yieldsOk && e.yieldsOk
  | .rescueEx b _ hs e _ => b.yieldsOk && Expr.yieldsOkList hs && e.yieldsOk
  | .retry => true

def Expr.yieldsOkList : List Expr → Bool
  | [] => true
  | e :: es => e.yieldsOk && Expr.yieldsOkList es
end

/-- 例外クラスを継承したクラス C の、メソッド表での印の名前（呼べるメソッドではない）。 -/
def excMarker (c : String) : String := c ++ "<Exception"

/-- クラス `p` が例外クラスか（組み込みの例外クラスか、例外クラスを継承してファイルで定義したクラス）。 -/
def excBased (ms : Methods) (p : String) : Bool := isExcClass p || (ms.find? (excMarker p)).isSome

/-- 組み込みのクラス `c` を開いて足せるメンバーか: `def` だけで、spinelean の Ruby のメソッド名、`initialize` でも
意味論の組み込みのメソッドの名前でもない、`&blk` を受け取らない、インスタンス変数に代入しない。 -/
def ClassMember.openOk (c : String) : ClassMember → Bool
  | .defn m =>
    ClassMember.ok (.defn m) && m.name != "initialize" && m.name != "<=>" && !(isReservedOpen c m.name) && m.blockParam.isNone &&
      !m.body.hasIvarSet
  | _ => false

/-- Struct・Data が作るメソッドのうち、本体の `def` と include したモジュールで定義し直させない名前。
`to_s`・`inspect` は `puts`・式展開が直接見るので、モジュールでも定義させない。 -/
def structGenNames : List String := ["to_a", "to_h", "members", "each", "with", "to_s", "inspect"]

/-- モジュールの印。`module M` を定義したときメソッド表に置く（`%` を含むので Ruby からは呼べない）。 -/
def modMarker (m : String) : String := m ++ "%module"

/-- モジュールの本体のメソッドとして書けるか: `def` だけで、`initialize`・`&blk`・`structGenNames`・`==` を書かない。
インスタンス変数への代入は書いてよい（include したクラスをヒープに置く。`ClassDef.inclMutates`）。 -/
def ClassMember.moduleOk : ClassMember → Bool
  | .defn m =>
    ClassMember.ok (.defn m) && m.name != "initialize" && m.blockParam.isNone &&
      !(structGenNames.contains m.name) && m.name != "==" && m.name != "!="
  | _ => false

/-- Comparable を include するクラスの条件（docs/decisions/2026-12-02-module-comparable.md）:
Struct・Data でなく、継承せず、本体か include したモジュールで `<=>` を定義する（`Object#<=>` は意味論に入れていない）。
Comparable を include したクラスを継承するのは `ClassDef.ok` が断る。 -/
def ClassDef.comparableOk (ms : Methods) (cd : ClassDef) : Bool :=
  cd.struct.isNone && cd.parent.isNone &&
    -- `==` も定義すると `Comparable#==` と2つになる
    !cd.members.any (fun m => match m with | .defn d => d.name == "==" | _ => false) &&
    (cd.members.any (fun m => match m with | .defn d => d.name == "<=>" | _ => false) ||
      cd.includes.any (fun m => (ms.find? (methodKey m "<=>")).isSome))

/-- Enumerable を include するクラスの `each` として扱えるか: 引数をとらず（メソッド表の形では self だけ）、`&blk` を受け取らず、
`yield` に値を2つ以上渡さない。 -/
def MethodDef.enumEachOk (m : MethodDef) : Bool :=
  m.params.length == 1 && m.defaults.isEmpty && m.blockParam.isNone && m.body.yieldsOk

/-- Enumerable を include するクラスの条件（docs/decisions/2026-12-02-enumerable.md）: Struct・Data でなく、継承せず、
本体で `each` を定義するか（`MethodDef.enumEachOk`）、本体で定義せずに include したモジュールのどれかが定義する（定義するものはどれも
`enumEachOk`）。Enumerable を include したクラスを継承するのは `ClassDef.ok` が断る。 -/
def ClassDef.enumerableOk (ms : Methods) (cd : ClassDef) : Bool :=
  cd.struct.isNone && cd.parent.isNone &&
    (let own := cd.members.filterMap (fun m => match m with
        | .defn d => if d.name == "each" then some (ClassMember.toMethod cd.name (.defn d)) else none
        | _ => none)
     let mods := cd.includes.filterMap (fun m => ms.find? (methodKey m "each"))
     if own.isEmpty then !mods.isEmpty && mods.all MethodDef.enumEachOk else own.all MethodDef.enumEachOk)

/-- クラスが `size` を定義するか: 本体の `def size`・`attr_reader :size` などか、include したモジュールの `size`。
CRuby の `each_slice`・`each_cons` は `size` があれば呼ぶ（`limit_by_enum_size`・`enum_size_over_p`）。 -/
def ClassDef.definesSize (ms : Methods) (cd : ClassDef) : Bool :=
  cd.members.any (fun m => match m with
    | .defn d => d.name == "size"
    | .reader x => x == "size"
    | .writer _ => false) ||
  cd.includes.any (fun m => (ms.find? (methodKey m "size")).isSome)

/-- モジュールの関数 `def self.f` として書けるか: spinelean の Ruby のメソッド名で、`&blk` を取らず、インスタンス変数に代入しない。 -/
def MethodDef.moduleFnOk (m : MethodDef) : Bool :=
  isMethodName m.name && !(reservedMethodNames.contains m.name) && m.name != "initialize" && m.blockParam.isNone &&
    !m.body.hasIvarSet && m.params.all (fun p => p != selfKey && p != ctorKey)

/-- include の並びが意味論の扱える形か: どれも前に定義したモジュールで、重ならない。Struct・Data のクラスに include するなら、
モジュールのメソッドはメンバーの読み書きと同じ名前を持たない（Ruby では `C = Struct.new` と `class C < Struct.new` で
どちらが先に見つかるかが変わるため）。 -/
def ClassDef.includesOk (ms : Methods) (cd : ClassDef) : Bool :=
  cd.includes.eraseDups.length == cd.includes.length &&
    -- 組み込みのモジュール Comparable も include できる（`ClassDef.comparableOk`）
    cd.includes.all (fun m => m == "Comparable" || m == "Enumerable" || (ms.find? (modMarker m)).isSome) &&
    (!(cd.includes.contains "Comparable") || cd.comparableOk ms) &&
    -- 組み込みのモジュール Enumerable も include できる（`ClassDef.enumerableOk`）
    (!(cd.includes.contains "Enumerable") || cd.enumerableOk ms) &&
    (match cd.struct with
     | some xs => cd.includes.all (fun m => xs.all (fun x =>
         (ms.find? (methodKey m x)).isNone && (ms.find? (methodKey m (x ++ "="))).isNone) &&
         -- インスタンス変数に代入するモジュールは Struct・Data に include しない（メンバーはインスタンス変数でなく、Data は凍結している）
         ms.all (fun d => !(d.name.startsWith (m ++ "#")) || !d.body.hasIvarSet))
     | none => true)

/-- Struct のメンバーの名前と、本体に書いたメソッドの組が意味論の扱える形か: メンバーは1つ以上で重ならず、
小文字か `_` で始まる識別子で、予約した名前でない。本体は `def` だけで、`initialize` を定義せず、インスタンス変数に代入せず、
メンバーの読み書きのメソッドと `to_a` の名前を使わない（Ruby では上書きになるが、意味論では決めない）。 -/
def ClassDef.structOk (cd : ClassDef) (xs : List String) : Bool :=
  !xs.isEmpty && xs.eraseDups.length == xs.length &&
    xs.all (fun x => isIdentChars x.toList && isMethodName x && !(reservedMethodNames.contains x) && x != "initialize") &&
    cd.parent.isNone &&
    cd.members.all (fun m => match m with
      | .defn d => ClassMember.ok (.defn d) && d.name != "initialize" && !d.body.hasIvarSet &&
          !(xs.contains d.name) && !(xs.any (fun x => x ++ "=" == d.name)) && !(structGenNames.contains d.name)
      | _ => false)

/-- 意味論が扱えるクラスの定義か: 大文字で始まる識別子の名前、組み込みのクラスでない、まだ定義されていない
（再オープンでない）、メンバーの名前が spinelean の Ruby のメソッド名。 -/
def ClassDef.ok (ms : Methods) (cd : ClassDef) : Bool :=
  -- 組み込みのクラスを開く形（何度開いてもよい）
  if openableClasses.contains cd.name then
    cd.parent.isNone && cd.includes.isEmpty && !cd.isModule && cd.smethods.isEmpty && cd.members.all (ClassMember.openOk cd.name) else
  isIdentChars cd.name.toList && (match cd.name.toList.head? with | some c => c.isUpper | none => false) &&
    !(reservedClassNames.contains cd.name) &&
    -- 本体の続き（`again`）は、前に定義したふつうのクラスだけ
    (if cd.again then (ms.find? (ctorName cd.name)).isSome && !cd.isModule && cd.struct.isNone
     else (ms.find? (ctorName cd.name)).isNone) &&
    (ms.find? (excMarker cd.name)).isNone && !(isExcClass cd.name) &&
    -- モジュールと同じ名前は使わない
    (ms.find? (modMarker cd.name)).isNone &&
    (if cd.isModule then
      -- モジュールは `def` だけ（継承・include・Struct・Data にしない）
      cd.parent.isNone && cd.includes.isEmpty && cd.struct.isNone && !cd.data && cd.members.all ClassMember.moduleOk &&
        -- モジュールの関数
        cd.smethods.all MethodDef.moduleFnOk
    else
    -- クラスの関数 `def self.f`（docs/decisions/2026-12-13-class-consts-functions.md）。モジュールの関数と同じ形
    cd.smethods.all MethodDef.moduleFnOk &&
    cd.members.all ClassMember.ok && cd.includesOk ms && (!cd.data || cd.struct.isSome) &&
    -- Struct のクラス
    (match cd.struct with | some xs => cd.structOk xs | none => true) &&
    -- 継承するクラスは、前に定義したクラスか、例外クラス（例外クラスを継承したクラスの本体は空）
    (match cd.parent with
     | none => true
     | some p => if excBased ms p then cd.members.isEmpty else
        -- Struct のクラス（initialize の引数の数の誤りのメッセージが Struct のもの）は継承しない
        match ms.find? (ctorName p) with
        -- Comparable を include したクラスは継承しない
        -- Enumerable を include したクラスも継承しない
        | some m => m.arityMsg.isNone && (ms.find? (cmpMarker p)).isNone && (ms.find? (enumMarker p)).isNone
        | none => false) &&
    -- 例外クラスを継承したクラスには include しない
    (match cd.parent with
     | some p => !(excBased ms p) || cd.includes.isEmpty
     | none => true))

/-- ヒープに置くクラスか: `attr_writer` / `attr_accessor` があるか、initialize の外でインスタンス変数に代入する。
そうでないクラスは前と同じ値オブジェクト（作った後にインスタンス変数が変わらないので、同一性を見る操作がなければ値と区別できない）。 -/
def ClassMember.mutates : ClassMember → Bool
  | .writer _ => true
  | .defn m => m.name != "initialize" && m.body.hasIvarSet
  | .reader _ => false

def ClassDef.mutable (cd : ClassDef) : Bool := cd.members.any ClassMember.mutates

/-- ヒープに置くクラスの initialize: 先頭で作りかけの値オブジェクトをヒープに移す（`%ctor = %ctor.%alloc`）。 -/
def MethodDef.allocFirst (c : String) (m : MethodDef) : MethodDef :=
  if m.name = ctorName c then { m with body := .seq (.assign ctorKey (.send (.var ctorKey) allocName [])) m.body } else m

/-- クラスの定義でメソッド表の先頭に足すメソッド（後に書いたものが先頭）。initialize がなければ引数なしの initialize を足す。 -/
def ClassDef.toMethods (cd : ClassDef) : Methods :=
  let ms := cd.members.reverse.map (ClassMember.toMethod cd.name)
  let ms := if cd.members.any ClassMember.isInit || openableClasses.contains cd.name then ms
    else ms ++ [{ name := ctorName cd.name, params := [ctorKey], body := .var ctorKey }]
  if cd.mutable then ms.map (MethodDef.allocFirst cd.name) else ms

/-- `Data#with` のキーワード引数を受け取る引数の名前。 -/
def withKw : String := "%kw"

/-- Struct・Data の `to_h`: メンバーの Symbol をキーにした新しい Hash。ブロックつきは、メンバーごとに名前の Symbol と値の2つを
ブロックに渡し、その値の組を入れる（CRuby 4.0.4 の `rb_struct_to_h` の `rb_hash_set_pair`。値はブロックを呼ぶときに読む）。 -/
def structToH (c : String) (xs : List String) : MethodDef :=
  { name := methodKey c "to_h", params := [selfKey],
    body := .ite .blockGiven
      (.seq (.assign enumR (.hash [.nil]))
        (xs.foldr (fun x b => .seq (setPairE c [.sym x, .ivar ("@" ++ x)]) b) (.var enumR)))
      (.hash (.nil :: xs.flatMap (fun x => [.sym x, .ivar ("@" ++ x)]))) }

/-- Struct・Data の `members`: メンバーの Symbol の配列。 -/
def structMembersM (c : String) (xs : List String) : MethodDef :=
  { name := methodKey c "members", params := [selfKey], body := .arr (xs.map .sym) }

/-- Struct の `[]`・`[]=` の引数と添字を入れる変数の名前（Ruby のローカル変数の名前にならない）。 -/
def structK : String := "%k"
def structI : String := "%i"
def structV : String := "%v"

/-- Struct の引数 `%k` からメンバーを選び、`hit x` を評価する。名前がメンバーにないときは `noName`、Integer が負すぎるときは
`tooSmall`、大きすぎるときは `tooLarge`（`f` は意味論の対象外のメッセージに使う名前）。 -/
def structPickWithE (xs : List String) (hit : String → Expr) (noName tooSmall tooLarge : Expr) (f : String) : Expr :=
  let k := Expr.var structK
  let i := Expr.var structI
  let n : Int := xs.length
  let byName := fun (lit : String → Expr) =>
    xs.foldr (fun x r => .ite (.binop .eq k (lit x)) (hit x) r) noName
  .ite (.isA k "Integer")
    (.seq (.assign structI (.ite (.binop .lt k (.int 0)) (.binop .add k (.int n)) k))
      (.ite (.binop .lt i (.int 0)) tooSmall
        (((xs.zip (List.range xs.length)).foldr (fun (x, j) r => .ite (.binop .eq i (.int j)) (hit x) r)) tooLarge)))
    (.ite (.isA k "Symbol") (byName .sym)
      (.ite (.isA k "String") (byName .str) (outOfModelE s!"{f} with an index that is not an Integer, Symbol or String")))

/-- Struct の `[]`・`[]=` の引数 `%k` からメンバーを選び、`hit x` を評価する（CRuby の `rb_struct_pos`・`invalid_struct_pos`）:
- Integer: 負なら長さを足す。まだ負なら IndexError「offset k too small for struct(size:n)」、長さ以上なら
  IndexError「offset k too large for struct(size:n)」（k は渡した値）
- Symbol・String: その名前のメンバー。なければ NameError「no member 'k' in struct」
- ほか（Float は to_int で切り捨て、nil は TypeError。Spinel は nil に NameError を出す）は意味論の対象外 -/
def structPickE (xs : List String) (hit : String → Expr) : Expr :=
  structPickWithE xs hit
    (.raiseC "NameError" (.interp [.str "no member '", .var structK, .str "' in struct"]))
    (.raiseC "IndexError" (.interp [.str "offset ", .var structK, .str s!" too small for struct(size:{xs.length})"]))
    (.raiseC "IndexError" (.interp [.str "offset ", .var structK, .str s!" too large for struct(size:{xs.length})"]))
    "Struct#[]"

/-- `dig` の残りの引数の名前と、省いたことの印の変数（`%o1` など。既定値が真にする）。 -/
def structDigArgs : List (String × String) := [("%d1", "%o1"), ("%d2", "%o2"), ("%d3", "%o3")]

/-- Struct の `dig(k, *rest)`（CRuby 4.0.4 の `rb_struct_dig` → `rb_obj_dig`。docs/decisions/2026-12-16-struct-regexp-string-rest.md）:
`k` で選んだメンバー（`rb_struct_lookup`: メンバーにない名前と範囲の外の Integer は nil）を `%v` にし、残りの引数がなければ `%v`、
`%v` が nil なら nil、ほかは `%v.dig(残り)`（Hash・Array・Struct の `dig` は同じ手順を続ける。`dig` を持たない値は TypeError）。残りの引数は3つまで
（多すぎる・足りない引数は `variadicArityTag` で意味論の対象外）。 -/
def structDigM (c : String) (xs : List String) : MethodDef :=
  let v := Expr.var structV
  let rest : List Expr := structDigArgs.map (fun (d, _) => .var d)
  -- Array・Hash は組み込みの `dig`、`dig` を定義できない Symbol・true・false・Range・Proc は TypeError、ほかは `digOn`
  -- （クラスの `dig` を呼ぶか TypeError。`objIntrospect`）
  let next (ws : List Expr) : Expr :=
    .ite (.orOp (.isA v "Array") (.isA v "Hash")) (.send v "dig" ws)
      (["Symbol", "TrueClass", "FalseClass", "Range", "Proc"].foldr
        (fun c r => .ite (.isA v c) (.raiseC "TypeError" (.str s!"{c} does not have #dig method")) r)
        (.send v digOn ws))
  let tail : Expr :=
    .ite (.var "%o1") v (.ite (.binop .eq v .nil) .nil
      (.ite (.var "%o2") (next (rest.take 1))
        (.ite (.var "%o3") (next (rest.take 2)) (next rest))))
  { name := methodKey c "dig", params := selfKey :: structK :: structDigArgs.map (·.1),
    defaults := structDigArgs.map (fun (_, o) => .seq (.assign o (.bool true)) .nil),
    body := .seq (.assign structV (structPickWithE xs (fun x => .ivar ("@" ++ x)) .nil .nil .nil "Struct#dig")) tail,
    arityMsg := some variadicArityTag }

/-- Struct が作る、メンバーを並べて読み書きするメソッド:
- `size`・`length`: メンバーの数。`values`・`deconstruct`: `to_a` と同じ新しい配列
- `[]`・`[]=`: `structPickE` で選んだメンバーを読む・書く（`[]=` は書いた値を返す）
- `each_pair`: メンバーごとに `[:x, 値]` を1つ渡し、self を返す（ブロックの引数が2つなら組が分かれる。ブロックなしは意味論の対象外）
- `eql?`: 同じクラスのオブジェクトで、メンバーごとに `eql?` が真（CRuby の `rb_struct_eql`） -/
def structIndexMethods (c : String) (xs : List String) : Methods :=
  let vals := Expr.arr (xs.map (fun x => .ivar ("@" ++ x)))
  [{ name := methodKey c "size", params := [selfKey], body := .int xs.length },
   { name := methodKey c "length", params := [selfKey], body := .int xs.length },
   { name := methodKey c "values", params := [selfKey], body := vals },
   { name := methodKey c "deconstruct", params := [selfKey], body := vals },
   { name := methodKey c "[]", params := [selfKey, structK], body := structPickE xs (fun x => .ivar ("@" ++ x)) },
   { name := methodKey c "[]=", params := [selfKey, structK, structV],
     body := structPickE xs (fun x => .seq (.ivarSet ("@" ++ x) (.var structV)) (.var structV)) },
   { name := methodKey c "each_pair", params := [selfKey],
     body := .ite .blockGiven (xs.foldr (fun x b => .seq (.yield [.arr [.sym x, .ivar ("@" ++ x)]]) b) .self)
       (outOfModelE "Struct#each_pair without a block") },
   { name := methodKey c "eql?", params := [selfKey, structV],
     body := .ite (.isA (.var structV) c)
       (xs.foldr (fun x r => .andOp (.send (.ivar ("@" ++ x)) "eql?" [.send (.var structV) x []]) r) (.bool true))
       (.bool false) },
   -- `===` は Object#===（`rb_equal`）で `==` を呼ぶ（docs/decisions/2026-12-16-struct-regexp-string-rest.md）
   { name := methodKey c "===", params := [selfKey, structV], body := .opCall .eq .self (.var structV) },
   structDigM c xs]

/-- Struct のクラス `c`（メンバー `xs`）に、`Struct.new` が作るメソッド:
- `C#initialize(%ctor, x₁ = nil, ...)`: オブジェクトをヒープに移してから、メンバーごとに `@x = x`。引数が多すぎれば
  ArgumentError「struct size differs」
- メンバーごとの読み書き `C#x`・`C#x=`（`attr_accessor` と同じ。メンバーの値はインスタンス変数 `@x` に置く）
- `C#to_a`（メンバーの値を並べた新しい配列）、`C#to_s`・`C#inspect`（`#<struct C x=1, y=2>`。式展開の `objToS?` と同じ）
- `structIndexMethods` と Enumerable のメソッド（docs/decisions/2026-12-13-struct-enumerable.md） -/
def structMethods (c : String) (xs : List String) : Methods :=
  { name := ctorName c, params := ctorKey :: xs, defaults := xs.map (fun _ => .nil),
    body := .seq (.assign ctorKey (.send (.var ctorKey) allocName []))
      (xs.foldr (fun x b => .seq (.ivarSet ("@" ++ x) (.var x)) b) (.var ctorKey)),
    arityMsg := some "struct size differs" } ::
  { name := methodKey c "to_a", params := [selfKey], body := .arr (xs.map (fun x => .ivar ("@" ++ x))) } ::
  { name := methodKey c "to_s", params := [selfKey], body := .interp [.self] } ::
  { name := methodKey c "inspect", params := [selfKey], body := .interp [.self] } ::
  -- `to_h`・`members`・`each`
  structToH c xs :: structMembersM c xs ::
  { name := methodKey c "each", params := [selfKey],
    body := .ite .blockGiven (xs.foldr (fun x b => .seq (.yield [.ivar ("@" ++ x)]) b) .self) (outOfModelE "Struct#each without a block") } ::
  xs.flatMap (fun x => [ClassMember.toMethod c (.reader x), ClassMember.toMethod c (.writer x)]) ++
  -- Struct が持つほかのメソッドと、Struct が include する Enumerable（Struct のメソッドが先に見つかる。`size` があるので sized）
  structIndexMethods c xs ++
  -- ブロックの要る本体は、ブロックなしなら Enumerator を返す（Set と同じ `enumrWrapM`。docs/decisions/2026-12-16-struct-regexp-string-rest.md）
  (enumerableMethods c ++ enumMoreMethods c true ++ enumZipMinmaxMethods c ++ enumSliceWhenMethods c ++ enumExtraMethods c ++
    [enumMethod c "cycle" [cmpA] [enumOptU] enumCycleE,
     enumGrepM c "grep" true (.send (.var cmpA) "===" [.var enumX]),
     enumGrepM c "grep_v" false (.send (.var cmpA) "===" [.var enumX])]).map (enumrWrapM c)

/-- Data のクラス `c`（メンバー `xs`）に、`Data.define` が作るメソッド（docs/decisions/2026-12-02-data-module.md）:
- `C#initialize(%ctor, x₁, ...)`: オブジェクトをヒープに移してから、メンバーごとに `@x = x`。引数の数の誤りは `dataArityMsg`
- メンバーごとの読み出し `C#x`（書き込みはない）、`C#to_h`・`C#members`・`C#to_s`・`C#inspect`（`#<data C x=1, y=2>`）
- `C#with(%kw)`: `harness/ast.rb` は `v.with(x: e, ...)` を Hash を1つ渡す呼び出しに読む。キーがどれもメンバーなら、
  渡したメンバーを置き換えた新しいオブジェクト（`C.new(%kw.fetch(:x, @x), ...)`）。メンバーでないキーがあれば意味論の対象外。
  引数なしの `v.with` は受け手そのもの（`%kw` の既定値 nil で見分ける） -/
def dataMethods (c : String) (xs : List String) : Methods :=
  { name := ctorName c, params := ctorKey :: xs,
    body := .seq (.assign ctorKey (.send (.var ctorKey) allocName []))
      (xs.foldr (fun x b => .seq (.ivarSet ("@" ++ x) (.var x)) b) (.var ctorKey)),
    arityMsg := some dataArityTag } ::
  { name := methodKey c "to_s", params := [selfKey], body := .interp [.self] } ::
  { name := methodKey c "inspect", params := [selfKey], body := .interp [.self] } ::
  structToH c xs :: structMembersM c xs ::
  { name := methodKey c "with", params := [selfKey, withKw], defaults := [.nil],
    body := .ite (.isA (.var withKw) "NilClass") .self <| .ite (.binop .eq (xs.foldl (fun n x =>
        .binop .add n (.ite (.send (.var withKw) "key?" [.sym x]) (.int 1) (.int 0))) (.int 0))
        (.send (.var withKw) "size" []))
      (.new c (xs.map (fun x => .send (.var withKw) "fetch" [.sym x, .ivar ("@" ++ x)])))
      (outOfModelE "Data#with with a keyword that is not a member") } ::
  xs.map (fun x => ClassMember.toMethod c (.reader x))

/-- 名前が `p#` で始まるメソッドを、クラス `c` のメソッド `c#...` にしたもの（継承したメソッド）。 -/
def MethodDef.inheritTo (p c : String) (m : MethodDef) : Option MethodDef :=
  if m.name.startsWith (p ++ "#") then some { m with name := c ++ "#" ++ String.ofList (m.name.toList.drop (p.length + 1)) }
  else none

/-- include したモジュールのメソッドを、クラスのメソッド `C#m` の名前で写したもの。後に include したモジュールが先
（Ruby の祖先の順）。モジュールのメソッドは本体の `self` をクラスのオブジェクトにして動くので、写せばそのクラスのメソッドとして呼べる。 -/
def ClassDef.inclMethods (cd : ClassDef) (ms : Methods) : Methods :=
  cd.includes.reverse.flatMap (fun m =>
    -- 組み込みのモジュール Comparable
    if m = "Comparable" then comparableMethods cd.name else
    -- 組み込みのモジュール Enumerable
    -- 残りの Enumerable（`size` を定義するクラスかどうかで each_slice・each_cons が変わる）
    if m = "Enumerable" then enumerableMethods cd.name ++ enumMoreMethods cd.name (cd.definesSize ms) ++ enumZipMinmaxMethods cd.name
      ++ enumSliceWhenMethods cd.name ++ enumExtraMethods cd.name
    else ms.filterMap (MethodDef.inheritTo m cd.name))

/-- ヒープに置くクラスか（Comparable を include したクラスも、`==` が同一性を見るのでヒープに置く）。 -/
def ClassDef.onHeap (cd : ClassDef) : Bool := cd.mutable || cd.includes.contains "Comparable"

/-- include したモジュールのメソッドがインスタンス変数に代入するか（docs/decisions/2026-12-16-object-introspect.md）。
代入するなら、クラスの本体が代入しなくてもヒープに置く（作った後にインスタンス変数が変わるので）。 -/
def ClassDef.inclMutates (cd : ClassDef) (ms : Methods) : Bool :=
  (cd.inclMethods ms).any (fun m => m.body.hasIvarSet)

/-- 継承しない・Struct でないクラスに include したとき: `toMethods` の本体のメソッドの直後にモジュールのメソッドを入れる。
ヒープに置くかどうかは、本体（`onHeap`）と、モジュールのメソッドがインスタンス変数に代入するか（`inclMutates`）で決まる。 -/
def ClassDef.inclToMethods (cd : ClassDef) (ms : Methods) : Methods :=
  let own := cd.members.reverse.map (ClassMember.toMethod cd.name)
  let ctor := if cd.members.any ClassMember.isInit then [] else [{ name := ctorName cd.name, params := [ctorKey], body := .var ctorKey }]
  let all := own ++ cd.inclMethods ms ++ ctor
  if cd.onHeap || cd.inclMutates ms then all.map (MethodDef.allocFirst cd.name) else all

/-- クラスの定義を実行したときにメソッド表の先頭に足すメソッド。継承しないクラスは `toMethods`。
`class C < P` は、C で定義したメソッドの後に、P のメソッド（P が継承したものを含む）を `C#m` の名前で写したものを並べる
（C で定義した名前は先に見つかる）。initialize がなければ P のものを使う。ヒープに置くクラスなら、initialize の先頭で
作りかけのオブジェクトをヒープに移す（P の initialize がすでに移していれば何もしない）。
例外クラスを継承したクラスは、印 `excMarker C` だけを足す。 -/
def ClassDef.methodsIn (cd : ClassDef) (ms : Methods) : Methods :=
  -- モジュールの関数 `M.f` とクラスの関数 `C.f`（docs/decisions/2026-12-13-class-consts-functions.md）が先
  cd.smethods.reverse.map (fun m => { m with name := cd.name ++ "." ++ m.name }) ++
  -- モジュールは、本体のメソッド `M#m` と印
  if cd.isModule then
    cd.members.reverse.map (ClassMember.toMethod cd.name) ++ [{ name := modMarker cd.name, params := [], body := .nil }] else
  -- Struct のクラスは、本体に書いたメソッドの後に `Struct.new` が作るメソッド
  -- include したモジュールのメソッドは、本体のメソッドの後、Struct・Data が作るメソッドの前
  if let some xs := cd.struct then
    cd.members.reverse.map (ClassMember.toMethod cd.name) ++ cd.inclMethods ms ++
      (if cd.data then dataMethods cd.name xs else structMethods cd.name xs) else
  match cd.parent with
  | none => if cd.includes.isEmpty then cd.toMethods else cd.inclToMethods ms
  | some p =>
    if excBased ms p then [{ name := excMarker cd.name, params := [], body := .nil }]
    else
      let all := cd.members.reverse.map (ClassMember.toMethod cd.name) ++ cd.inclMethods ms ++
        ms.filterMap (MethodDef.inheritTo p cd.name)
      if cd.mutable || cd.inclMutates ms then all.map (MethodDef.allocFirst cd.name) else all

/-- 本体の続き（`ClassDef.again`）を実行したときの状態: include したモジュールの印を、いまの並びに置き換える（なければ置く）。 -/
def ClassDef.registerAgain (cd : ClassDef) (st : St) : St :=
  let own : HeapObj → Bool
    | .incl c _ => c == cd.name
    | _ => false
  if cd.includes.isEmpty then st
  else if st.heap.any own then
    { st with heap := st.heap.map (fun o => if own o then .incl cd.name cd.includes.reverse else o) }
  else { st with heap := st.heap ++ [.incl cd.name cd.includes.reverse] }

/-- クラスの定義を実行したときの状態: 継承したクラスなら、ヒープの末尾に印 `HeapObj.cls C P` を置く。 -/
def ClassDef.registerCls (cd : ClassDef) (st : St) : St :=
  if cd.again then cd.registerAgain st else
  -- include したモジュールの印 `HeapObj.incl C Ms`（include がなければ置かない）
  let st := if cd.includes.isEmpty then st else { st with heap := st.heap ++ [.incl cd.name cd.includes.reverse] }
  -- Struct のクラスは印 `HeapObj.strct C xs`（Data のクラスは `HeapObj.dataC C xs`）
  if let some xs := cd.struct then { st with heap := st.heap ++ [if cd.data then .dataC cd.name xs else .strct cd.name xs] } else
  match cd.parent with
  | none => st
  | some p => { st with heap := st.heap ++ [.cls cd.name p] }

/-- キーの比べ方を決めるメソッド（`==`・`eql?`・`hash`）のうち、クラス `cd` が本体で定義するか、すぐ上のクラスか include した
モジュールから受けつぐもの。 -/
def ClassDef.keyDefs (cd : ClassDef) (h : Heap) : List String :=
  ["==", "eql?", "hash"].filter (fun f =>
    cd.members.any (fun m => match m with
      | .defn d => d.name == f
      | .reader x => x == f
      | .writer _ => false) ||
    (cd.parent.toList ++ cd.includes).any (fun p => definesH h p f))

/-- クラスの定義を実行したときの状態: `registerCls` の印と、`==`・`eql?`・`hash` を持つクラスの印 `HeapObj.defines`。 -/
def ClassDef.register (cd : ClassDef) (st : St) : St :=
  match cd.keyDefs st.heap with
  | [] => cd.registerCls st
  | fs => let st' := cd.registerCls st; { st' with heap := st'.heap ++ fs.map (.defines cd.name) }

def classDefError : Error :=
  .outOfModel "class definition outside the spinelean subset (reopening, builtin class or reserved method name)"

/-- トップレベルの文を順に実行する。`def` はその時点でメソッド表の先頭に入る（後の定義が優先）。
名前が `topDefOk` でない `def` は意味論の対象外（`topDefError`）。 -/
def runTop (mode : IntMode) (fuel : Nat) : Methods → Program → St → Outcome Unit
  | _, [], st => (.ok (), st)
  | ms, .defn m :: rest, st =>
    if topDefOk m then runTop mode fuel (m :: ms) rest st else (.error (topDefError m), st)
  | ms, .classDef cd :: rest, st =>
    if cd.ok ms then runTop mode fuel (cd.methodsIn ms ++ ms) rest (cd.register st) else (.error classDefError, st)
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
  String.join st.out.reverse

mutual
/-- 式が `while` を含むか。 -/
def Expr.hasWhile : Expr → Bool
  | .int _ | .bool _ | .nil | .var _ | .str _ | .self | .ivar _ | .float _ _ => false
  | .assign _ e | .neg e | .ivarSet _ e => e.hasWhile
  | .binop _ a b | .opCall _ a b | .seq a b => a.hasWhile || b.hasWhile
  | .ite c t e => c.hasWhile || t.hasWhile || e.hasWhile
  | .call _ args | .puts args | .interp args | .new _ args | .arr args | .yield args | .hash args | .pOut args | .printOut args => Expr.hasWhileList args
  | .send r _ args => r.hasWhile || Expr.hasWhileList args
  | .whileLoop _ _ | .doWhile _ _ => true
  -- ブロックつきの繰り返し（each など）も、Spinel の Bignum への昇格では while と同じに扱う
  | .sendBlock _ _ _ _ _ _ => true
  | .callBlock _ _ _ _ _ => true
  | .blockGiven => false
  | .next e | .brk e | .ret e => e.hasWhile
  -- Proc もブロックと同じに扱う
  | .cvar _ => false
  | .cassign _ e => e.hasWhile
  | .procLit _ _ _ _ => true
  | .callProc _ _ _ => true
  | .sendProc _ _ _ _ => true
  | .andOp a b | .orOp a b => a.hasWhile || b.hasWhile
  | .notOp e => e.hasWhile
  | .caseWhen sub _ bodies => sub.hasWhile || Expr.hasWhileList bodies
  | .range a b _ => a.hasWhile || b.hasWhile
  | .sym _ | .const _ => false
  | .constSet _ e => e.hasWhile
  | .masgn _ args => Expr.hasWhileList args
  | .isA e _ | .raiseC _ e | .raiseV e => e.hasWhile
  | .rescue b _ hs => b.hasWhile || Expr.hasWhileList hs
  | .ensure b e => b.hasWhile || e.hasWhile
  | .rescueEx b _ hs e _ => b.hasWhile || Expr.hasWhileList hs || e.hasWhile
  -- retry は本体をやり直すので、while と同じく繰り返しとして扱う（Spinel の昇格の扱いも while と同じに保守的にする）
  | .retry => true

def Expr.hasWhileList : List Expr → Bool
  | [] => false
  | e :: es => e.hasWhile || Expr.hasWhileList es
end

def ClassMember.hasWhile : ClassMember → Bool
  | .defn m => m.body.hasWhile
  | .reader _ => false
  | .writer _ => false

def TopStmt.hasWhile : TopStmt → Bool
  | .defn m => m.body.hasWhile
  | .expr e => e.hasWhile
  | .classDef cd => cd.members.any ClassMember.hasWhile

def Program.hasWhile (p : Program) : Bool := p.any TopStmt.hasWhile

/-- `when` のパターンが int64 の外の整数リテラルを含むか。 -/
def CasePat.isBig : CasePat → Bool
  | .int n => !inInt64 n
  | .range lo hi _ => !inInt64 lo || !inInt64 hi
  | .frange lo hi _ => (match lo with | .int n => !inInt64 n | _ => false) || (match hi with | .int n => !inInt64 n | _ => false)
  | .str _ | .sym _ => false

mutual
/-- 式が int64 の外の整数リテラル（Spinel では Bignum）を含むか（docs/decisions/2026-12-18-bignum.md）。 -/
def Expr.hasBigLit : Expr → Bool
  | .int n => !inInt64 n
  | .bool _ | .nil | .var _ | .str _ | .self | .ivar _ | .float _ _ => false
  | .assign _ e | .neg e | .ivarSet _ e => e.hasBigLit
  | .binop _ a b | .opCall _ a b | .seq a b => a.hasBigLit || b.hasBigLit
  | .ite c t e => c.hasBigLit || t.hasBigLit || e.hasBigLit
  | .call _ args | .puts args | .interp args | .new _ args | .arr args | .yield args | .hash args | .pOut args | .printOut args => Expr.hasBigLitList args
  | .send r _ args => r.hasBigLit || Expr.hasBigLitList args
  | .whileLoop c body | .doWhile c body => c.hasBigLit || body.hasBigLit
  | .sendBlock r _ args _ _ body => r.hasBigLit || Expr.hasBigLitList args || body.hasBigLit
  | .callBlock _ args _ _ body => Expr.hasBigLitList args || body.hasBigLit
  | .blockGiven => false
  | .next e | .brk e | .ret e => e.hasBigLit
  | .cvar _ => false
  | .cassign _ e => e.hasBigLit
  | .procLit _ _ _ body => body.hasBigLit
  | .callProc _ args pe => Expr.hasBigLitList args || pe.hasBigLit
  | .sendProc r _ args pe => r.hasBigLit || Expr.hasBigLitList args || pe.hasBigLit
  | .andOp a b | .orOp a b => a.hasBigLit || b.hasBigLit
  | .notOp e => e.hasBigLit
  | .caseWhen sub pats bodies => sub.hasBigLit || pats.any (·.any CasePat.isBig) || Expr.hasBigLitList bodies
  | .range a b _ => a.hasBigLit || b.hasBigLit
  | .sym _ | .const _ => false
  | .constSet _ e => e.hasBigLit
  | .masgn _ args => Expr.hasBigLitList args
  | .isA e _ | .raiseC _ e | .raiseV e => e.hasBigLit
  | .rescue b _ hs => b.hasBigLit || Expr.hasBigLitList hs
  | .ensure b e => b.hasBigLit || e.hasBigLit
  | .rescueEx b _ hs e _ => b.hasBigLit || Expr.hasBigLitList hs || e.hasBigLit
  | .retry => false

def Expr.hasBigLitList : List Expr → Bool
  | [] => false
  | e :: es => e.hasBigLit || Expr.hasBigLitList es
end

/-- メソッドの本体と既定引数の式（本体の前に評価する）のどちらかが int64 の外の整数リテラルを含むか。 -/
def MethodDef.hasBigLit (m : MethodDef) : Bool := m.body.hasBigLit || Expr.hasBigLitList m.defaults

def ClassMember.hasBigLit : ClassMember → Bool
  | .defn m => m.hasBigLit
  | .reader _ => false
  | .writer _ => false

def TopStmt.hasBigLit : TopStmt → Bool
  | .defn m => m.hasBigLit
  | .expr e => e.hasBigLit
  | .classDef cd => cd.members.any ClassMember.hasBigLit || cd.smethods.any MethodDef.hasBigLit

mutual
/-- 式が例外を受け止める形（`rescue`・`ensure`）を含むか（docs/decisions/2026-12-18-bignum.md）。 -/
def Expr.hasHandler : Expr → Bool
  | .int _ => false
  | .bool _ | .nil | .var _ | .str _ | .self | .ivar _ | .float _ _ => false
  | .assign _ e | .neg e | .ivarSet _ e => e.hasHandler
  | .binop _ a b | .opCall _ a b | .seq a b => a.hasHandler || b.hasHandler
  | .ite c t e => c.hasHandler || t.hasHandler || e.hasHandler
  | .call _ args | .puts args | .interp args | .new _ args | .arr args | .yield args | .hash args | .pOut args | .printOut args => Expr.hasHandlerList args
  | .send r _ args => r.hasHandler || Expr.hasHandlerList args
  | .whileLoop c body | .doWhile c body => c.hasHandler || body.hasHandler
  | .sendBlock r _ args _ _ body => r.hasHandler || Expr.hasHandlerList args || body.hasHandler
  | .callBlock _ args _ _ body => Expr.hasHandlerList args || body.hasHandler
  | .blockGiven => false
  | .next e | .brk e | .ret e => e.hasHandler
  | .cvar _ => false
  | .cassign _ e => e.hasHandler
  | .procLit _ _ _ body => body.hasHandler
  | .callProc _ args pe => Expr.hasHandlerList args || pe.hasHandler
  | .sendProc r _ args pe => r.hasHandler || Expr.hasHandlerList args || pe.hasHandler
  | .andOp a b | .orOp a b => a.hasHandler || b.hasHandler
  | .notOp e => e.hasHandler
  | .caseWhen sub pats bodies => sub.hasHandler || Expr.hasHandlerList bodies
  | .range a b _ => a.hasHandler || b.hasHandler
  | .sym _ | .const _ => false
  | .constSet _ e => e.hasHandler
  | .masgn _ args => Expr.hasHandlerList args
  | .isA e _ | .raiseC _ e | .raiseV e => e.hasHandler
  | .rescue _ _ _ | .ensure _ _ | .rescueEx _ _ _ _ _ => true
  | .retry => false

def Expr.hasHandlerList : List Expr → Bool
  | [] => false
  | e :: es => e.hasHandler || Expr.hasHandlerList es
end

def MethodDef.hasHandler (m : MethodDef) : Bool := m.body.hasHandler || Expr.hasHandlerList m.defaults

def TopStmt.hasHandler : TopStmt → Bool
  | .defn m => m.hasHandler
  | .expr e => e.hasHandler
  | .classDef cd => cd.members.any (fun | .defn m => m.hasHandler | _ => false) || cd.smethods.any MethodDef.hasHandler

def Program.hasHandler (p : Program) : Bool := p.any TopStmt.hasHandler

theorem hasHandlerList_map_int (xs : List Int) : Expr.hasHandlerList (xs.map Expr.int) = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Expr.hasHandlerList, Expr.hasHandler, ih]

def Program.hasBigLit (p : Program) : Bool := p.any TopStmt.hasBigLit

/-- Spinel の既定のモードは、`while` の中で `x = x * y` のように増えていくローカル変数を
自動で Bignum にする（README の Integer overflow の節。判定は静的解析で、その変数から代入された変数や
メソッドの戻り値にも広がる）。この意味論は Bignum を持たず、どの変数が昇格するかも定めないので、
**Spinel モードで `while` を含むプログラムが整数のオーバーフローを起こしたら意味論の対象外** にする
（docs/decisions/2026-11-30-while.md）。範囲に収まる計算は昇格してもしなくても同じ結果になる。
同じく、int64 の外の整数リテラル（Bignum）を含むプログラムでは、Spinel が値の型を静的に Bignum にして、範囲に収まる値どうしの
演算でも RangeError にしないことがある（`x = 2**100; x = 3; x * 2**62` など）ので、Spinel モードの RangeError は意味論の対象外にする
（docs/decisions/2026-12-18-bignum.md）。 -/
def spinelPromotion (mode : IntMode) (p : Program) : Error → Error
  | .exc "RangeError" msg r =>
    if p.hasWhile = true ∧ mode = .spinel then
      .outOfModel s!"integer overflow in a program with while ({msg}); Spinel may promote the local to a Bignum"
    else if p.hasBigLit = true ∧ mode = .spinel then
      .outOfModel s!"RangeError in a program with a Bignum literal ({msg}); Spinel may type the value as a Bignum"
    else .exc "RangeError" msg r
  | e => e

/-- 意味論で実行した結果（`spinelPromotion` を当てる前）。 -/
def runProgramRaw (mode : IntMode) (fuel : Nat) (p : Program) : RunResult :=
  match runTop mode fuel [] p { env := [], out := [] } with
  | (.ok (), st) => { stdout := st.stdout, error := none }
  | (.error e, st) => { stdout := st.stdout, error := some e }

/-- トップレベルまで伝わってきた失敗の読み替え（docs/decisions/2026-12-01-block-return.md）。
- `ret v`: トップレベルに書いた、`&blk` を受け取るメソッドへのブロックの `return`（`homeO` が `ret` に戻したもの）。
  CRuby も Spinel もプログラムをそこで正常に終える（`harness/ast.rb` はほかのトップレベルの `return` を読まない）
- `brkProc`: どの呼び出しにも受け止められなかった proc の `break`（作った呼び出しがもう終わっているか、`proc { }` で作ったもの）。
  Ruby では `break` を実行したところで LocalJumpError になる。`rescue` を持たない意味論では、ここまで伝えても出力は同じ
- `retProc`: トップレベルで作った proc（呼び出しの印がない）の `return`。CRuby も Spinel も、メソッドの中で呼んでも
  プログラムを正常に終える（は意味論の対象外にしていた）
- `retHome`: 作った呼び出しがもう終わっている proc の `return`。LocalJumpError（`unexpected return`）。
  `brkProc` と同じく、ここまで伝えても出力は同じ

この3つは `&blk` を受け取るメソッドへのブロック・Proc を含むプログラムでしか起きない。そうしたプログラムでは `hasWhile` が true なので、
読み替えは `hasWhile` が true のプログラムにだけ当てる（while もブロックも Proc も含まないプログラムでは結果を何も変えない。`runProgram_of_noWhile`） -/
def topError : Error → Option Error
  | .ret _ => none
  | .brkProc _ _ => some (.exc "LocalJumpError" "break from proc-closure")
  | .retProc _ _ => none
  | .retHome _ _ => some (.exc "LocalJumpError" "unexpected return")
  | e => some e

/-- fuel 切れで止まった結果か（fuel 切れはそのまま伝える）。 -/
def RunResult.fuelOut (r : RunResult) : Bool :=
  match r.error with
  | some .outOfFuel => true
  | _ => false

/-- int64 の外の整数リテラルと例外を受け止める形（`rescue`・`ensure`）の両方を含むプログラムは、Spinel モードでは結果ごと意味論の対象外。
意味論の RangeError を Spinel が出さない（値を Bignum の型で持つ）ことがあり、受け止めた先の出力や例外は Spinel と違いうるため
（`spinelPromotion` は最後まで伝わった RangeError しか見られない。docs/decisions/2026-12-18-bignum.md）。fuel 切れはそのまま。 -/
def RunResult.adjust (mode : IntMode) (p : Program) (r : RunResult) : RunResult :=
  if p.hasBigLit = true ∧ p.hasHandler = true ∧ r.fuelOut = false ∧ mode = .spinel then
    { stdout := "", error := some (.outOfModel "a program with a Bignum literal and rescue/ensure; Spinel may type a value as a Bignum") }
  else
    { r with error := (if p.hasWhile then r.error.bind topError else r.error).map (spinelPromotion mode p) }

def runProgram (mode : IntMode) (fuel : Nat) (p : Program) : RunResult :=
  (runProgramRaw mode fuel p).adjust mode p

/-- CRuby モードか、`rescue`・`ensure` か int64 の外の整数リテラルのどちらかを含まないプログラムでは、`adjust` は `while` の読み替えと `spinelPromotion` だけ。 -/
theorem RunResult.adjust_of_ok {p : Program} {mode : IntMode} (h : mode = .cruby ∨ p.hasHandler = false ∨ p.hasBigLit = false)
    (r : RunResult) :
    r.adjust mode p = { r with error := (if p.hasWhile then r.error.bind topError else r.error).map (spinelPromotion mode p) } := by
  unfold RunResult.adjust
  rw [if_neg]
  rcases h with h | h | h <;> simp [h]

/-- `while` も `rescue`・`ensure` も含まないプログラムでは、`runProgram` は `runTop` の結果に、失敗のときだけ `spinelPromotion` を当てたもの。 -/
theorem runProgram_of_noWhile {p : Program} (h : p.hasWhile = false) (hh : p.hasHandler = false) (mode : IntMode) (fuel : Nat) :
    runProgram mode fuel p =
      match runTop mode fuel [] p { env := [], out := [] } with
      | (.ok (), st) => { stdout := st.stdout, error := none }
      | (.error e, st) => { stdout := st.stdout, error := some (spinelPromotion mode p e) } := by
  unfold runProgram runProgramRaw RunResult.adjust
  rw [if_neg (by simp [hh])]
  split <;> simp [h]

/-- プログラムが `rescue`・`ensure` を含まないこと（`RunResult.adjust_of_safe` の前提）を示す。
整数リテラルは関係しないので、引数に変数があっても式の形から示せる。 -/
syntax "no_handler" : tactic
macro_rules
  | `(tactic| no_handler) => `(tactic| first
      | decide +kernel
      | (left; simp [Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, Expr.hasHandler, Expr.hasHandlerList, hasHandlerList_map_int]; done)
      | (left; simp [Program.hasHandler, TopStmt.hasHandler, MethodDef.hasHandler, Expr.hasHandler, Expr.hasHandlerList, hasHandlerList_map_int]; decide +kernel))

/-- `rescue`・`ensure` か int64 の外の整数リテラルのどちらかを含まないプログラムでは、`adjust` は `while` の読み替えと `spinelPromotion` だけ。 -/
theorem RunResult.adjust_of_safe {p : Program} (h : p.hasHandler = false ∨ p.hasBigLit = false) (mode : IntMode) (r : RunResult) :
    r.adjust mode p = { r with error := (if p.hasWhile then r.error.bind topError else r.error).map (spinelPromotion mode p) } := by
  unfold RunResult.adjust
  rw [if_neg]
  rcases h with h | h <;> simp [h]

/-- `while` も int64 の外の整数リテラルも含まないプログラムでは、`spinelPromotion` は何もしない。 -/
theorem spinelPromotion_of_noBig {p : Program} (h : p.hasWhile = false) (hb : p.hasBigLit = false)
    (mode : IntMode) (e : Error) : spinelPromotion mode p e = e := by
  unfold spinelPromotion
  split
  · simp [h, hb]
  · rfl

/-! ## 展開の式を前もって作る

`simp [f]` は、`f` の分岐ごとの等式（`f.eq_1` など）を使う。まだなければその場で作るが、別のファイルで作ったものは残らないので、
`evalSend` のような大きい関数では、使うファイルのそれぞれが毎回 10 秒以上かけて作り直す。定義のあるこのファイルで1度作っておけば、
どのファイルもそれを使う。1つずつ別の定理にしてあるのは、並列に作るため。 -/

theorem evalSend_eqns : True := by have := @evalSend.eq_1; trivial
theorem evalSendMore_eqns : True := by have := @evalSendMore.eq_1; trivial
theorem blockSendO_eqns : True := by have := @blockSendO.eq_1; trivial
theorem hasProcRet_eqns : True := by have := @Expr.hasProcRet.eq_1; trivial
theorem classAncestors_eqns : True := by have := @classAncestors.eq_1; trivial

end SpinelSem
