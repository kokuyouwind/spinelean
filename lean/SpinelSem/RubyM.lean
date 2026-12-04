import SpinelSem.Eval
import SpinelSem.SimpAttr

namespace SpinelSem

/-!
# RubyM: Ruby のコードを Lean のコードとして書くためのモナド（BalasRuby 段階1）

段階1の新しい土台（docs/decisions/2026-11-30-rubym.md）。

```
Ruby ソース ─(Prism / harness/ast.rb)→ 意味論の AST（Expr）
            ─(翻訳 denote、この定義)→ RubyM の Lean のコード
            ─(一般の定理 denote_correct、DenoteProof.lean)→ 「評価器 eval の結果 = その Lean のコードの結果」
```

`RubyM α` は「モード（と while の fuel）を読み、ローカル変数と出力の状態を持ち、例外で止まりうる」計算。
評価器 `eval` と違い、fuel を数えるのは **while の繰り返しとメソッド呼び出しだけ** で、
式の入れ子ごとには数えない。翻訳 `denote` は `Expr` についての構造的な再帰なので、
`denote call e` を展開すると、Ruby のコードとほぼ同じ形の普通の Lean のコード（do 記法）になる。
人が仕様を証明するのはこの Lean のコードについて。

メソッド呼び出しは、呼び出し先を引数 `call : Callee` で受け取る（開いた再帰）。
プログラムのメソッド表から作る `table ms k` が、深さ `k` までの呼び出しを表す。
-/

/-- 読むだけの文脈: Integer のモードと、while の繰り返しの上限。段階5で、いまのメソッドに渡されたブロック `blk` を足した
（docs/decisions/2026-11-30-yield.md。省略すると `none`）。 -/
structure Ctx where
  mode : IntMode
  fuel : Nat
  blk : Option Blk := none

/-- Ruby のコードを表す Lean のコード。結果は評価器と同じ `Outcome`（例外で止まっても状態は残る）。 -/
def RubyM (α : Type) : Type := Ctx → St → Outcome α

namespace RubyM

@[inline] protected def pure (a : α) : RubyM α := fun _ st => (.ok a, st)

@[inline] protected def bind (x : RubyM α) (f : α → RubyM β) : RubyM β := fun c st =>
  bindO (x c st) (fun a st' => f a c st')

instance : Monad RubyM where
  pure := RubyM.pure
  bind := RubyM.bind

theorem ext {x y : RubyM α} (h : ∀ c st, x c st = y c st) : x = y := funext fun c => funext (h c)

@[simp] theorem pure_run (a : α) (c : Ctx) (st : St) : (pure a : RubyM α) c st = (.ok a, st) := rfl

theorem bind_run (x : RubyM α) (f : α → RubyM β) (c : Ctx) (st : St) :
    (x >>= f) c st = bindO (x c st) (fun a st' => f a c st') := rfl

theorem bind_run_ok {x : RubyM α} {f : α → RubyM β} {c : Ctx} {st st' : St} {a : α}
    (h : x c st = (.ok a, st')) : (x >>= f) c st = f a c st' := by
  rw [bind_run, h]; rfl

theorem bind_run_error {x : RubyM α} {f : α → RubyM β} {c : Ctx} {st st' : St} {e : Error}
    (h : x c st = (.error e, st')) : (x >>= f) c st = (.error e, st') := by
  rw [bind_run, h]; rfl

instance : LawfulMonad RubyM := LawfulMonad.mk'
  (id_map := fun x => ext fun c st => by
    show bindO (x c st) (fun a st' => (Except.ok (id a), st')) = _
    rcases x c st with ⟨_ | _, _⟩ <;> rfl)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => ext fun c st => by
    simp only [bind_run]
    rcases x c st with ⟨_ | _, _⟩ <;> rfl)

/-- `if` の後ろの続きを両方の枝に入れる（読める Lean のコードと翻訳の一致を `simp` で確かめるため）。 -/
theorem ite_bind {c : Prop} [Decidable c] (a b : RubyM α) (f : α → RubyM β) :
    ((if c then a else b) >>= f) = if c then a >>= f else b >>= f := by
  split <;> rfl

end RubyM

/-! ## Ruby の基本の操作 -/

/-- 例外（や fuel 切れ）で止まる。 -/
def RubyM.throw (e : Error) : RubyM α := fun _ st => (.error e, st)

/-- 整数リテラル（Spinel モードで int64 の範囲外なら意味論の対象外）。 -/
def lit (n : Int) : RubyM Value := fun c st => liftE st (evalLit c.mode n)

/-- ローカル変数を読む（未代入なら nil）。 -/
def var (x : String) : RubyM Value := fun _ st => (.ok (st.env.lookup x), st)

/-- ローカル変数に代入する。値は代入した値（Ruby の `x = v` の値）。 -/
def assign (x : String) (v : Value) : RubyM Value := fun _ st => (.ok v, { st with env := st.env.set x v })

/-- 二項演算（`+ - * / % < <= > >= == !=`）。 -/
def binop (op : BinOp) (a b : Value) : RubyM Value := fun c st => binopO c.mode op a b st

/-- 範囲 `a..b`（`x` なら `a...b`。段階11）。 -/
def rangeM (x : Bool) (a b : Value) : RubyM Value := fun _ st => liftE st (evalRange x a b)

/-- 単項マイナス。 -/
def neg (a : Value) : RubyM Value := fun c st => liftE st (evalNeg c.mode a)

/-- Symbol のリテラル `:s`（段階38）。 -/
def symLit (s : String) : RubyM Value := fun _ st => (.ok (.sym s), st)

/-- 定数 `X` の参照（段階38）。まだ代入されていなければ NameError。 -/
def constM (x : String) : RubyM Value := fun _ st => constO st x

/-- 定数への代入 `X = v`（段階38）。 -/
def constSetM (x : String) (v : Value) : RubyM Value := fun _ st => constSetO st x v

/-- 多重代入（段階38）。右辺は評価ずみ。値は nil。 -/
def masgnM (ts : List MTarget) (vs : List Value) : RubyM Value := fun _ st => masgnO ts vs st

/-- `v.is_a?(C)`（段階39）。 -/
def isAM (c : String) (v : Value) : RubyM Value := fun _ st => (.ok (.bool (isAVH st.heap v c)), st)

/-- `raise C, msg`（段階39）。 -/
def raiseCM (c : String) (v : Value) : RubyM Value := fun _ st => liftE st (raiseCE c v)

/-- `raise v`（段階39）。 -/
def raiseVM (v : Value) : RubyM Value := fun _ st => liftE st (raiseVE v)

/-- `puts(v1, ...)`。値は nil。 -/
def puts (vs : List Value) : RubyM Value := fun _ st => putsO vs st

/-- `p(v1, ...)`（段階29）。それぞれの `inspect` を1行ずつ出し、引数なしなら nil、1つならその値、2つ以上なら配列を返す。 -/
def pM (vs : List Value) : RubyM Value := fun _ st => pO vs st

/-- `print(v1, ...)`（段階49）。それぞれの `to_s` を改行なしで続けて出し、nil を返す。 -/
def printM (vs : List Value) : RubyM Value := fun _ st => printO vs st

/-- 文字列リテラル（ASCII でなければ意味論の対象外）。段階2 -/
def strLit (s : String) : RubyM Value := fun _ st => liftE st (evalStr s)

/-- Float のリテラル `m × 10^e`（正しく丸めた倍精度）。段階6 -/
def floatLitM (m : Nat) (e : Int) : RubyM Value := pure (.float (floatLit m e))

/-- 式展開 `"…#{v}…"`。部分の値の `to_s` をつなぐ。段階2 -/
def interp (vs : List Value) : RubyM Value := fun _ st => interpO vs st

/-- 組み込みメソッドの呼び出し `v.name(vs)`（`length`、`[]`、`to_s`、`to_i`）。段階2 -/
def send (v : Value) (name : String) (vs : List Value) : RubyM Value := fun c st =>
  liftE st (evalSend c.mode v name vs)

/-- `self`（インスタンスメソッドの中のレシーバ）。段階3 -/
def selfVal : RubyM Value := fun _ st => liftE st (evalSelf st.env)

/-- インスタンス変数 `@x` を読む（代入されていなければ nil）。段階3 -/
def ivar (x : String) : RubyM Value := fun _ st => ivarO st x

/-- インスタンス変数 `@x` に代入する（initialize の中だけ）。段階3 -/
def ivarSet (x : String) (v : Value) : RubyM Value := fun _ st => ivarSetO st x v

/-- while の繰り返し。`i` 回まで繰り返し、尽きたら fuel 切れ。 -/
def whileLoop (cond body : RubyM Value) (c : Ctx) : Nat → St → Outcome Value
  | 0, st => (.error .outOfFuel, st)
  | i + 1, st =>
    match cond c st with
    | (.ok vc, st1) =>
      if vc.truthy then
        match body c st1 with
        | (.ok _, st2) => whileLoop cond body c i st2
        | (.error (.next _), st2) => whileLoop cond body c i st2
        | (.error (.brk v), st2) => (.ok v, st2)
        | (.error e, st2) => (.error e, st2)
      else (.ok .nil, st1)
    | (.error e, st1) => (.error e, st1)

/-- `while cond do body end`。値は nil（`break v` で抜けたら v）。本体の `next` は次の繰り返しへ（段階7）。
繰り返しの上限は文脈の fuel。 -/
def whileM (cond body : RubyM Value) : RubyM Value := fun c st => whileLoop cond body c c.fuel st

/-- `begin body end while cond`（段階15）。本体を1回実行し（`next` なら条件へ、`break v` なら v で終わる）、
そのあとは `while cond do body end` と同じ。 -/
def doWhileM (body cond : RubyM Value) : RubyM Value := fun c st =>
  handleO (body c st) (fun _ st1 => whileLoop cond body c c.fuel st1) (fun v st1 => (.ok v, st1))

/-- メソッドの呼び出し先: メソッド名と引数の値から、呼び出しの結果。 -/
abbrev Callee := String → List Value → RubyM Value

/-- レシーバつきの呼び出し `v.f(vs)`。値オブジェクトならクラスのメソッド `C#f` を呼び出し先 `call` で呼び、
それ以外は組み込みのメソッド（`send`）。段階3 -/
def dispatch (call : Callee) (v : Value) (f : String) (vs : List Value) : RubyM Value := fun c st =>
  dispatchO c.mode (fun g ws s => call g ws c s) v f vs st

/-- 二項演算の呼び出し（段階43）: Comparable を include したクラスのオブジェクトの比較は、クラスのメソッドを呼び出し先 `call` で呼ぶ。
ほかは `binop`（`binopD`）。 -/
def binopM (call : Callee) (op : BinOp) (a b : Value) : RubyM Value := fun c st =>
  binopD c.mode (fun g ws s => call g ws c s) op a b st

/-- `C.new(vs)`: `C#initialize` を、空のオブジェクトを1つ目の引数にして呼ぶ。段階3 -/
def newObj (call : Callee) (cls : String) (vs : List Value) : RubyM Value := call (ctorName cls) (.obj cls [] :: vs)

/-- 配列リテラル `[v1, ...]`: 新しい配列をヒープに置く。段階4 -/
def arrLit (vs : List Value) : RubyM Value := fun _ st => allocO "Array" (.arr vs) st

/-- Hash を作る（段階17）: `vs` は既定値、キー、値、キー、値…（`{k => v, ...}` の既定値は nil）。 -/
def hashLit (vs : List Value) : RubyM Value := fun _ st => hashLitO vs st

/-- ブロック `{ |ps| body }`（`ps` は引数、`ls` はブロックの中だけの変数、`body` は本体の Lean のコード）。段階4 -/
structure Block where
  ps : List String
  ls : List String
  body : RubyM Value

/-- ブロック `{ |ps| body }` を書くための関数（読める Lean のコードで使う）。段階4 -/
def blockM (ps ls : List String) (body : RubyM Value) : Block := ⟨ps, ls, body⟩

/-- 組み込みのメソッド（`each` など）から呼ぶときのブロック: 呼び出した側のローカル変数の上で本体を実行する。段階4 -/
def Block.run (b : Block) : List Value → RubyM Value := fun ws c st => blockO b.ps b.ls (b.body c) ws st

/-- ブロックつきの呼び出し `v.f(vs) { ... }`。段階4の組み込みのメソッド（`each`・`map`・`times`。繰り返しの上限は文脈の fuel）と、
段階5のユーザー定義のクラスのメソッド（呼び出し先 `call` に、`yield` で呼ばれる形のブロックを文脈の `blk` に入れて渡す）。 -/
def sendBlock (call : Callee) (v : Value) (f : String) (vs : List Value) (blk : Block) : RubyM Value := fun c st =>
  blockDispatchO c.mode (fun g ws s => call g ws { c with blk := some (yieldBlkO blk.ps blk.ls (blk.body c)) } s)
    (fun ws s => blk.run ws c s) c.fuel v f vs st

/-- `yield(vs)`: いまのメソッドに渡されたブロックを呼ぶ（なければ LocalJumpError）。段階5 -/
def yieldM (vs : List Value) : RubyM Value := fun c st => yieldO c.blk vs st

/-- `block_given?`: いまのメソッドにブロックが渡されたか。段階7 -/
def blockGivenM : RubyM Value := fun _ st => (.ok (.bool (List.lookup blockMarker st.env).isSome), st)

/-- `next v`: いちばん内側のブロックの本体を値 v で終える（while の中なら次の繰り返しへ）。段階7 -/
def nextM (v : Value) : RubyM Value := RubyM.throw (.next v)

/-- `break v`: いちばん内側のブロックを渡した呼び出し（か while）を値 v で終える。段階7 -/
def breakM (v : Value) : RubyM Value := RubyM.throw (.brk v)

/-- `return v`: いまのメソッドを値 v で終える（`invoke` が受け止める）。段階12 -/
def returnM (v : Value) : RubyM Value := RubyM.throw (.ret v)

/-- トップレベルのメソッドへのブロックつきの呼び出し `f(vs) { ... }`（呼び出し先 `call` に、`yield` で呼ばれる形のブロックを
文脈の `blk` に入れて渡す）。段階7 -/
def callBlockM (call : Callee) (f : String) (vs : List Value) (blk : Block) : RubyM Value := fun c st =>
  callBlockO (call (blockName f) vs { c with blk := some (yieldBlkO blk.ps blk.ls (blk.body c)) }) st

/-! ## Proc（段階8。docs/decisions/2026-11-30-proc.md） -/

/-- Proc にとらえられうるローカル変数を読む（セルなら中身）。 -/
def cvar (x : String) : RubyM Value := fun _ st => cvarO st x

/-- Proc にとらえられうるローカル変数に代入する（セルなら中身を書き換える）。 -/
def cassign (x : String) (v : Value) : RubyM Value := fun _ st => cassignO st x v

/-- `proc { |ps| body }`（`lam` なら lambda）。本体は意味論の AST のままヒープに置き、呼ぶとき（`call`）に翻訳する。 -/
def procM (lam : Bool) (ps cs : List String) (body : Expr) : RubyM Value := fun _ st => procLitO lam ps cs body st

/-- トップレベルのメソッドに Proc を `&` で渡す呼び出し `f(vs, &pv)`。 -/
def callProcM (call : Callee) (f : String) (vs : List Value) (pv : Value) (lit : Bool := false) : RubyM Value :=
  fun c st => homeO lit pv st (call (procArgName f) (pv :: vs) c st)

/-- レシーバつきの、Proc を `&` で渡す呼び出し `v.f(vs, &pv)`。 -/
def sendProcM (call : Callee) (v : Value) (f : String) (vs : List Value) (pv : Value) (lit : Bool := false) : RubyM Value :=
  fun c st => homeO lit pv st (procDispatchO (fun g ws s => call g ws c s) v f vs pv st)

/-! ## `&&`・`||`・`!`・`case/when`（段階10。docs/decisions/2026-12-01-logic-case.md） -/

/-- `a && b`: a が truthy なら b の値、そうでなければ a の値（b は実行しない）。 -/
def andM (a b : RubyM Value) : RubyM Value := do
  let v ← a
  if v.truthy then b else pure v

/-- `a || b`: a が truthy なら a の値（b は実行しない）、そうでなければ b の値。 -/
def orM (a b : RubyM Value) : RubyM Value := do
  let v ← a
  if v.truthy then pure v else b

/-- `!v`: truthy なら false、そうでなければ true。 -/
def notM (v : Value) : RubyM Value := pure (.bool !v.truthy)

/-- 本体の並びの i 番目（なければ nil）。 -/
def pickM : List (RubyM Value) → Nat → RubyM Value
  | [], _ => pure .nil
  | b :: _, 0 => b
  | _ :: bs, i + 1 => pickM bs i

/-- `case v when ... end`: 上の when から順にパターンを `pat === v` で調べ（`caseSelect`）、最初に合った when の本体を実行する。
`bodies` は when ごとの本体のあとに else の本体を足した並び。 -/
def caseM (v : Value) (arms : List (List CasePat)) (bodies : List (RubyM Value)) : RubyM Value := fun c st =>
  caseO (caseSelect c.mode v arms) (fun i s => pickM bodies i c s) st

/-! ## raise・rescue・ensure（段階39） -/

/-- `begin body rescue ... end`（段階39）。`handlers` は節ごとの本体。 -/
def rescueM (body : RubyM Value) (arms : List RescueArm) (handlers : List (RubyM Value)) : RubyM Value := fun c st =>
  rescueO c.mode arms (body c st) (fun i s => pickM handlers i c s)

/-- `begin body ensure e end`（段階39）。 -/
def ensureM (body e : RubyM Value) : RubyM Value := fun c st => ensureO (body c st) (fun s => e c s)

/-! ## rescue の else と retry（段階41。docs/decisions/2026-12-02-struct-retry.md） -/

/-- `begin body rescue ... else els end`（`retry` を含む形）の繰り返し。節の本体が `retry` で終わるたびに本体からやり直し、
`i` 回まで（while と同じく、繰り返しの上限は文脈の fuel）。`hasElse` でなければ本体の値で終わる（`els` は使わない）。 -/
def rescueLoop (body : RubyM Value) (arms : List RescueArm) (handlers : List (RubyM Value)) (els : RubyM Value)
    (hasElse : Bool) (c : Ctx) : Nat → St → Outcome Value
  | 0, st => (.error .outOfFuel, st)
  | i + 1, st =>
    rescueExO c.mode arms (body c st) (fun j s => pickM handlers j c s)
      (fun v s => if hasElse then els c s else (.ok v, s)) (fun s => rescueLoop body arms handlers els hasElse c i s)

/-- `begin body rescue ... else els end`・`retry` を含む `begin ... rescue ... end`（段階41）。 -/
def rescueExM (body : RubyM Value) (arms : List RescueArm) (handlers : List (RubyM Value)) (els : RubyM Value)
    (hasElse : Bool) : RubyM Value := fun c st => rescueLoop body arms handlers els hasElse c c.fuel st

/-- `retry`（段階41）。 -/
def retryM : RubyM Value := fun _ st => (.error .retry, st)

/-! ## 翻訳: Ruby の AST → RubyM の Lean のコード -/

mutual
/-- **翻訳**。`Expr` についての構造的な再帰で、評価の順番（左から右）は評価器と同じ。 -/
def denote (call : Callee) : Expr → RubyM Value
  | .int n => lit n
  | .bool b => pure (.bool b)
  | .nil => pure .nil
  | .var x => var x
  | .assign x e => do assign x (← denote call e)
  | .neg e => do neg (← denote call e)
  | .binop op a b => do binop op (← denote call a) (← denote call b)
  | .opCall op a b => do binopM call op (← denote call a) (← denote call b)
  | .ite c t e => do if (← denote call c).truthy then denote call t else denote call e
  | .seq a b => do let _ ← denote call a; denote call b
  | .call f args => do call f (← denoteArgs call args)
  | .puts args => do puts (← denoteArgs call args)
  | .pOut args => do pM (← denoteArgs call args)
  | .printOut args => do printM (← denoteArgs call args)
  | .whileLoop c b => whileM (denote call c) (denote call b)
  | .doWhile b c => doWhileM (denote call b) (denote call c)
  | .str s => strLit s
  | .interp parts => do interp (← denoteArgs call parts)
  | .send r f args => do dispatch call (← denote call r) f (← denoteArgs call args)
  | .self => selfVal
  | .ivar x => ivar x
  | .ivarSet x e => do ivarSet x (← denote call e)
  | .new cls args => do newObj call cls (← denoteArgs call args)
  | .arr es => do arrLit (← denoteArgs call es)
  | .hash es => do hashLit (← denoteArgs call es)
  | .sendBlock r f args ps ls body => do
    sendBlock call (← denote call r) f (← denoteArgs call args) (blockM ps ls (denote call body))
  | .yield args => do yieldM (← denoteArgs call args)
  | .float m e => floatLitM m e
  | .blockGiven => blockGivenM
  | .next e => do nextM (← denote call e)
  | .brk e => do breakM (← denote call e)
  | .ret e => do returnM (← denote call e)
  | .callBlock f args ps ls body => do
    callBlockM call f (← denoteArgs call args) (blockM ps ls (denote call body))
  | .cvar x => cvar x
  | .cassign x e => do cassign x (← denote call e)
  | .procLit lam ps cs body => procM lam ps cs body
  | .callProc f args pe => do callProcM call f (← denoteArgs call args) (← denote call pe) pe.isBlockLit
  | .sendProc r f args pe => do sendProcM call (← denote call r) f (← denoteArgs call args) (← denote call pe) pe.isBlockLit
  | .andOp a b => andM (denote call a) (denote call b)
  | .orOp a b => orM (denote call a) (denote call b)
  | .notOp e => do notM (← denote call e)
  | .caseWhen sub arms bodies => do caseM (← denote call sub) arms (denoteList call bodies)
  | .range lo hi x => do rangeM x (← denote call lo) (← denote call hi)
  | .sym s => symLit s
  | .const x => constM x
  | .constSet x e => do constSetM x (← denote call e)
  | .masgn ts rhs => do masgnM ts (← denoteArgs call rhs)
  | .isA e cls => do isAM cls (← denote call e)
  | .raiseC cls e => do raiseCM cls (← denote call e)
  | .raiseV e => do raiseVM (← denote call e)
  | .rescue b arms hs => rescueM (denote call b) arms (denoteList call hs)
  | .ensure b e => ensureM (denote call b) (denote call e)
  | .rescueEx b arms hs e he => rescueExM (denote call b) arms (denoteList call hs) (denote call e) he
  | .retry => retryM

/-- 引数を左から順に翻訳する。 -/
def denoteArgs (call : Callee) : List Expr → RubyM (List Value)
  | [] => pure []
  | a :: as => do
    let v ← denote call a
    let vs ← denoteArgs call as
    pure (v :: vs)

/-- `case/when` の本体の並びを翻訳する（実行はしない。段階10）。 -/
def denoteList (call : Callee) : List Expr → List (RubyM Value)
  | [] => []
  | b :: bs => denote call b :: denoteList call bs
end

-- 生成した読める Lean のコードと翻訳の一致（`FromRuby/*.lean` の `Code.«m_eq»`）を示すときに展開するもの（`SimpAttr.lean`）
attribute [denote_unfold] denote denoteArgs denoteList bind_assoc pure_bind RubyM.ite_bind

/-- メソッド表 `ms` の中のメソッドを呼ぶ（`invokeO` は `Eval.lean`）。 -/
def invoke (ms : Methods) (body : MethodDef → RubyM Value) (f : String) (vs : List Value) : RubyM Value :=
  fun c st => invokeO c.mode ms (fun m => body m c) f vs st

/-- メソッド表 `ms` の呼び出し先。深さ `k` を超えて呼び出したら fuel 切れ。 -/
def table (ms : Methods) : Nat → Callee
  | 0 => fun _ _ => RubyM.throw .outOfFuel
  | k + 1 => invoke ms (fun m => denote (table ms k) m.body)

/-! ## プログラム全体 -/

/-- トップレベルの文を順に実行する（`runTop` と同じく、`def` はその時点でメソッド表の先頭に入る）。 -/
def denoteTop (k : Nat) : Methods → Program → RubyM Unit
  | _, [] => pure ()
  | ms, .defn m :: rest => fun c st =>
    if topDefOk m then denoteTop k (m :: ms) rest c st else (.error (topDefError m), st)
  | ms, .classDef cd :: rest => fun c st =>
    -- 段階40: 継承したクラスの印をヒープに置く（`ClassDef.register`）
    if cd.ok ms then denoteTop k (cd.methodsIn ms ++ ms) rest c (cd.register st) else (.error classDefError, st)
  | ms, .expr e :: rest => do let _ ← denote (table ms k) e; denoteTop k ms rest

/-- プログラム全体を翻訳した Lean のコードで実行した結果（`runProgram` と同じ形。`k` は呼び出しの深さと while の上限）。 -/
def runDenote (mode : IntMode) (k : Nat) (p : Program) : RunResult :=
  (match denoteTop k [] p { mode, fuel := k } { env := [], out := [] } with
   | (.ok (), st) => { stdout := st.stdout, error := none }
   | (.error e, st) => { stdout := st.stdout, error := some e } : RunResult).adjust mode p

end SpinelSem
