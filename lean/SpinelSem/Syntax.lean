namespace SpinelSem

/-!
# Spinel サブセットの AST

最小の関数型サブセット（docs/decisions/2026-11-29-minimal-subset.md）:
Integer・true/false・nil・ローカル変数・if・メソッド定義と再帰呼び出し・`puts`。
（docs/decisions/2026-11-30-while.md）で `while` を足した。
（docs/decisions/2026-11-30-string.md）で不変な String（リテラル・式展開・組み込みメソッドの呼び出し）を足した。
（docs/decisions/2026-11-30-value-object.md）で値オブジェクト（class、initialize、インスタンス変数、attr_reader、
インスタンスメソッド、self）を足した。
（docs/decisions/2026-11-30-heap-array-block.md）で、ヒープに置くオブジェクト（attr_accessor / attr_writer、
initialize の外でのインスタンス変数の代入）、Array（リテラルと組み込みのメソッド）、外に出ないブロック（`each`・`map`・`times`）を足した。
（docs/decisions/2026-11-30-yield.md）で、ユーザー定義のメソッドにブロックを渡すことと `yield` を足した。
（docs/decisions/2026-11-30-float.md）で Float のリテラルを足した（演算は既存の `binop`・`neg`・`send`）。
（docs/decisions/2026-11-30-block-control.md）で `block_given?`・`next`・`break`・トップレベルのメソッドへのブロックを足した。
（docs/decisions/2026-11-30-proc.md）で Proc（`proc`・`lambda`・`Proc.new`・`->`、`&blk`、`call`）と、
Proc にとらえられる変数（ヒープのセルに置くローカル変数）を足した。
（docs/decisions/2026-12-01-logic-case.md）で `&&`・`||`・`!`（短絡評価と truthy の判定）と、
リテラルを並べた `case/when` を足した（複合代入 `x += e` などは `harness/ast.rb` が `x = x + e` の形にして読む）。
（docs/decisions/2026-12-01-range-until.md）で Integer の Range（`a..b`・`a...b`）と `case` の範囲のパターンを足した
（`until` は `harness/ast.rb` が `while !c` の形にして読む）。
（docs/decisions/2026-12-01-return.md）でメソッドからの `return` を足した。
（docs/decisions/2026-12-02-symbol-const-masgn.md）で Symbol・定数・多重代入を足した。
（docs/decisions/2026-12-02-raise-rescue-defaults.md）で既定引数・`is_a?`・`raise`・`rescue`・`ensure` を足した。

Ruby の演算子はすべてメソッド呼び出しだが、このサブセットでは組み込みの二項演算として扱う
（ユーザーが Integer#+ などを再定義することはサブセットに含めない）。
-/

/-- 組み込みの二項演算。Ruby のメソッド名と1対1に対応する。 -/
inductive BinOp where
  | add | sub | mul | div | mod
  | lt | le | gt | ge | eq | ne
  deriving Repr, DecidableEq, Inhabited

/-- Ruby 上のメソッド名（例外メッセージと Prism からの変換に使う）。 -/
def BinOp.name : BinOp → String
  | .add => "+" | .sub => "-" | .mul => "*" | .div => "/" | .mod => "%"
  | .lt => "<" | .le => "<=" | .gt => ">" | .ge => ">=" | .eq => "==" | .ne => "!="

def BinOp.ofName? : String → Option BinOp
  | "+" => some .add | "-" => some .sub | "*" => some .mul | "/" => some .div
  | "%" => some .mod | "<" => some .lt | "<=" => some .le | ">" => some .gt
  | ">=" => some .ge | "==" => some .eq | "!=" => some .ne
  | _ => none

/-- `when` の Float の範囲の端のリテラル（docs/decisions/2026-12-05-float-range.md）: Integer か、Float（負か、仮数 `m`、
指数 `e`。値は `±m × 10^e` を倍精度に丸めたもの。`Expr.float` と同じ読み方）。 -/
inductive RangeLit where
  | int : Int → RangeLit
  | float : Bool → Nat → Int → RangeLit
  /-- 書かれていない端（`when 80..`・`when ..59`。値は nil） -/
  | nil : RangeLit
  /-- String のリテラル（`when "a".."m"`。docs/decisions/2026-12-06-string-range.md） -/
  | str : String → RangeLit
  deriving Repr, DecidableEq, Inhabited

/-- `case/when` の `when` に書けるパターン。リテラルだけで、`pat === v` は `pat == v` と同じ
（Integer#=== と String#=== は == の別名）。 -/
inductive CasePat where
  | int : Int → CasePat
  | str : String → CasePat
  /-- Integer のリテラルを両端にした範囲 `lo..hi`（`excl = true` なら `lo...hi`）。`pat === v` は `Range#===`（`cover?`）。 -/
  | range : Int → Int → Bool → CasePat
  /-- Symbol のリテラル `:a`。`Symbol#===` は `==` と同じ -/
  | sym : String → CasePat
  /-- 端の一方か両方が Float のリテラルの範囲 `0.0...0.5`・`1..2.5`。`pat === v` は Float の Range の `===`（`cover?`） -/
  | frange : RangeLit → RangeLit → Bool → CasePat
  deriving Repr, DecidableEq, Inhabited

/-- 多重代入 `a, @b = ...` の左辺の1つ（docs/decisions/2026-12-02-symbol-const-masgn.md）。
ローカル変数（Proc にとらえられる変数は `cvar`）とインスタンス変数だけ。 -/
inductive MTarget where
  | var : String → MTarget
  | cvar : String → MTarget
  | ivar : String → MTarget
  deriving Repr, DecidableEq, Inhabited

/-- `rescue` の節の1つ（docs/decisions/2026-12-02-raise-rescue-defaults.md）。`classes` は捕まえる例外のクラス名
（組み込みの例外クラスだけ。空なら `StandardError`）、`var` は `=> e` の左辺（なければ none）。 -/
structure RescueArm where
  classes : List String
  var : Option MTarget
  deriving Repr, DecidableEq, Inhabited

/-- 式。Ruby では文も式なので、`seq` で並べる。 -/
inductive Expr where
  | int : Int → Expr
  | bool : Bool → Expr
  | nil : Expr
  /-- ローカル変数の参照（Prism の LocalVariableReadNode） -/
  | var : String → Expr
  /-- ローカル変数への代入 `x = e`。値は e の値 -/
  | assign : String → Expr → Expr
  /-- 単項マイナス `-e`（Integer#-@） -/
  | neg : Expr → Expr
  | binop : BinOp → Expr → Expr → Expr
  /-- `if c then t else e end`。else なしは `e = nil` -/
  | ite : Expr → Expr → Expr → Expr
  /-- `e1; e2`。値は e2 の値 -/
  | seq : Expr → Expr → Expr
  /-- レシーバなしのメソッド呼び出し `f(a, ...)` -/
  | call : String → List Expr → Expr
  /-- `puts(a, ...)`。値は nil -/
  | puts : List Expr → Expr
  /-- `while c do body end`。値は nil（docs/decisions/2026-11-30-while.md） -/
  | whileLoop : Expr → Expr → Expr
  /-- `begin body end while c`（本体を先に1回実行してから条件を見る）。`begin body end until c` は条件を `!c` にする。
  値は nil（`break v` で抜けたら v）。（docs/decisions/2026-12-01-do-while-round15.md） -/
  | doWhile : Expr → Expr → Expr
  /-- 文字列リテラル（式展開なし。Prism の StringNode）。 -/
  | str : String → Expr
  /-- 式展開つきの文字列 `"a#{e}b"`（Prism の InterpolatedStringNode）。部分を左から評価し、`to_s` をつなぐ。
  リテラルの部分は `.str` になる。 -/
  | interp : List Expr → Expr
  /-- レシーバつきの組み込みメソッドの呼び出し `recv.name(args)`（`length`、`[]`、`to_s`、`to_i`）。
  レシーバ、引数の順に左から評価する -/
  | send : Expr → String → List Expr → Expr
  /-- `self`（インスタンスメソッドの中だけ。initialize の中では意味論の対象外）。 -/
  | self : Expr
  /-- インスタンス変数の参照 `@x`（名前は `@` を含む）。代入されていなければ nil。 -/
  | ivar : String → Expr
  /-- インスタンス変数への代入 `@x = e`。initialize の中だけ（それ以外では意味論の対象外）。値は e の値。 -/
  | ivarSet : String → Expr → Expr
  /-- `C.new(a, ...)`。引数を左から評価し、`C#initialize` を呼ぶ。 -/
  | new : String → List Expr → Expr
  /-- 配列リテラル `[a, ...]`。要素を左から評価し、新しい配列をヒープに置く。 -/
  | arr : List Expr → Expr
  /-- ブロックつきの組み込みメソッドの呼び出し `recv.name(args) { |ps| body }`（`each`・`map`・`times`）。
  `ps` はブロックの引数、`ls` はブロックの中だけのローカル変数（Prism の BlockNode の locals。引数を含む）。
  ブロックは呼び出しの外に出ない（Proc にならない） -/
  | sendBlock : Expr → String → List Expr → List String → List String → Expr → Expr
  /-- `yield(a, ...)`: いまのメソッドに渡されたブロックを呼ぶ。ブロックがなければ LocalJumpError。
  （docs/decisions/2026-11-30-yield.md）。ユーザー定義のクラスのメソッドには、`sendBlock` でブロックを渡せる -/
  | yield : List Expr → Expr
  /-- Float のリテラル `m × 10^e`（`1.5` は `.float 15 (-1)`、`2e3` は `.float 2 3`）。ソースの10進表記をそのまま持ち、
  評価器が正しく丸めて倍精度にする（`floatLit`）。負のリテラル `-1.5` は `.neg (.float 15 (-1))`。
  （docs/decisions/2026-11-30-float.md） -/
  | float : Nat → Int → Expr
  /-- `block_given?`: いまのメソッドにブロックが渡されたか。（docs/decisions/2026-11-30-block-control.md） -/
  | blockGiven : Expr
  /-- `next e`（`next` だけなら `e = nil`）: いちばん内側のブロックの本体を値 e で終える。while の中なら次の繰り返しへ。 -/
  | next : Expr → Expr
  /-- `break e`（`break` だけなら `e = nil`）: いちばん内側のブロックを渡した呼び出しを値 e で終える。while の中なら
  while を値 e で終える。 -/
  | brk : Expr → Expr
  /-- レシーバなしの、トップレベルのメソッドへのブロックつきの呼び出し `f(args) { |ps| body }`。
  （`ps`・`ls` は `sendBlock` と同じ） -/
  | callBlock : String → List Expr → List String → List String → Expr → Expr
  /-- Proc にとらえられるローカル変数の参照（docs/decisions/2026-11-30-proc.md）。変数の値がセル（ヒープの箱）なら
  その中身を読む。`harness/ast.rb` は、どれかの Proc の本体から参照される変数を、その変数のスコープの中ではすべてこの形で読む -/
  | cvar : String → Expr
  /-- Proc にとらえられるローカル変数への代入 `x = e`。変数がセルなら中身を書き換え、そうでなければ `assign` と同じ -/
  | cassign : String → Expr → Expr
  /-- Proc を作る `proc { |ps| body }`（`lam = true` なら `lambda { |ps| body }` か `->(ps) { body }`）。
  `cs` は本体が参照する外側の変数（とらえる変数）。作る時点でそれらをセルにし、セルへの参照を Proc の環境に入れる -/
  | procLit : Bool → List String → List String → Expr → Expr
  /-- トップレベルのメソッドへの、Proc をブロックとして渡す呼び出し `f(args, &pe)`。ブロックを書いた `f(args) { ... }` で、
  `f` が `&blk` を受け取るメソッドなら、`pe` はそのブロックの `procLit`。 -/
  | callProc : String → List Expr → Expr → Expr
  /-- レシーバつきの、Proc をブロックとして渡す呼び出し `recv.f(args, &pe)`。 -/
  | sendProc : Expr → String → List Expr → Expr → Expr
  /-- `a && b`（`a and b`）: a を評価し、truthy なら b の値、そうでなければ a の値（b は評価しない）。
  （docs/decisions/2026-12-01-logic-case.md） -/
  | andOp : Expr → Expr → Expr
  /-- `a || b`（`a or b`）: a を評価し、truthy なら a の値（b は評価しない）、そうでなければ b の値。 -/
  | orOp : Expr → Expr → Expr
  /-- `!e`（`not e`）: e が truthy なら false、そうでなければ true（BasicObject#!。spinelean の Ruby では再定義できない）。 -/
  | notOp : Expr → Expr
  /-- `case s when p, ... then b ... else e end`。`arms` は when ごとのパターンの並び、`bodies` は
  when ごとの本体のあとに else の本体を1つ足した並び（else がなければ nil）。s を1回だけ評価し、
  上の when から順にパターンを `pat === v` で調べ、最初に合った when の本体を評価する。どれも合わなければ else の本体 -/
  | caseWhen : Expr → List (List CasePat) → List Expr → Expr
  /-- 範囲 `lo..hi`（`excl = true` なら `lo...hi`）。lo、hi の順に評価する。両端が Integer の Range だけを扱う。
  （docs/decisions/2026-12-01-range-until.md） -/
  | range : Expr → Expr → Bool → Expr
  /-- `return e`（`return` だけなら `e = nil`）: いまのメソッドを値 e で終える。（docs/decisions/2026-12-01-return.md）。
  `yield` で呼ばれるブロックと proc の本体の中では意味論の対象外、lambda の本体の中では lambda の値になる -/
  | ret : Expr → Expr
  /-- Hash を作る式（docs/decisions/2026-12-01-hash.md）。並びは `d :: k₁ :: v₁ :: k₂ :: v₂ :: ...` で、`d` は既定値。
  `{k₁ => v₁, ...}` は `d = nil`、`Hash.new` は `[nil]`、`Hash.new(d)` は `[d]`。左から評価し、新しい Hash をヒープに置く。
  キーは Integer と String だけを扱う -/
  | hash : List Expr → Expr
  /-- `p(a, ...)`（docs/decisions/2026-12-01-p.md）。引数を左から評価し、それぞれの `inspect` を1行ずつ出す。
  値は、引数なしなら nil、1つならその値（同じ参照）、2つ以上なら引数を並べた新しい配列。
  名前を `p` にしないのは、パターンの変数 `p` と取り違えないため -/
  | pOut : List Expr → Expr
  /-- Symbol のリテラル `:name`（docs/decisions/2026-12-02-symbol-const-masgn.md）。`harness/ast.rb` は
  識別子の形の名前（`:a`・`:a?`・`:a!`・`:a=`）だけを読む -/
  | sym : String → Expr
  /-- 定数の参照 `X`。トップレベルの定数だけ。まだ代入されていなければ NameError -/
  | const : String → Expr
  /-- 定数への代入 `X = e`。メソッドの本体の外（Ruby はメソッドの中の定数の代入を構文エラーにする）。
  値は e の値。代入ずみの定数にもう一度代入するのは意味論の対象外（CRuby は警告して書き換える） -/
  | constSet : String → Expr → Expr
  /-- 多重代入 `t₁, t₂, ... = e₁, e₂, ...`。右辺を左から評価してから、左辺に左から代入する。
  右辺が1つなら、その値が配列なら要素を、そうでなければその値1つを並べたものを分ける（`to_ary`。spinelean の Ruby のクラスは
  `to_ary` を定義できない）。左辺が余れば nil、右辺が余れば捨てる。
  Ruby では多重代入の値は右辺（2つ以上なら新しい配列）だが、ここでは値を nil にし、`harness/ast.rb` は値を使わない位置
  （文の並びの最後でない文・トップレベルの文・while の本体など）にだけこの形を作る -/
  | masgn : List MTarget → List Expr → Expr
  /-- `e.is_a?(C)`（`kind_of?` も同じ）。`C` は組み込みのクラスかモジュールの名前か、プログラムで定義したクラスの名前
  （`harness/ast.rb` が、`class C` の文より後の文の中にだけこの形を作る） -/
  | isA : Expr → String → Expr
  /-- `raise C, msg`（`raise C` は `msg` を `"C"` にし、`raise C.new(msg)` も同じ形）。`C` は組み込みの例外クラスの名前。
  `msg` を評価し、String なら例外 `C`（メッセージ `msg`）を起こす -/
  | raiseC : String → Expr → Expr
  /-- `raise v`。v が String なら RuntimeError（メッセージ v）、`rescue => e` で受けた例外ならその例外を起こし直す。
  ほかの値なら TypeError（`exception class/object expected`） -/
  | raiseV : Expr → Expr
  /-- `begin body rescue ... end`。`arms` は節ごとの捕まえるクラスと変数、`handlers` は節ごとの本体（同じ長さ）。
  本体が例外で止まったら、上の節から順に例外のクラスが合うか調べ、最初に合った節の変数に例外を入れて本体を評価する。
  `x rescue y`（`StandardError` を捕まえる）と、メソッドの本体とブロックに書いた `rescue` も同じ形 -/
  | rescue : Expr → List RescueArm → List Expr → Expr
  /-- `begin body ensure e end`。本体を評価し、どう終わっても（例外・`break`・`next`・`return` でも）`e` を評価する。
  `e` が正常に終われば本体の結果、`e` が止まればその失敗 -/
  | ensure : Expr → Expr → Expr
  /-- `begin body rescue ... else els end` と、節の本体に `retry` を書いた `begin ... rescue ... end`（
  docs/decisions/2026-12-02-struct-retry.md）。`arms`・`handlers` は `rescue` と同じ。`hasElse` なら、本体が正常に終わったときに
  `els` を評価してその値にする（`els` の例外はこの節では捕まえない）。`hasElse` でなければ本体の値で、`els` は使わない（nil を置く）。
  節の本体が `retry` で終わったら、本体からやり直す（fuel を1つ使う）。`else` も `retry` もない `begin` は `rescue` の形のまま -/
  | rescueEx : Expr → List RescueArm → List Expr → Expr → Bool → Expr
  /-- `retry`: いちばん内側の `rescue` の節を囲む `begin`（`rescueEx`）を、本体からやり直す。
  `harness/ast.rb` は `rescue` の節の中（ブロック・proc・メソッドの定義の中を除く）にだけこの形を作る -/
  | retry : Expr
  /-- 比較の演算子 `a < b`・`a <= b`・`a > b`・`a >= b`・`a == b`・`a != b` を、Ruby と同じく左辺のメソッドの呼び出しとして
  評価する形（docs/decisions/2026-12-02-module-comparable.md）。左辺が Comparable を include したクラスのオブジェクトなら
  そのクラスの `C#<` などを呼び、ほかは `binop` と同じ（`binopD`）。`harness/ast.rb` は、Comparable を include するクラスがある
  プログラムの比較の演算子をすべてこの形に読む（ないプログラムでは `binop` と同じ値になる） -/
  | opCall : BinOp → Expr → Expr → Expr
  /-- `print(a, ...)`（docs/decisions/2026-12-03-format-print.md）。引数を左から評価し、それぞれの `to_s` を
  改行なしで続けて出す。値は nil。`printf(fmt, ...)` は `print(format(fmt, ...))` と読む -/
  | printOut : List Expr → Expr
  deriving Repr, Inhabited

/-- トップレベルで定義するメソッド。 -/
structure MethodDef where
  name : String
  params : List String
  body : Expr
  /-- `&blk` の引数の名前（docs/decisions/2026-11-30-proc.md）。`f(args, &p)` の形で呼ぶと Proc `p` が、
  ふつうに呼ぶと nil（未代入の変数）が入る -/
  blockParam : Option String := none
  /-- 既定引数の式（docs/decisions/2026-12-02-raise-rescue-defaults.md）。`params` の後ろから `defaults.length` 個の引数は
  省略でき、省略した引数には、本体の前で左から順に既定値の式を評価して代入する（前の引数を参照できる） -/
  defaults : List Expr := []
  /-- 引数の数が合わないときの ArgumentError のメッセージ（Struct の new の `struct size differs`）。
  なければ `wrong number of arguments (...)` -/
  arityMsg : Option String := none
  /-- 可変長引数 `*r` の名前（docs/decisions/2026-12-16-rest-setter.md）。`params` の後ろに置き、`params` に入りきらない引数を
  新しい配列にまとめて入れる -/
  rest : Option String := none
  deriving Repr, Inhabited

/-- クラスの本体に書けるもの。 -/
inductive ClassMember where
  /-- `attr_reader :x`（`@x` を返すメソッド `x`） -/
  | reader : String → ClassMember
  /-- インスタンスメソッドの定義（`initialize` を含む） -/
  | defn : MethodDef → ClassMember
  /-- `attr_writer :x`（`@x` に代入するメソッド `x=`）。`attr_accessor :x` は reader と writer の2つになる。 -/
  | writer : String → ClassMember
  deriving Repr, Inhabited

/-- `class C ... end`（モジュールとユーザー定義のクラスの再オープンはない）。
組み込みのクラス（Integer・Float・String）を開く形と、継承 `class C < P`（`parent`）を足した
（docs/decisions/2026-12-02-open-class-inherit.md）。 -/
structure ClassDef where
  name : String
  members : List ClassMember
  /-- 継承するクラス（`class C < P` の P）。ファイルで前に定義したクラスか、例外クラス -/
  parent : Option String := none
  /-- `C = Struct.new(:a, :b) do ... end` と `class C < Struct.new(:a, :b) ... end` のメンバーの名前（
  docs/decisions/2026-12-02-struct-retry.md）。`members` は `def` で足すメソッド -/
  struct : Option (List String) := none
  /-- `C = Data.define(:a, :b) do ... end` と `class C < Data.define(:a, :b)`（docs/decisions/2026-12-02-data-module.md）。
  `struct` にメンバーの名前を置き、これを true にする -/
  data : Bool := false
  /-- `module M ... end`。インスタンスメソッドの `def` だけを持ち、インスタンスを作らない -/
  isModule : Bool := false
  /-- 本体に書いた `include M`。書いた順 -/
  includes : List String := []
  /-- モジュールの関数 `def self.f`（docs/decisions/2026-12-02-module-comparable.md）。`isModule` のときだけ。
  メソッド表に `M.f` の名前で入り、`M.f(args)` はレシーバなしの呼び出し `call "M.f" args` と同じ -/
  smethods : List MethodDef := []
  /-- 前に定義したクラスの本体の続きか（docs/decisions/2026-12-23-class-hooks.md）。クラスの本体の途中で動くフック（`inherited`・
  `included`・`method_added` など）と文は、その時点までの定義だけを見る。`harness/ast.rb` は本体をそこで区切り、`members`・`includes`・
  `smethods` にはじめから続きまでの全部を書いた定義を、区切りごとに並べる -/
  again : Bool := false
  deriving Repr, Inhabited

/-- トップレベルの文。Ruby と同じく、`def` は実行された時点でメソッド表に入る。 -/
inductive TopStmt where
  | defn : MethodDef → TopStmt
  | expr : Expr → TopStmt
  /-- `class C ... end`。実行された時点で、インスタンスメソッドが `C#m` という名前でメソッド表に入る。 -/
  | classDef : ClassDef → TopStmt
  deriving Repr, Inhabited

abbrev Program := List TopStmt

end SpinelSem
