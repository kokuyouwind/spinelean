# 段階43: モジュールの関数・M::K・include Comparable・組み込みの `<=>`（2026-12-02）

docs/roadmap.md の L1 の続き。段階42 で残したモジュールの関数 `def self.f`・定数 `M::K` と、組み込みのモジュール `Comparable` の include を
意味論と BalasRuby に足した。範囲は決定カードでユーザーが選んだ「module 関数と Comparable」（Enumerable の include は次の段階）。
その後ユーザーから「実装範囲はおすすめで進めてよい」と言われたので、組み込みの `<=>` もこの段階で入れた。

`Correct.lean` の主張の文面と凍結した主張（`DenoteCorrect`・`RunDenoteCorrect` など）は変えていない。証明は、評価器の新しい場合
（`Expr.opCall`）と `primSendO` の `<=>` の分岐を足したところだけ直した。凍結していない補題の前提を次のとおり足した（どれも既定の引数で
自動で示すので、使う側は書き換えていない。`EnumStats` の1か所だけ `hf` を明示した）:

- `isAVH_reserved` の既定の引数に「Comparable でない」（`is_a?(Comparable)` はヒープの印を見るため）
- `dispatch_int_open`・`dispatch_bool`・`dispatch_nil`・`dispatch_range` などに「メソッド名が `<=>` でない」（`hf`）

CRuby 4.0.4 と Spinel（固定したタグ）で、出力・例外クラス・メッセージが一致することを先に確かめた（`tests/programs/module_comparable.rb`・
`comparable_calls.rb`・`money_clamp.rb`）。食い違った2件は Spinel のバグとして reports/ に下書きした（下記）。

## モジュールの関数と M::K

### 何をしたか

- `Syntax.lean`: `ClassDef.smethods : List MethodDef`（モジュールの `def self.f`）
- `Eval.lean`: モジュールの定義は、`smethods` を `M.f` の名前でメソッド表に入れる（`methodsIn`）。`M.f(...)` は `Expr.call "M.f"` で呼ぶ
  （レシーバのない呼び出しと同じ道。`self` はない）。定義の前に呼ぶと `missingMethod` が意味論の対象外にする。
  `ClassDef.ok`: モジュールでないクラスは `smethods` を持たない。モジュールの関数は `MethodDef.moduleFnOk`（`&blk` を使わない）
- `harness/ast.rb`:
  - モジュールの本体の `def self.f` を `smethods` に読む。本体の中でレシーバなしに呼ぶ名前と `self.g` は、同じモジュールの関数なら `call "M.g"`
  - `M.f(args)`（M は前に定義したモジュール）を `call "M.f"` に読む
  - モジュールの本体の定数の代入 `K = e` は、モジュールの定義の直後の文 `const_set "M::K"` に読む（モジュールの定義は副作用がないので、
    本体の順に代入するのと同じ）。モジュールの中の `K` と、外の `M::K` は `const "M::K"`
  - 断るもの: モジュールの関数の中のインスタンス変数、`def self.new`・`self.initialize`、同じ名前の関数・定数の2回目の定義、
    モジュールの外の `self.f` 以外のレシーバつきの `def`、モジュールで代入していない `M::K`
- `harness/locate.rb`: モジュールの関数の持ち主を `M.f` と表示する

### 決めたこと

- **モジュールの関数はメソッド表の `M.f` で引く**。名前に `.` を含むので、Ruby の識別子やインスタンスメソッドの `C#m` と重ならない
- **定数の代入はモジュールの定義の直後の文に出す**（信頼する基盤の ast.rb がする並べ替え。docs/trust-boundary.md）。モジュールの本体の
  `def` は評価で何も起こさないので、Ruby の本体の順に評価したときと結果は同じ

## include Comparable

### 何をしたか

- `Syntax.lean`: `Expr.opCall op a b`（比べる演算子を、左がユーザーのクラスのオブジェクトならそのメソッドに送る二項演算）
- `Eval.lean`:
  - `binopD`: 左が Comparable を include したクラスのオブジェクト（ヒープの印 `HeapObj.incl` で見る。`cmpClassH`）で、演算子が
    `<`・`<=`・`>`・`>=`・`==` なら `C#<op>` を呼ぶ。同じオブジェクトどうしの `==` は true（CRuby の `cmp_equal` の先頭と同じ）。
    左が Integer・Float で右が Comparable のオブジェクトの `==` は、CRuby の `num_equal` と同じく `右 == 左` を呼ぶ。ほかは `binopO`
  - `comparableMethods C`: `include Comparable` を書いたクラス C に、CRuby の compar.c と同じ手順の `C#<`・`<=`・`>`・`>=`・`==`・`!=`・
    `between?`・`clamp` を、意味論の式（`Expr`）の本体で写す。`<=>` が nil なら ArgumentError「comparison of X with Y failed」（Y は fixnum の範囲の
    Integer・Symbol・nil・true・false・Float なら inspect、ほかはクラスの名前。`rb_cmperr`）、Integer でなければ `> 0`・`< 0` で符号にする（`rb_cmpint`）
  - Comparable を include したクラスのオブジェクトはヒープに置く（`ClassDef.onHeap`）。`==` の「同じオブジェクト」を正しく見るため
  - `ClassDef.comparableOk`: Comparable を include するのは、親クラスがなく、Struct・Data でなく、`<=>` を自分か include したモジュールで定義した
    クラスだけ。そのクラスを継承しない（印 `cmpMarker`）
- `harness/ast.rb`: `include Comparable` を書いたクラスがあるプログラムでは、比べる演算子を `op_call` に読む（ないプログラムは今までどおり
  `binop`）。`def <=>` をクラスの本体で書ける。`between?`・`clamp` を Comparable のメソッドとして呼べる
- 定理（`ComparableLemmas.lean`）: `clamp_call`・`between_call`。`C#<=>` が整数を返し状態を変えないなら、`clamp`・`between?` は
  その符号で決まる値を返す。`Specs/MoneyClamp.lean` で、`Money`（金額 `@cents` を Integer の `<=>` で比べる）に当てはめた

### 決めたこと

- **`binop` を直さず、新しい `Expr.opCall` を足した**。`binop` の評価を変えると、凍結した生成の定理と、実証「Integer#times の裏づけ」の
  `tame`（ブロックの本体がメソッドを呼ばないこと）の証明が崩れる。`tame` の前提を変えると定理を弱めることになるので、比べる演算子が
  ユーザーのメソッドを呼びうるプログラムだけ ast.rb が `op_call` に読む
- `clamp(range)`（引数1つ）と、Comparable を include したクラスの継承は、意味論の対象外にした
- 組み込みのモジュールの include は `Comparable` だけ。`Enumerable` は次の段階

## 組み込みの `<=>`

- `spaceship`: Integer・Float どうしは -1・0・1（NaN なら nil）、Integer と数でないものは nil、Float と数でないものは意味論の対象外
  （CRuby は無限大で相手の `infinite?` を呼ぶことがある）、String どうしは辞書順、String とオブジェクトは意味論の対象外（CRuby は相手の
  `<=>` を呼んで符号を反転する）、Symbol どうしは名前の辞書順、nil・true・false は同じ値なら 0。ほかは nil
- `evalSend` には足さず `primSendO` で扱った（`evalSend` に場合を足すと、組み込みのメソッドの補題の展開が重くなり時間切れになったため）。
  ユーザーが Integer などを開いて `<=>` を定義する形は断る（`openOk`）

## Spinel との差（reports/ に下書き。提出はしていない）

- `reports/2026-12-02-integer-eq-comparable-reverse.md`: `1 == obj`（obj は Comparable を include したクラス）で、Spinel は `obj == 1` を呼ばない
- `reports/2026-12-02-comparable-clamp-arity.md`: `clamp` の引数の数の誤りで、Spinel は ArgumentError でなく NoMethodError

どちらも `tests/programs/comparable_spinel_bugs.rb`（`# spinel-bug:` の印つき）で、CRuby と意味論が一致することを確かめている。
