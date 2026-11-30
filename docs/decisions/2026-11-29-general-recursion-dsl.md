# 2026-11-29 一般の再帰関数の DSL（GenFn）と生成定理

## 決めたこと

- 原始再帰の `RecFn` とその主要定理2本（凍結済み）は **変えずに残す**
- 新しい DSL `GenFn`（`lean/SpinelSem/GenDSL.lean`）を足す。本体の中で自分自身を
  何回でも・どんな引数でも呼べる（`GExpr.call`）。引数の中の呼び出し（`ack(m - 1, ack(m, n - 1))`）も書ける
- 式は `RecFn` と同じ（リテラル、変数、`+ - *`、`if`（条件は `< <= ==`））に、呼び出しと `/ %` を足したもの
- `/ %` は意味論（`Eval.lean`）と同じ床除算（`Int.fdiv` / `Int.fmod`）。0 で割るとモデルは値を持たない（`none`）。
  Ruby では ZeroDivisionError になるが、主張は「モデルが値を持つなら」なのでその場合は対象外。
  Spinel モードのモデルは `/ %` の結果も int64 で検査する（`int64最小値 / -1` があふれる）
- 新しい主要定理2本を `Correct.lean` に足し、`GenProof.lean` で証明した（主張は 2026-11-29 に凍結。docs/decisions/2026-11-29-freeze-gen-theorems.md）

## モデルの意味: 深さの上限つきの部分関数

一般の再帰は止まるとは限らないので、Lean の普通の関数としては書けない。そこで

```lean
def GenFn.denoteM (f : GenFn) (m : IntMode) : Nat → List Int → Option Int
  | 0, _ => none
  | k + 1, xs => f.body.den m (f.denoteM m k) (f.params.zip xs)
```

とした。`k` は呼び出しの入れ子の深さの上限で、本体の中の呼び出しを深さ `k - 1` の自分自身で解釈する。
`GenFn.Denotes f xs v := ∃ k, f.denote k xs = some v`（モデルが値 v を持つ）。

- 深さを増やしても値は変わらない（`GenFn.denoteM_mono`）ので、値は一つに決まる（`GenFn.denote_unique`）
- モデルは「DSL の小さなインタプリタ」なので、これだけでは意図どおりかわからない。
  **具体的な関数ごとに、素朴な Lean の関数と一致することを証明する**（`fib_denotes : fib.Denotes [n] (fibSpec n)`）。
  これでモデルが止まること（どんな n でも値を持つこと）も示せる

検討してやめた案:
- 「n を 1 または 2 減らす再帰」のような形を DSL で決め打ちする: fib は書けるが gcd・ack が書けない
- 停止の測度を DSL に持たせて well-founded 再帰で `denote` を全関数にする: 測度の正しさの証明を
  DSL 利用者に求めることになり、主張も複雑になる。部分関数 + 具体例ごとの一致の証明のほうが単純

## 主張

```lean
def GenCodegenCorrectCRuby : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.Denotes xs v →
    ∃ N, ∀ fuel, N ≤ fuel → runProgram .cruby fuel (f.program xs) = expected v

def GenCodegenCorrectSpinel : Prop :=
  ∀ (f : GenFn) (xs : List Int) (v : Int),
    f.WF → xs.length = f.params.length → f.Denotes xs v → f.InRange xs →
    ∃ N, ∀ fuel, N ≤ fuel → runProgram .spinel fuel (f.program xs) = expected v
```

- `f.program xs` は `def f ...` と `puts f(x1, ..., xk)` の2文
- `f.InRange xs`: 入力が int64 に収まり、ある深さで、リテラルと `+ - *` の結果がすべて int64 に収まったまま
  評価が終わる（`denoteChecked` = Spinel モードのモデル）
- `RecFn` の主張と同じく、観測できる振る舞い（stdout と例外の有無）と「十分大きな fuel」で述べる
- `f.WF`: 名前が Ruby の識別子として正しく重ならない、使う変数が引数にある、すべての呼び出しの引数の数が params と同じ

## 例（`GenExamples.lean`）

- `fib`（`fib(n - 1) + fib(n - 2)`）: 主要定理から次の系を出した
  - `fib_codegen_cruby : ∀ n, 生成した fib を CRuby モードで実行すると fibSpec n を出力`
  - `fib_codegen_spinel : ∀ n ≤ 92, Spinel モードでも fibSpec n を出力`（`fibSpec 92` はカーネルで計算）
- `gcd`（`gcd(b, a % b)`、引数が1ずつ減らない一般の再帰）: 非負の入力でモデルが `Nat.gcd` と一致することを
  b についての整礎帰納法で示し（深さは b + 1 で足りる）、主要定理から系を出した
  - `gcd_codegen_cruby : ∀ a b : Nat, 生成した gcd を CRuby モードで実行すると Nat.gcd a b を出力`
  - `gcd_codegen_spinel : a, b ≤ int64Max なら Spinel モードでも同じ`
- `ack`（入れ子の呼び出し）、`pow2`（int64 をあふれさせる）、`digits`（`/` を使う）:
  WF だけ証明し、差分テストの対象にする
- 負の入力の gcd（`gcd(-48, 18)` など）は床剰余のため `Nat.gcd` とは一致しないことがあるが、
  モデル・CRuby・Spinel・Lean の意味論はすべて一致する（差分テストで確認）
