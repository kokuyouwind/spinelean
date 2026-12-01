# 2026-11-29 コード生成器の正しさの定理: 主張（凍結）

`lean/SpinelSem/Correct.lean` に、主張を `Prop` の定義として置いた。
両方とも `lean/SpinelSem/CodegenProof.lean` で証明済み（`codegen_correct_cruby` / `codegen_correct_spinel`。
axiom は `propext` / `Classical.choice` / `Quot.sound` だけ）。2026-11-29 にユーザーの承認を得て、この主張を凍結した。

## DSL（`lean/SpinelSem/DSL.lean`）

最初は **原始再帰の Integer 関数** `RecFn` だけを扱う。

```ruby
def f(n, x1, ..., xk)
  if n == 0
    base          # n, x1..xk を参照
  else
    step          # n, x1..xk と recur を参照。recur = f(n - 1, a1, ..., ak)
  end
end
```

- 式 `IExpr`: 整数リテラル、変数、`+ - *`、`if`（条件は `< <= ==`）、`recur`
- モデルの意味 `RecFn.denote : Nat → List Int → Int`（n についての構造的再帰。Lean の普通の関数）
- 例（`Examples.lean`）: `fact`、`fib_acc`、`alt_squares`。`fact.denote n [] = factSpec n` も証明済み
- 整形式の条件 `RecFn.WF`（名前が Ruby の識別子として正しく重ならない、使う変数が引数にある、
  `recur` は step にだけ現れる、recArgs の数が合う）。具体的な関数では `decide +kernel` で確かめる

## 主張

```lean
def expected (v : Int) : RunResult := { stdout := toString v ++ "\n", error := none }

-- CRuby モード
def CodegenCorrectCRuby : Prop :=
  ∀ (f : RecFn) (n : Nat) (xs : List Int),
    f.WF → xs.length = f.params.length →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .cruby fuel (f.program n xs) = expected (f.denote n xs)

-- Spinel モード（値の範囲を前提条件として明示）
def CodegenCorrectSpinel : Prop :=
  ∀ (f : RecFn) (n : Nat) (xs : List Int),
    f.WF → xs.length = f.params.length → f.InRange n xs →
    ∃ N, ∀ fuel, N ≤ fuel →
      runProgram .spinel fuel (f.program n xs) = expected (f.denote n xs)
```

- `f.program n xs` は `def f ...` と `puts f(n, x1, ..., xk)` の2文のプログラム
- `f.InRange n xs` は「入力 n, xs と、評価の途中に現れるリテラルと `+ - *` の結果がすべて int64 に収まる」。
  `denote` と同じ順に評価して範囲外なら `none` を返す `denoteChecked` で定義した。
  `if` は選ばれた分岐だけを見る（Ruby と同じ）

## この形にした理由

- **観測できる振る舞いで述べる。** 結論は stdout と例外の有無（`RunResult`）で、
  差分テストのハーネスが CRuby / Spinel と比べるものと同じ。証明と実行が同じ言葉でつながる
- **fuel は「十分大きければいくつでも」。** ハーネスは大きな fuel（100万）で動かすので、
  `∃ N, ∀ fuel ≥ N` ならその実行も定理の対象になる
- **CRuby と Spinel の一致は、範囲の前提を置いた2本目の定理で表す。** CLAUDE.md の
  「値の範囲を前提条件として定理に明示する」に従った。範囲外の入力で RangeError になることまでは
  主張しない（必要なら別の定理として足す）
- **原始再帰から始める。** モデルの意味が Lean の構造的再帰でそのまま書け、生成コードの停止も n で示せる。
  `fib(n-1) + fib(n-2)` のような2回の再帰や `gcd` のような一般の再帰は、後で DSL を広げるときに扱う

## 証明の外に残るもの

- `Print.lean` の AST → Ruby ソース文字列化（Prism で再パースして AST の一致を検査する）
- 意味論そのものの正しさ（CRuby / Spinel との差分テストで確かめる）
