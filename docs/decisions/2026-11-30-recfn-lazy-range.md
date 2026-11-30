# 2026-11-30 RecFn の範囲条件を Ruby と同じ評価順（遅延の再帰）にし、統一版と境界の定理を足す

## 背景

GenFn の統一版（`GenCodegenCorrect` / `GenCodegenExact`、`2026-11-30-unify-gen-theorems.md`）と同じ形を
RecFn にも足すことになった（2026-11-30、黒曜さんの承認のもと、推奨案で進めてよいという方針）。

## 問題: 今の `RecFn.InRange` のままでは境界の定理が偽

`RecFn.denoteChecked`（`InRange` の中身）は、step を評価する前に再帰呼び出し（引数の計算を含む）を**正格に**計算する。
生成した Ruby は `recur` の位置でしか再帰しないので、`recur` が選ばれない分岐にあると再帰しない。
このため `InRange` は「Spinel が値を出す」ための十分条件だが必要条件ではなく、
「`¬ InRange` なら Spinel は RangeError」は成り立たない。

反例（`Examples.lazyRec`、`RecLazy.lean`）:

```lean
def lazyRec : RecFn where
  name := "lazy_rec"; counter := "n"; params := ["x"]
  base := .lit 0
  step := .ite (.le (.var "n") (.lit 100)) (.lit 1) .recur
  recArgs := [.mul (.var "x") (.var "x")]
```

`lazy_rec(1, 2**40)` は、正格版では使われない再帰の引数 `x * x = 2**80` が int64 を超えるので `¬ InRange`。
しかし Ruby は `n <= 100` の分岐で 1 を返すので、Spinel は `1` を出力して正常終了する
（`Examples.lazyRec_strict` で両方を証明。`make gen-check` で本物の Spinel でも確かめる）。

## 決めたこと

1. `RecFn.denoteL`（`DSL.lean`）: Ruby と同じく、`recur` を評価する位置でだけ再帰を計算するモデル。
   再帰の値は `Unit → Option Int` の遅延した値で渡す（`#eval` でも使われない再帰を計算しない。
   正格に計算すると `lazy_rec(101, 2**40)` のモデルが `x` を 101 回2乗して終わらない）。
2. `RecFn.InRangeLazy n xs` = 入力が int64 ∧ `denoteL .spinel n xs` が値を持つ。
   `RecFn.InRangeIn m`（CRuby は常に真、Spinel は `InRangeLazy`）。
3. 主張（`Correct.lean`）:
   - **`CodegenCorrect`**（証明 `codegen_correct`）: `InRangeIn m n xs` なら、モード `m` で `f.denote n xs` を出力して正常終了
   - **`CodegenExact`**（証明 `codegen_exact`）: リテラル（`RecFn.LitsInRange`）と入力が int64 に収まるとき、
     `InRangeIn m` ならモデルの値、そうでなければ出力なしの RangeError
4. `RecFn.InRange` の定義は変えない（新しい述語を足した）。凍結した2本の主張の字面はそのまま。

## 既存の主張との関係（弱めていない）

- `CodegenCorrectCRuby` = `CodegenCorrect` の `m = .cruby`（`InRangeIn` は `True`）
- `CodegenCorrectSpinel` = `CodegenCorrect` の `m = .spinel` と `RecFn.inRangeLazy_of_inRange`（`InRange → InRangeLazy`）
- 新しい主張の Spinel 側の前提 `InRangeLazy` は `InRange` より弱いので、正しさの定理としては強化になる
  （`lazy_rec(1, 2**40)` のように、以前の定理では言えなかった入力を含む: `Examples.lazyRec_codegen_spinel`）
- 2本の証明は系として `RecLazy.lean` に移した（`CodegenProof.lean` の補題はそのまま使う）

## 差分テスト

`harness/gen_check.rb` の RecFn の例は、`in_range` を `InRangeLazy` で、`range_error` を `CodegenExact` の前提で判定し、
モデルの値を `denoteL .cruby`（`RecFn.denoteL_cruby` で `denote` と同じ）で計算する。
`lazy_rec_1`（遅延なら範囲内、Spinel は 1）と `lazy_rec_101`（再帰して `x * x` が溢れ、Spinel は RangeError）を足した。
