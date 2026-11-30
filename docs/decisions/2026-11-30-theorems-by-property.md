# 2026-11-30 生成定理を出力先ごとではなく性質ごとに分ける

## 背景

これまでの主要定理は出力先ごとに分かれていた（`CodegenCorrectCRuby` / `CodegenCorrectSpinel`、
GenFn 版の2本と `GenCodegenRangeErrorSpinel`）。黒曜さんから「出力先ではなく性質で分けたほうが自然では」
という指摘があり（2026-11-30）、次の形で整理することを承認してもらった。

## 決めたこと

`lean/SpinelSem/Correct.lean` の主要定理を性質ごとの次の2つにする。

1. **一般の正しさ**: モード `m` を引数に取り、`InRangeM m`（CRuby は常に真、Spinel は `InRange`）なら、
   生成したプログラムはモデルの値を出力して正常終了する。
   - `CodegenCorrect`（RecFn、証明 `codegen_correct`）
   - `GenCodegenCorrect`（GenFn、証明 `gen_codegen_correct`）
2. **範囲の境界**: `¬ InRange` のとき、CRuby はモデルの値を出力して正常終了し、Spinel は出力なしで `RangeError`。
   - `GenCodegenOutOfRange`（GenFn、証明 `gen_codegen_out_of_range`）

系として `gen_codegen_spinel_iff` も証明した: 前提（よい形・リテラルと入力が int64・モデルが値を持つ）のもとで、
「Spinel モードでモデルの値を出力して正常終了する」⇔ `InRange`。`InRange` は Spinel の挙動をぴったり言い当てる。

出力先ごとの以前の5本は消さず弱めず、上の系として残した（証明は1行で、主張の定義は変えていない）。

- `CodegenCorrectCRuby` = `CodegenCorrect` の `m := .cruby`
- `CodegenCorrectSpinel` = `CodegenCorrect` の `m := .spinel`
- `GenCodegenCorrectCRuby` / `GenCodegenCorrectSpinel` も同じ
- `GenCodegenRangeErrorSpinel` = `GenCodegenOutOfRange` の後半

## RecFn には範囲の境界の定理を置かない

`RecFn` のモデル（`RecFn.denote` / `denoteChecked`）は、step の評価の前に再帰呼び出しを**正格に**計算する。
生成した Ruby は `recur` の位置でだけ再帰するので、`recur` が選ばれない分岐にあると再帰しない。
このため `RecFn.InRange` は Spinel が成功するための十分条件だが必要条件ではなく、境界の定理は偽になる。

反例（`#eval` で確認）:

```lean
def lazyRec : RecFn where
  name := "lazy_rec"; counter := "n"; params := ["x"]
  base := .lit 0
  step := .ite (.le (.var "n") (.lit 100)) (.lit 1) .recur
  recArgs := [.mul (.var "x") (.var "x")]
-- lazyRec.denoteChecked 1 [2^40] = none（x*x = 2^80 が int64 の外）なので ¬ InRange
-- runProgram .spinel 1000 (lazyRec.program 1 [2^40]) = { stdout := "1\n", error := none }
```

GenFn のモデルは Ruby と同じく呼び出しの位置で（遅延して）再帰するので、この問題はない。
RecFn で境界の定理がほしくなったら、RecFn のモデルを遅延にするか、RecFn を GenFn に埋め込んで GenFn の定理から導く。

## 凍結ルールの変更

CLAUDE.md の「主要定理の主張は凍結」を、「主張を**弱める**変更は承認制、一般化・強化は PR で報告するだけ」に変えた
（黒曜さんの承認、2026-11-30）。今回の変更は、既存の主張をすべて系として導けるので一般化・強化にあたる。
