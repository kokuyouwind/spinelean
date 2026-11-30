# 2026-11-30 GenFn の定理をモードを引数にした形に統一する

## 動機

凍結した3本（`GenCodegenCorrectCRuby` / `GenCodegenCorrectSpinel` / `GenCodegenRangeErrorSpinel`）は
「出力先（CRuby / Spinel）」で分けた書き方だった。実際には、どちらも同じ性質
「範囲の制限に収まるなら、評価結果はモデルの値」の、モードごとの場合にあたる。
Spinel の結果は2本目と3本目を合わせてはじめて決まり、CRuby の定理は「制限が常に成り立つ」場合でしかない。
黒曜さんの指摘（2026-11-30）を受けて、性質で言い直した。

## 追加した主張（`Correct.lean`）

- `GenFn.InRangeIn f m xs`（`GenDSL.lean`）: モード `m` での範囲の制限。CRuby は常に真、Spinel は `InRange`
- **`GenCodegenCorrect`**（証明: `gen_codegen_correct`、`GenProof.lean`）:
  `WF`、引数の数、`Denotes xs v`、`InRangeIn m xs` なら、どのモード `m` でも `v` を出力して正常終了する
- **`GenCodegenExact`**（証明: `gen_codegen_exact`、`GenRangeError.lean`）:
  入力と本体のリテラルが int64 に収まるとき、`InRangeIn m xs` なら `v` を出力、そうでなければ `RangeError`
  （`IsRangeError`: 出力なしで RangeError。メッセージは問わない）

## 既存の主張との関係（主張は弱めていない）

- `GenCodegenCorrectCRuby` は `GenCodegenCorrect` の `m = .cruby`（`InRangeIn` は `True`）から、
  `GenCodegenCorrectSpinel` は `m = .spinel` から従う。前提も結論も同じで、追加の前提はない。
  証明は系として書き直した（`gen_codegen_correct_cruby` / `gen_codegen_correct_spinel`）
- `GenCodegenRangeErrorSpinel` は `GenCodegenExact` の `m = .spinel`、`¬InRange` の部分にあたる。
  こちらは証明の土台のまま残し、`gen_codegen_exact` がこれを使う（主張も証明も変えていない）
- 3本とも名前と主張はそのまま残した

## 範囲外で「各言語の挙動が違う」こと

`GenCodegenExact` を `¬f.InRange xs` で `m = .cruby` と `m = .spinel` に使うと、同じプログラムが
CRuby モードでは `v`、Spinel モードでは RangeError になる。これがモデル上の「意図的な仕様差（int64）」の定理にあたる。
Spinel の実物がこのモデルどおりに動くかは、これまでどおり差分テストで確かめる
（定数の除数のラップなど、モデルと違う動きは `reports/` に下書きがある）。

## RecFn

`RecFn` の2本（`CodegenCorrectCRuby` / `CodegenCorrectSpinel`）は変えていない。範囲外の定理はまだない。
GenFn で形が落ち着いたら、同じ形を足すかどうかを別に決める。
