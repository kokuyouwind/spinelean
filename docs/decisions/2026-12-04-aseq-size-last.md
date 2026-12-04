# 段階82: ArithmeticSequence の `size`・`last`・`last(n)` を証明し、Range の `step` で作る補題を足す（2026-12-04）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階81 の「見送ったもの」の先頭 2 つ
（`size`・`last` の定理、`range_step_aseq`）を選んだ。意味論（`Eval.lean`）と `harness/ast.rb` は変えていない。凍結した主張も変えていない。

## 何を示したか（`AseqSizeLemmas.lean`）

CRuby は Integer だけの ArithmeticSequence の `size`・`last` を、`each` で数えずに式で求める（`arith_seq_size`・`arith_seq_last`）。
段階81 では値を差分テストで確かめただけだった。ここでは、その式の値が `each`・`to_a` の値の列（`stepVals`）と一致することを示した。

- `arr_aseq_size_int`・`enumr_aseq_size`: `size` は `aseqIntSize`（式そのもの）を返す。`aseqIntSize_eq_length` でそれは `stepVals` の長さ
- `arr_aseq_last_int`・`enumr_aseq_last`: 引数なしの `last` は `len_1` が負なら nil、ほかは `aseqIntLast`（式そのもの）。
  `aseqIntLast_eq_getLast` で、列が空でなければそれは `stepVals` の最後の値
- `aseqIntLast_excl_empty`: 端を含まない空の列 `(a...a).step(s)` では、値を渡さないのに `last` は nil でなく `a - s`（CRuby のとおり）
- `arr_aseq_last_n`・`enumr_aseq_last_n`: `last(n)`（`n ≥ 0`）は `stepVals` の最後の `n` 個（`n` が長さより大きければ全部）の新しい配列
  （`stepVals.drop (長さ - n)`）。式の中の `while` の不変条件は `aseq_last_loop`、`last - 幅 * n` から始めて幅ずつ足す値の列
  `lastVals` が `stepVals` の後ろと一致することは `lastVals_eq_drop`
- `range_step_aseq`: `(a..b).step(s)`（Integer、`s ≠ 0`）は内部の配列 `[a..b, a, b, s, 端を含まないか]` とその ArithmeticSequence を作る。
  `begin`・`end`・`exclude_end?` の呼び出しは `dispatch_range_begin` などで開く。段階81 の `enumr_aseq_to_a`・`enumr_aseq_map` は
  この形（`r = .range a b x`）をもともと受け付ける
- `enumr_aseq_map_mem`: `enumr_aseq_map` のブロックの前提を「列の値について」に緩めたもの（`enumr_aseq_map` はこの系）

### Spinel モードの前提

式は途中で `終わり - 始まり`・`幅 * len_1`・`last - 幅 * n` などを計算するので、Spinel モードではあふれうる。前提を 2 段にした。

- `AseqFits m a b s`: `size`・引数なしの `last` の式に出る 6 つの値が収まること
- `AseqSmall m a b s`: CRuby モードか、始まり・終わり・幅がどれも 2^60 以下の大きさ。`last(n)` はこれを前提にし、`aseqFits_of_bounds`
  で `AseqFits` も出る。2^60 は「`幅 * 添字` の大きさは `|終わり - 始まり| + 2|幅|` を越えない」（`aseq_mul_bound`）から決めた

## 例（`Specs/ArithSeq.lean`）

- `step_count_call`: `step_count(a, b, s)` は `a.step(b, s)` が渡す値の数
- `step_last_call`・`step_last_spec`: `step_last(a, b, s)` は式の値。列が空でなければ最後の値
- `tail_of_call`: `tail_of(a, b, s, n)` は最後の `n` 個の新しい配列

## 見送ったもの

- **`tenfold`・`range_step_sum` の仕様**: `range_step_aseq` で作る形は示したが、`map` のブロック（`yieldBlkO`）は呼び出し元の変数の表を
  書き換えるので、状態を変えないブロックを前提にする `enumr_aseq_map` がそのままは使えない（段階63 の `ChunkYieldsW` の形で示す必要がある）。
  Enumerator の `sum` の一般の仕様もまだない
- **終わりのない列**（`1.step`）、`step(by:, to:)` のキーワード引数、Float が絡む `last`: 段階81 から変わらず意味論の対象外
