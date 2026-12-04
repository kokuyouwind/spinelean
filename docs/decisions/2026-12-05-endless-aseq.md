# 段階85: 終わりのない ArithmeticSequence の `first(n)`・`next`・`peek` の一般の仕様（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階84 の「見送ったもの」の先頭
（終わりのない ArithmeticSequence の `first(n)`・`next` の定理）を選んだ。意味論（`Eval.lean`）と `harness/ast.rb` は変えていない。
凍結した主張も変えていない。

## 何が足りなかったか

段階60〜84 の Enumerator の一般の仕様は、`%each_pack` が「値を `n` 個渡して終わる」ことを前提にしていた（`PackStopsW`、`next`・`peek` は
`PackSeqR`）。どちらも、ブロックが最後まで止めなければ `%each_pack` が正常に終わる場合を含む。終わりのない列
（`a.step(nil, s)`）の `%each_pack` は、ブロックが `break` しないかぎり値を渡し続けるので、この形を満たさない。

一方で `first(n)` は `n` 個目を受け取ったところで `break` し、`next`・`peek` は `%each_pack` を最初から回し直して `@%pos` 番目で
`break` する。どちらも、`%each_pack` について「遅くとも `N` 番目でブロックが `break` するなら、その `break` で止まる」ことしか使わない。

## 約束ごとを足した（`YieldProtocol.lean`・`WithIndexLemmas.lean`）

- `PackUntilW W run h N R`: `i ≤ N` 番目に `R i` を満たす値を順にブロックに渡し、ブロックが `i < N` では不変条件を進め、遅くとも
  `N` 番目で `break` するなら、呼び出しはその `break` で止まる。正常に終わる場合を述べない（自分では終わらない呼び出しも満たせる）
- `packUntilW_of_packStopsW`: 値を `n` 個渡す `PackStopsW` は、`N < n` なら `PackUntilW` を満たす。終わりのある列にも同じ仕様が使える
- `packUntilW_layer`: 受けた値をそのまま `yield` するブロックをはさむメソッドの段（`packStopsW_layer` の `PackUntilW` 版）
- `PackSeqU ms c h a d N R` と `packSeqU_of_packSeqR`: `next`・`peek` の前提 `PackSeqR` の、`N` 番目までに止まる形

`next`・`peek` の一般の仕様は `PackSeqU` を前提にする形（`enum_scan_u`・`enum_next_u`・`enum_peek_u`）に一般化し、段階55 の
`enum_scan_r`・`enum_next_r`・`enum_peek_r` は主張を変えずにその系として証明し直した（証明を2回書かない）。

`PackUntilW` を `PackStopsW` と別の述語にしたのは、`PackStopsW` の結論（正常に終われば `J n`）を終わりのない呼び出しについて
示せないため。終わりのない側から終わりのある側へは、上の変換が1本あれば足りる。

## 何を示したか（`EndlessAseqLemmas.lean`）

- `arr_aseq_y_inf_untilW`・`enumr_aseq_inf_untilW`: 終わりのない列の内部の配列 `[a, a, nil, s, false]` の `%aseq_y` と、その
  ArithmeticSequence の `%each_pack` は、値 `a + i * s`（`infR a s`）を順に渡し、ブロックの `break` で止まる（`PackUntilW`）。
  値が `N` 番目まで Fixnum の範囲に収まり、`N` が燃料より小さいこと（段階84 の `blockLoop_endless_stops` を使う）
- `int_step_inf_aseq`: ブロックなしの `a.step(nil, s)` は内部の配列と終わりのない ArithmeticSequence を作る
- `enumr_first_untilW`: **Enumerator の `first(n)`（`n ≥ 1`）の一般の仕様**。`%each_pack` が値 `f 0, f 1, ...` を渡し、`n - 1` 番目までに
  止まる形なら、`first(n)` は新しい配列 `[f 0, ..., f (n - 1)]` を返す
- `enumr_aseq_inf_first`: 終わりのない列の `first(n)` は `[a, a + s, ..., a + (n - 1) * s]`
- `aseq_nextOkNil`・`aseq_inf_packSeqU`・`packSeqU_of_untilW`: ArithmeticSequence の `next` の前提
- `enumr_aseq_inf_next`・`enumr_aseq_inf_peek`: 終わりのない列の `next` は位置 `i` の値 `a + i * s` を返して位置を進め、`peek` は
  同じ値を返して覚える

## 例

- `Specs/EndlessStep.lean` の `first_k_call`: 段階84 のテストプログラムの `first_k(a, s, k)`（`a.step(nil, s).first(k)`、`k ≥ 1`）は
  `[a + i * s | i < k]` の新しい配列
- `tests/programs/endless_aseq.rb`・`Specs/EndlessAseq.lean`: `next_next_peek(a, s)`（`e = a.step(nil, s)` に `next` 2回と `peek`）は
  `[a, a + s, a + 2 * s]`（`next_next_peek_call`）。ファイル全体の出力は両モードで証明。CRuby・Spinel・意味論で一致する

## 差分テスト

`harness/arith_seq_check.rb` の終わりのない列に、Integer の列の `next`・`peek`・`next` のあとの `first(n)` を3者で比べる行を足した
（段階84 までは CRuby と意味論だけで比べていた。Spinel は位置の引数の終わりのない列の `next`・`peek` が CRuby と一致する）。
シード 1・2・4・7 の 150 組ずつで全一致。

## 見送ったもの

- `first(0)`: `each` を呼ばずに空の配列を返す（`%each_pack` の約束ごとが要らない）。証明する値が小さいので見送った
- 終わりのない列の `take(n)`・`find`・`each_with_index` の Enumerator など: `PackUntilW` から同じ形で示せる。必要になったら足す
- Float が絡む終わりのない列（`1.0.step`）: 値の列が `ruby_float_step` の式になる。Spinel が違う（束 T26）
- 終わりのある列で長さより大きい `first(n)`: `%each_pack` が正常に終わる形で、`PackStopsW` から別に示す必要がある
