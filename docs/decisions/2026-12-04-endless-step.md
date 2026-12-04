# 段階84: 終わりのない `step` と、キーワード引数の `step(by:, to:)`（2026-12-04）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階83 の「見送ったもの」の先頭
（終わりのない `1.step` と `step(by:, to:)`）を選んだ。凍結した主張は変えていない。

## CRuby 4.0.4 と Spinel で確かめたこと

- CRuby の `num_step` は、終わりが nil なら終わりを幅の向きの Float の無限大にし、始まりと幅が Fixnum なら C の long で
  `i += 幅` して `LONG2FIX(i)` を渡し続ける。`(2**62 - 1).step { ... }` の2回目は `-2**62` になる（Fixnum を越えると値が壊れる）。
  始まりか幅が Fixnum でなければ Float で回す
- ブロックなしの終わりのない `step` は、終わりが nil の ArithmeticSequence。`size` は（幅が負でも、Float が絡んでも）Infinity、
  引数なしの `first` は始まり、`last` は RangeError「cannot get the last element of endless arithmetic sequence」。`each` は
  `rb_int_plus` で足すので Fixnum を越えても正しい
- キーワード引数は `to:` と `by:` だけ（ほかのキーは ArgumentError）。`to:` を位置の引数と一緒に渡すと「to is given twice」、
  幅を2回渡すと「step is given twice」。`by: nil` は幅 1（位置の引数の nil の幅は、ブロックつきでは TypeError）。`by: 0` は
  ブロックがあってもなくても ArgumentError「step can't be 0」
- 終わりが幅の向きの Float の無限大（`1.step(1.0 / 0, 2) { ... }`）で、始まりと幅が Fixnum なら、終わりのない列と同じく Integer を渡す
- Spinel 2026.10.25: 終わりのない `1.step.first(3)`・`1.step(nil, 2).first(3)`・`5.step { ... break ... }`・`1.step.size`・
  `to:` と `by:` を両方渡す形は CRuby と一致する。`to:` なしの `by:` は TypeError（reports/2026-12-04-step-by-only.md）、
  Float の無限大の終わりは Float を渡す（reports/2026-12-04-step-float-inf-limit.md）。どちらも束 T26

## 意味論（`Eval.lean`）

- ブロックつきの数の `step` を `numStepO`（`num_step`）にまとめた。終わりが nil なら `infStepO`（Integer。`stepInfNext` で
  `a + i * s` を渡し続け、`fixBlk` が Fixnum の範囲を越えた値を意味論の対象外にする）か、終わりを ±無限大にした `fstepO`
  （Float が絡むとき。`ruby_float_step` の回数の式は無限大の終わりでも CRuby と同じに働く）。終わりが幅の向きの Float の無限大で
  始まりと幅が Integer なら `infStepO`。始まりか幅が Fixnum でない終わりのない列は意味論の対象外
- `blockSendO` に場合を足すと `DenoteProof` の `split` が重くなる（決まった上限で whnf が止まる）ので、新しい場合は
  最後の場合 `stepMoreO` にまとめた。`blockSendO_congr`・`blockSendO_eventually` は `h` を戻してから `split` する形にした
- ブロックなしの `step` は、終わりが省略か nil なら終わりが nil の ArithmeticSequence（`aseqNumMakeE`）。内部の配列のメソッドは
  終わりが nil なら `%aseq_size` が Infinity（`1.0 / 0`）、`%aseq_first` が始まり、`%aseq_last` が RangeError。`%aseq_y` は
  ブロックつきの `step(nil, s)` を呼ぶ。終わりが nil かは `is_a?(NilClass)` で調べる（`== nil` だと Integer の場合の既存の証明が
  `evalBinOp` を開く必要が出る）
- キーワード引数: `harness/ast.rb` が `x.step(to: e, by: s)` を内部のメソッド `x.%step_kw(:to, e, :by, s)`（キーと値を書いた順。
  評価の順は CRuby と同じ）に読む。ブロックつきは `numStepKwO` が `stepKwArgs` で位置の引数にし、ブロックなしは Integer・Float の
  `%step_kw`（`stepKwE`）が `self.step(終わり, 幅)` を呼ぶ
- `harness/ast.rb` が読むのは、キーが `to`・`by` だけで重ならない形と、位置の引数1つと `by:` の形（`x.step(e, by: s)`）だけ。
  CRuby が ArgumentError にする形と、`step` という名前のメソッドを定義したプログラムのキーワード引数の `step` は BalasRuby の外
  （`harness/balas_hints.rb` に説明）

## 何を示したか（`EndlessStepLemmas.lean`）

- `blockLoop_endless_stops`: 毎回値を返す繰り返しが、`N` 回目までにブロックの失敗で止まる形
- `inf_step_breaks`: ブロックつきの終わりのない `a.step(nil, s) { ... }` は、ブロックが `break v` したところで `v` を返す
  （止まるまでの値が Fixnum の範囲に収まること）
- `step_kw_to_by`・`step_kw_by_to`・`step_kw_by`: ブロックつきのキーワード引数の `step` は位置の引数の `step` と同じ
- `int_step_kw_by_to`: ブロックなしの `a.step(by: s, to: b)` は `a.step(b, s)` と同じ内部の配列と ArithmeticSequence を作る
- `step_inv`: ブロックつきの終わりのある Integer の `a.step(b, s) { ... }` の不変条件（値は `stepVals a b false s`）

## 例（`tests/programs/endless_step.rb`、`Specs/EndlessStep.lean`）

- `first_over_call`: `first_over(a, s, lim)`（`a.step(nil, s) { |x| break x if x > lim }`、`s > 0`）は `lim` をはじめて越える値
- `kw_sum_call`: `kw_sum(a, b, s)`（`a.step(to: b, by: s) { |x| t += x }`）は `stepInts a b false s` の和（Spinel モードは途中の和が収まること）
- `odds_kw_call`: `odds_kw(n)`（`1.step(by: 2, to: n).to_a`）は `stepVals 1 n false 2` の新しい配列
- テストプログラムでは、Spinel が違う `by:` だけの形を避けて、終わりのない列は `a.step(nil, s)` で書いた

## 見送ったもの

- 終わりのない ArithmeticSequence の `first(n)`・`next` などの定理: 値を差分テスト（`harness/arith_seq_check.rb` の kw_endless）で
  確かめた。証明するには、`%each_pack` が終わらない形の約束（`PackStopsW` は最後に正常に終わる形）を YieldProtocol に足す必要がある
- 終わりのない Range（`(1..).step(2)`）: 意味論の Range は終わりが Integer だけ
- `inspect`（`(1.step(by: 2))`）: CRuby は受けた引数の形を覚えて表示する。ArithmeticSequence の `inspect` は段階81 から意味論の対象外
