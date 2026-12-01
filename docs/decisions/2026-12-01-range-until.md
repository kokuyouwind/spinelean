# 2026-12-01 Integer の Range・`case` の範囲のパターン・`until` を足す（BalasRuby 段階11）

段階10（`&&`・`||`・`!`・`case/when`）の次の候補として、`case` の範囲のパターン（`when 90..100`）と、`until`・修飾子の
`if` / `unless` / `while` を足した。着手は 2026-12-01 に黒曜さんが「マージしたので次お願い」で承認した（サブセットへの機能追加の承認を含む）。

CRuby 4.0.4 と固定した Spinel で、Range のリテラル・`puts` と式展開・`include?`・`member?`・`cover?`・`===`・`==`・`first`・`last`・`each`・`map`、
`each` の中の `break` と `next`、int64 の端の Range の `each`、Float や数でない値を渡した `include?`・`===`、範囲のパターンの `case`、
`until`・修飾子の形を試し、すべて一致することを確かめた（`tests/programs/range_basic.rb`・`range_cover.rb`・`range_int64_edge.rb`・
`case_range.rb`・`until_modifier.rb`）。

## 決めたこと

1. **Range は両端が Integer のものだけを、ヒープに置かない値 `Value.range lo hi excl` にする**。Range は不変で、同一性を見る操作
   （`equal?` など）も入れていないので、値として持つ（段階3の値オブジェクトと同じ考え）。`==` は両端と `...` かどうかで比べる（`Range#==` と同じ）
2. **`a..b`・`a...b` は意味論の新しい形 `Expr.range lo hi excl`**。lo、hi の順に評価し、両端が Integer でなければ意味論の対象外
   （`1..nil`・`1..2.5`・`"a".."z"` は Ruby では作れるが、扱わない）。翻訳先は `rangeM`（`RubyM.lean`）
3. **Range のメソッドは組み込みのメソッドの表（`evalSend`・`blockSendO`）に足す**
   - `include?`・`member?`・`cover?`・`===` は `Range#cover?`（`rangeCover`）。Integer は `lo ≤ v ≤ hi`（`...` は `v < hi`）、Float は Integer と正確に比べる
     （NaN は false）、数でない値（nil・真偽値・String・配列）は false。ユーザー定義のクラスのオブジェクトは `coerce` を定義できるので意味論の対象外
   - `first`・`last`（引数なし）は両端。`(5..1).first` も 5
   - `each { |i| ... }` は lo から順にブロックを呼んで Range を返し、`map { |i| ... }` は値を集めた新しい配列を返す（`rangeNext`。`break`・`next` は配列の `each` と同じ）
   - `puts` と式展開は `1..5`・`1...5`（`Value.toS`）
   - `size`・`sum`・`to_a`・`step`・`reverse_each` などは入れていない（意味論の対象外）
4. **`case` のパターンに Integer のリテラルを両端にした範囲 `CasePat.range lo hi excl` を足す**。`pat === v` は `Range#===`（`cover?`）なので、
   照合を `caseEq` に分けた（Integer と String のリテラルはこれまでどおり `==`）。Spinel モードで int64 の外の端は、ふつうのリテラルと同じく意味論の対象外。
   Spinel はこの形のコンパイルを断る（Range の両端を int64 で持つ。`case_range_big_pattern.rb` は `spinel-refuses`）
5. **`until c ... end`（修飾子の `b until c` も）は `harness/ast.rb` が `while !c ... end` に読み替える**（意味論に新しい形は足さない）。
   `!` は `BasicObject#!` で BalasRuby のクラスは再定義できないので、Ruby の `until` と同じ意味になる。`begin ... end until c`（本体を先に1回実行する形）は
   `begin ... end while c` と同じく読まない。読み替えは信頼する基盤（`harness/ast.rb`）に入る
6. **修飾子の `if`・`unless`・`while` は、Prism が通常の形と同じノード（`IfNode`・`UnlessNode`・`WhileNode`）にするので、段階1から読めていた**。
   `until_modifier.rb` で CRuby・Spinel・意味論の一致を確かめた
7. **一般の定理 `DenoteCorrect` / `RunDenoteCorrect`（凍結済み）は主張を変えずに、新しい形まで証明を延ばした**（`DenoteProof.lean`。`binop` と同じ形の枝）。
   `Correct.lean` の主張の文面は変えていない（全称の主張は強めの方向）

## 外したもの（理由）

- 両端が Integer でない Range、端のない Range（`1..`・`..5`）、`Range#step`・`size`・`sum` など（意味論の値と組み込みのメソッドの表を増やすだけなので、必要になったら足す）
- `case` のパターンに式を両端にした範囲（`when lo..hi` で lo が変数）や、クラス・正規表現のパターン
- 条件の位置の範囲（Ruby ではフリップフロップになる。Prism は `FlipFlopNode` にするので読まない）
- `begin ... end until c`

## 目標プログラムと定理（`RangeExamples.lean`）

`tests/programs/grades.rb`: 点数から成績 `grade(score)`（範囲のパターンの `case`）、`valid?(score)`（`(0..100).include?`）、
範囲の和 `range_sum(a, b)`（`(a..b).each` と `+=`）、`clamp(x)`（修飾子の `if` と `unless`）、10 進の桁数 `digits(n)`（`until`）、
n 以上の最小の 10 の倍数 `round_up10(n)`（修飾子の `while`）。

- `grade_call`: どんな Integer x でも `grade(x)` は `gradeSpec x`（90..100 が "A"、80...90 が "B"、70...80 が "C"、0...70 が "D"、それ以外は "invalid"。両モード）
- `valid_call`: `valid?(x)` は `0 ≤ x ∧ x ≤ 100`
- `clamp_call`: `clamp(x)` は `x < 0` なら 0、そうでなければ `min x 100`
- `range_sum_call`: `range_sum(a, b)` は a から b までの和 `rangeSum a b`（Spinel モードでは a ≥ 0 で和が int64 に収まる）。`rangeSum_formula`: a ≤ b なら `2 × rangeSum a b = (a + b)(b - a + 1)`
- `digits_call`: 0 以上の n で `digits(n)` は 10 進の桁数 `digitsSpec n`（Spinel モードでは n が int64 に収まる）
- `round_up10_call`: どんな Integer n でも `round_up10(n)` は `roundUp10 n = n + (10 - n % 10) % 10`（`roundUp10_spec`: 10 の倍数で、n 以上 n + 10 未満。Spinel モードでは n + 9 が int64 に収まる）
- `grades_rb_program` / `grades_rb_output`: ファイル全体の出力（両モード）。値は仕様から計算したもの

補題は `RangeLemmas.lean`（`rangeM_run`・`patsMatch_int_range_incl` / `_excl`・`evalSend_range_include`・`each_range_inv` などを `rubym` に登録）。

## 差分テスト

- テストプログラム: `range_basic.rb`・`range_cover.rb`・`range_int64_edge.rb`・`case_range.rb`・`until_modifier.rb`・
  `case_range_big_pattern.rb`（`spinel-refuses`）と目標プログラム `grades.rb`
- ランダム差分テスト（`harness/fuzz_gen.rb`）: `case/when` のパターンの一部を範囲に、真偽値の式 `((lo..hi).include?(e))`、
  両端が式の `(((a) % 4)..((b) % 4)).each do |i| ... end` を作る
- Spinel との差は見つからなかった（`reports/` への下書きなし）
