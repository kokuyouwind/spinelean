# 段階78: Array#shift と nil・true・false の Hash のキーを足し、ブロックつきの uniq・delete と、例外の前に止まる take_while の一般の仕様を証明する（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階77 の「次の候補」から選んだ。
凍結した主張は変えていない。

## 意味論の変更（`Eval.lean`）

CRuby 4.0.4 の array.c・hash.c の実装に合わせた。

- **`shift`**（`rb_ary_shift`）: 先頭の要素を取り除いた列をその番地に書き、先頭の要素を返す。空なら配列を変えずに nil
- **`shift(n)`**（`rb_ary_shift_m`）: 先頭の `n` 個を新しい配列にして返し、残りをその番地に書く。`n` が負なら
  ArgumentError（`negative array size`）
- **Hash のキーに nil・true・false**（`hashKeyOk`）: CRuby ではどれも特別な定数（即値）で、`eql?` と `hash` が値で決まり、同一性で
  比べても値で比べても同じになる。Integer・String・Symbol と同じく値の等しさでキーを比べてよい。これで `tally`・`group_by`・
  `uniq`（ブロックの値が真偽値のときなど）・Hash のリテラル `{nil => 1}`・`h[true]` などが扱えるようになった

`harness/ast.rb`（信頼する基盤）は、組み込みのメソッドの名前の一覧（`SENDS`）に `shift` を足しただけ。
`harness/balas_hints.rb` から `shift` の書き換えの案を消し、`tests/balas/many_problems.rb` の BalasRuby の外のメソッドを `unshift` に入れ替えた。

### Spinel との差

`tests/programs/array_shift_uniq.rb`（`shift`・`shift(n)`・負の `shift(n)` の ArgumentError、`shift` で取り出す while、
ブロックつきの `uniq`・`delete`、nil・true・false をキーにする Hash・`tally`・`group_by`・`uniq`）で CRuby・Spinel・意味論が一致した。

## 一般の仕様（`ShiftUniqLemmas.lean`）

- `uniqByL f xs`: 前から見て、キー `f x` がはじめて出た要素だけを残した列。キーの列には同じものが2度出ず（`uniqByL_keys_nodup`）、
  元の列の部分列で（`uniqByL_sublist`）、元のどの要素についても同じキーの要素が結果にある（`uniqByL_covers`）。
  キーを要素そのものにすると段階77 の `uniqL`（`uniqByL_id`）
- `arr_uniq_blk_call`: ブロックつきの `uniq`。ブロックが状態を変えずに要素 `x` について Hash のキーにできる値 `q x` を返すなら、
  `uniqByL q xs` の新しい配列を返し、ヒープは末尾が伸びるだけ。繰り返しの不変条件は、作業用の Hash の組がそれまでの結果のキーと
  true の組で、結果の配列がそれまでの `uniqByL`
- `arr_delete_blk_int_call`: Integer の配列のブロックつきの `delete(n)`。`n` があればブロックを呼ばずに取り除き、なければ状態を変えずに
  ブロックの値を返す
- `arr_shift_run`・`arr_shift_n_run`・`arr_shift_neg_run`: `shift`・`shift(n)`

## 例外の前に止まる `take_while`（`TakeWhileErrLemmas.lean`）

段階76 の `enumr_take_while_errW` は、予約された Symbol のキーで例外になる `chunk` の Enumerator の `take_while` について、
ブロックの値がどれも truthy な場合（途中で `break` しない場合）だけを言っていた。例外より前の区切りでブロックが truthy でない値を
返すと `take_while` は `break` で抜け、例外にはならない。これを言うために次を置いた。

- `ChunkErrStopsW`: 段階73 の `ChunkErrW`（`n` 個を渡したあと例外で止まる）と段階69 の `ChunkStopsW`（ブロックが `break` で外へ抜けて
  よい）を合わせた形
- `arr_chunk_p_errStopsK`・`chunkErrStopsW_fwd`・`arr_chunk_y_errStopsK`・`enumr_chunk_pack_errStopsK`・`enumr_chunk_pack_errStopsKF`:
  受け渡しの段ごとに `ChunkErrStopsW` が成り立つこと。証明は段階73 の `*_errK` の証明に、ブロックを呼ぶ5か所で段階72 の
  `*_stopsK` と同じ `break` の扱いを足したもの
- `enumr_take_while_errStopsW`: Enumerator の `take_while` の一般の仕様。ブロックの値がどれも truthy なら例外で止まり（`J n vs`）、
  truthy でない値が来たらそこまでの値の配列を返す（`S vs`）
- `enumr_chunk_take_while_errStopsK`: 予約された Symbol のキーで止まる `chunk` の Enumerator の `take_while`。それまでに閉じた
  区切り `rs` で、ブロックの値の真偽 `sel` がどれも真なら RuntimeError、そうでなければ `rs.takeWhile sel` を表す新しい配列

既存の `enumr_take_while_errW`・`enumr_chunk_take_while_errK` はそのまま残した（主張は変えていない）。

## 例（`Specs/ArrayShiftUniq.lean`）

- `pop_front_call`・`take_front_call`: `xs.shift`・`xs.shift(n)`
- `drain_sum_call`: `while !xs.empty?; s += xs.shift; end` は要素の和を返し、配列を空にする（while の不変条件）
- `dedup_mod3_call`: `xs.uniq { |x| x % 3 }` は `uniqByL (· % 3)` の新しい配列
- `remove_or_call`: `xs.delete(v) { |x| -1 }` は `v` があれば取り除いて `v`、なければ -1
- ファイル全体の出力（`program_output`）は両モードで証明

## 見送ったもの（次の候補）

- 例外の前に止まる `take_while` のメソッドの仕様の例（一般の仕様だけを証明した）と、`drop_while`・`chunk_while`・`slice_when` の同じ形
- Array の `unshift`・`insert`、Float を含む `-`・`delete`・`uniq`（`eql?` の型の違いと NaN の同一性）
- ブロックの値を見ずに状態を変えるブロックを渡す `uniq { ... }`（Spinel は要素1つでもブロックを呼ぶ。段階77 の下書き T22）
