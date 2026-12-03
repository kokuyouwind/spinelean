# 段階79: Array#unshift・insert と、Float を Hash のキー・uniq・-・delete で扱い、例外の前に止まる take_while のメソッドの仕様を証明する（2026-12-04）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階78 の「次の候補」から選んだ。
凍結した主張は変えていない。

## 意味論の変更（`Eval.lean`）

CRuby 4.0.4 の array.c・hash.c・numeric.c の実装に合わせた。

- **`unshift(w, ...)`・`prepend(w, ...)`**（`rb_ary_unshift_m`）: 引数を順に先頭に足した列をその番地に書き、配列そのものを返す。
  引数がなければ何もしない
- **`insert(i, w, ...)`**（`rb_ary_insert`・`rb_ary_splice`）: 位置 `arrInsertPos` の前に値を入れ、配列そのものを返す。
  `-1` は末尾、ほかの負の `i` は `i + 1 + 長さ`、`-(長さ) - 1` より小さければ IndexError
  （`index -4 too small for array; minimum: -3`）。長さを越える位置は間を nil で埋める。値のない `insert(i)` は何もしない。
  `2^30` を越える位置は意味論の対象外にした（CRuby はメモリの上限で失敗する）
- **Float を Hash のキーに**（`hashKeyOk`・`floatKeyOk`）: NaN でも -0.0 でもない Float。`Float.Model` はビットの並びで、
  この範囲ではビットが等しいことと `eql?`（`rb_float_eql` は C の `==`）が一致し、`rb_dbl_hash` も値で決まる。
  1 と 1.0 は `eql?` でないので別のキー（CRuby と同じ）。これで `h[1.5]`・`tally`・`group_by`・`uniq`（ブロックの値が Float のときも）が使える
- **`Array#-` の要素に Float**（`eqlPlain`）: 同じく NaN でも -0.0 でもない Float
- **`Array#delete(x)` で Float を比べる**（`delEqE`）: NaN でなければ `==` で比べる（`1 == 1.0` は真なので、`[1, 1.0, 2].delete(1)` は
  両方を取り除き、最後に等しかった `1.0` を返す）

### 対象外にしたもの

- **NaN**: `rb_eql`・`rb_equal` は先頭で同一性（`obj1 == obj2`）を見るので、同じ NaN のオブジェクトなら等しく、別なら等しくない。
  CRuby の NaN はヒープのオブジェクト（flonum にならない）で、Spinel は値で持つので、食い違いうる
- **-0.0 をキーや `-` の要素にすること**: `0.0.eql?(-0.0)` は真でハッシュも同じだが、ビットの並びは違う。Hash の探し方を
  値の等しさ（`List.lookup`）のままにしたいので、対象外にした（`delete` は `==` なので -0.0 も扱う）

`harness/ast.rb`（信頼する基盤）は、組み込みのメソッドの名前の一覧（`SENDS`）に `unshift`・`prepend`・`insert` を足しただけ。
`harness/balas_hints.rb` から `unshift` の書き換えの案を消し、`tests/balas/many_problems.rb` の BalasRuby の外のメソッドを `rotate` に入れ替えた。

### Spinel との差

`tests/programs/array_unshift_float.rb` で CRuby・Spinel・意味論が一致した。途中で Spinel のバグを2つ見つけ、下書きにした（束 T23）。

- `reports/2026-12-04-uniq-block-int-float-key.md`（S）: `uniq` のブロックの値 1 と 1.0 を同じキーとみなし、要素が減る
  （`[1, 1.0].uniq { |x| x }` が `[1]`）。ブロックなしの `uniq`・`tally`・`group_by` は正しい
- `reports/2026-12-04-delete-mixed-return.md`（B）: Integer と Float が混ざった配列を引数で受けたメソッドの中の `delete` が、
  そのメソッドを Float の配列でも呼ぶと、等しかった要素（`1.0`）ではなく引数（`1`）を返す

回帰は `tests/programs/spinel_bug_uniq_block_int_float.rb`・`spinel_bug_delete_mixed_return.rb`。

## 一般の仕様（`UnshiftInsertLemmas.lean`）

- `arr_unshift_run`・`arr_prepend_run`・`arr_insert_run`・`arr_insert_none_run`、位置の補題 `arrInsertPos_*`、`arrInsertAt_le`
- `insertSortedL ns v`（`takeWhile (· < v) ++ [v] ++ dropWhile (· < v)`）: 小さい順の列に入れても小さい順（`insertSortedL_sorted`）、
  `v :: ns` の並べ替え（`insertSortedL_perm`）
- `hashKeyOk_float`・`eqlPlain_float`・`contains_map_float`: Float の配列の `-` の比べ方は、ビットの等しさ（`Float.Model` の `==` は
  IEEE 754 の比べ方なので、仕様では `decide (g = f)` を使う）
- `fEq`・`deleteEqE_floats`・`arr_delete_float_run`: NaN を含まない Float の配列の `delete(v)` は、`v` に `==` で等しい要素を取り除き、
  最後に取り除いた要素を返す

段階77 の `arr_uniq_call`・`arr_diff_run` は前提が `hashKeyOk`・`eqlPlain` なので、そのまま Float の配列に使える。

## 例

- `Specs/ArrayUnshiftFloat.lean`: `push_front_call`（`unshift`）、`insert_at_call`・`insert_at_small_call`（`insert` と IndexError）、
  `insert_sorted_call`（`while i < xs.length && xs[i] < v; i += 1; end; xs.insert(i, v)` が `insertSortedL` を書く。while の不変条件は
  「`i` から先を `< v` で落とした残りが、全体を落とした残りと同じ」）、`dedup_f_call`・`drop_f_call`・`remove_f_call`（Float の
  `uniq`・`-`・`delete`）、ファイル全体の出力（Float のキーの Hash・`tally`・`group_by`・ブロックつきの `uniq` を含む）は両モードで証明
- `Specs/ChunkErrMore.lean` の `short_prefix_call`: `xs.chunk { |x| x < 0 ? :_neg : x.even? }.take_while { |_k, v| v.size < 3 }` は、
  `xs` に負の数があれば、その前で閉じた区切りがどれも長さ3未満なら RuntimeError、そうでなければ例外にならずに先頭から続く長さ3未満の
  区切りの配列を返す（段階78 の `enumr_chunk_take_while_errStopsK` を使う、はじめてのメソッドの仕様）

## 段階78 の「次の候補」のうち、見送ったもの・不要になったもの

- **`drop_while` の同じ形**: `drop_while` はブロックが偽を返しても `break` せずに最後まで回るので、例外の前に止まることがない。
  段階76 の `enumr_drop_while_errW`・`enumr_chunk_drop_while_errK` はブロックの値の真偽をどちらも扱っていて、すでに一般の形になっている
- **`chunk_while`・`slice_when` の同じ形**: この2つにはキーがなく、予約された Symbol の例外が起きない。例外の前に止まる形を言うには、
  ブロック自身が例外を起こす場合の受け渡しの補題が新しく要るので、次の候補にした
- **状態を変えるブロックを渡す `uniq { ... }`**: Spinel は要素1つでもブロックを呼ぶ（段階77 の下書き T22）ので、差分テストに入れにくい。
  状態を変えるブロックの一般の仕様とあわせて次の候補にした
