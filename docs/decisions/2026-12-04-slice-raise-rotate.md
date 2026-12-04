# 段階80: chunk_while・slice_when のブロックが例外で止まる形と、Array#rotate・rotate! を入れる（2026-12-04）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階79 の「次の候補」から、
「`chunk_while`・`slice_when` の例外の前に止まる形」と、段階79 で BalasRuby の外の例に使っていた `rotate` を選んだ。
凍結した主張は変えていない。

## 意味論の変更（`Eval.lean`）

- **`rotate`・`rotate(n)`**（`rb_ary_rotate_m`）: 新しい配列 `arrRotate xs n`（空なら空、そうでなければ
  `drop (n mod 長さ) ++ take (n mod 長さ)`。Ruby の `%` と同じく、負の `n` も 0 以上 長さ未満にそろえる）を返す
- **`rotate!`・`rotate!(n)`**（`rb_ary_rotate_bang`）: 同じ列をその番地に書き、配列そのものを返す
- `n` が int64 の外なら RangeError（`bignum too big to convert into 'long'`。`NUM2LONG` と同じ）。Spinel モードでは Integer が
  int64 に収まるので起きない

`chunk_while`・`slice_when` の意味論は変えていない。段階61 の意味論はすでに、ブロック（Proc）が例外を起こしたらそこで止まり、
それまでに閉じた区切りを先に渡す形（CRuby の `slicewhen_ii` と同じ）になっていた。足したのはそれを言う補題。

`harness/ast.rb`（信頼する基盤）は、組み込みのメソッドの名前の一覧（`SENDS`）に `rotate`・`rotate!` を足しただけ。
`tests/balas/many_problems.rb` の BalasRuby の外のメソッドの例を `compact` に入れ替えた。

## 一般の仕様

### 区切りの中心の繰り返しの一般形（`SliceEachLemmas.lean` の `arr_slice_p_core`）

段階61 の `arr_slice_p_stopsF_v`（最後まで回るか `break` で止まる）を、「先頭 `m` 個まではブロックが値を返し、`m` 番目で
例外を起こす」場合まで含む形に一般化した。結論は3通り（最後まで回る・`m` 番目の例外で止まる・`break` で止まる）。
`arr_slice_p_stopsF_v` は主張を変えずに、この系として証明し直した。区切りのモデルには途中までの区切りの補題
（`sliceAcc_take_cur`・`sliceAcc_take_zero`・`sliceAcc_take_acc_mono`、`SliceModel.lean`）を足した。

### ブロックが例外を起こす形の受け渡し（`SliceErrLemmas.lean`）

- `SliceProcErr`: ブロック（Proc）が先頭 `m` 個では真偽の値を返し、`m` 番目（`0 < m < 長さ`）で例外を起こし、出力を変えないこと
- `arr_slice_p_errStopsF_v`・`arr_slice_y_errStopsF_v`・`enumr_slice_pack_errStopsF_v`・`enumr_slice_each_errStopsF_v`:
  break と例外の両方で止まりうる受け渡し（`ChunkErrStopsW`）を、中心の繰り返しから Enumerator の `each` まで重ねる
- `enumr_slice_packErrF_v`: 例外で止まる受け渡し（`ChunkErrW`）。渡すのは先頭 `m` 個で閉じた区切り
- `enumr_slice_map_err`: 段階73 の `enumr_map_errW` から、`chunk_while`・`slice_when` の Enumerator の `map` が例外で止まる仕様

### rotate（`RotateLemmas.lean`）

- `arr_rotate_run`・`arr_rotate_n_run`・`arr_rotate_big`・`arr_rotate_bang_run`・`arr_rotate_bang_n_run`
- `arrRotate` の性質: 長さ（`arrRotate_length`）、並べ替え（`arrRotate_perm`）、`i` 番目は元の `(i + n) mod 長さ` 番目
  （`arrRotate_getElem`）、`arrRotate xs 0 = xs`、`arrRotate (arrRotate xs a) b = arrRotate xs (a + b)`、`n` と `-n` で元に戻る（`arrRotate_neg`）

## 例（`tests/programs/slice_raise_rotate.rb`、`Specs/SliceRaise.lean`）

- `run_sizes_call`: 要素がどれも 0 以上なら、`xs.chunk_while { |a, b| raise ... if b < 0; a <= b }.map { |r| r.size }` は
  `sliceRuns (sliceCut true srLe) xs` の長さの列
- `run_sizes_raise`: 先頭でない `m` 番目の要素が負で手前が 0 以上なら ArgumentError で止まる（出力は変えない）
- `turn_call`・`turn_spec`・`turn_back_call`: `xs.rotate(k)` は `arrRotate`、`ys = xs.rotate(k); ys.rotate!(-k); ys` は `xs` と同じ中身
- ファイル全体の出力は両モードで証明（生成部分）

## Spinel との差

`tests/programs/slice_raise_rotate.rb` は CRuby・Spinel・意味論が一致した。ブロックが例外を起こす形を Spinel で試したところ、
Spinel の `chunk`・`chunk_while`・`slice_when` は区切りを先に全部作ってから渡すので、例外や `break` の前に閉じた区切りを渡さず、
ブロックを呼ぶ回数も違った。下書き `reports/2026-12-04-slice-when-eager-raise.md`（束 T24、S）、回帰は
`tests/programs/spinel_bug_slice_when_eager_raise.rb`。テストプログラムで例外を起こすのは、ブロックの値を捨てる `map` だけにした。

## ハーネス

`harness/compare.rb` の CRuby・Spinel・意味論の実行に時間の上限をつけた（`COMPARE_RUN_TIMEOUT` 既定 120 秒、Lean は
`COMPARE_LEAN_TIMEOUT` 既定 600 秒。Spinel のコンパイルにも）。検証・リファクタ（2026-12-04）で見つけた「止まらないプログラムで
make check が終わらない」問題への対処。

## 見送ったもの

- **`chunk` の同じ形**（キーを返すブロックが例外を起こす）: 区切りのモデルが `chunkRunsK` で別なので、次の候補にした
- **`rotate` の引数が Integer 以外**（Float など）: `NUM2LONG` は Float を切り捨てるが、意味論は Integer の引数だけを扱い、ほかは意味論の対象外にした
