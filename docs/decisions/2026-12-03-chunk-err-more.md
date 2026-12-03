# 段階76: 予約された Symbol のキーの例外を `reject`・`each_with_index`・`take_while`・`drop_while` へ、`chunk_while`・`slice_when` の `each_with_index`（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階75 の「次の候補」のうち、
証明だけで足せる2つを選んだ。この2つについては意味論（`Eval.lean`）・`harness/ast.rb`・凍結した主張は変えていない
（同じ段階で Hash#== を意味論に足した。docs/decisions/2026-12-03-hash-eq.md）。

## 一般の仕様（`ChunkErrMoreLemmas.lean`）

段階73・74 の `enumr_map_errW`・`enumr_select_errW` などと同じ形の失敗版。証明は成功版（段階64〜68）の繰り返しの1回分を
そのまま使い、最後の `callBlockO_ok` を `callBlockO_exc` に替える。

- `enumr_reject_errW`: `enumr_reject_yieldsW` の失敗版
- `enumr_each_with_index_errW`: `enumr_each_with_index_yields`（段階74）の失敗版。ヒープは末尾に伸びるだけ（`ChunkErrW (fun _ => False)`）
- `enumr_take_while_errW`: `enumr_take_while_stopsW` の失敗版。止まるまでに渡された値でブロックの値がどれも truthy のとき
  （途中で `break` しないとき）だけを言う。途中で falsy になれば、`break` で `%each_pack` を抜けるので例外は起きないが、
  その形（`break` と例外の両方で止まりうる `%chunk_p`）は `arr_chunk_p_errK` と `arr_chunk_p_stopsK` を合わせた新しい繰り返しの
  補題が要るので見送った（次の候補）
- `enumr_drop_while_errW`: `enumr_drop_while_yieldsW` の失敗版（印 `d` つきの不変条件）

予約された Symbol のキーで止まる `chunk` の Enumerator の場合:

- `enumr_chunk_reject_errK`・`enumr_chunk_drop_while_errK`: 段階74 の `enumr_chunk_pack_errKF` を使う
- `enumr_chunk_take_while_errK`: 止まるまでに結果の配列に集めたのが閉じた区切りすべて（`RunsAtF`）であることまで言う
- `enumr_chunk_each_with_index_errK`: 段階73 の `enumr_chunk_pack_errK` を `W := fun _ => False` で使う。Spinel のモードでは要素の数が
  `2^63 - 1` より小さいことを前提にする（閉じた区切りの数は要素の数以下: `chunkAccK_length_le`）

## `chunk_while`・`slice_when` の Enumerator の `each_with_index`

- `enumr_slice_each_with_index_v`・`enumr_slice_each_with_index`: 段階74 の `enumr_each_with_index_yields` に、段階65・67 の
  `enumr_slice_pack_yieldsF_v`（`W := fun _ => False`）を渡す。区切りの数は要素の数以下（`sliceRuns_length_le`）

## 例

- `tests/programs/chunk_err_more.rb`（`Specs/ChunkErrMore.lean`）: `odd_runs`（`reject`）・`show_runs`（`each_with_index`）・
  `short_prefix`（`take_while`）・`drop_odd`（`drop_while`）は、負の数があれば RuntimeError で止まる。`odd_runs_err` で `reject` の
  場合を証明した。ファイル全体の出力（`program_output`）は両モードで証明。Spinel は予約された Symbol をふつうのキーとして扱う
  （`reports/2026-12-03-chunk-special-keys.md`）ので `# spinel-bug:` をつけた。CRuby と意味論は一致する
- `tests/programs/slice_index.rb`（`Specs/SliceIndex.lean`）: `show_steps`（`chunk_while`）・`show_rises`（`slice_when`）の
  `each_with_index`。CRuby・Spinel・意味論で一致する。ファイル全体の出力を両モードで証明

## 次の候補

- `take_while` で、例外の前にブロックが falsy を返して止まる場合（`break` と例外の両方で止まりうる繰り返しの補題）
- 予約された Symbol の例外を `chunk_while`・`slice_when` 以外の Enumerator の `with_index`・`each_slice` などへ
