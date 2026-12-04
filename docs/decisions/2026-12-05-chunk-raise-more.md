# 段階87: `chunk` のブロックの例外を `to_a`・`select`・`partition` などへ広げる（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階86 の「見送ったもの」にあった
「`chunk` のブロックの例外を `to_a`・`select`・`partition` などへ広げること」を選んだ。
意味論（`Eval.lean`）と `harness/ast.rb` は変えていない。凍結した主張も変えていない。

## 何が足りなかったか

段階86 で `chunk` のブロック（Proc）がある要素で止まる2つの形（予約された Symbol のキー、ブロックの中の `raise`）を `ChunkStop` に
まとめたが、それを使う Enumerator のメソッドは `map`（`enumr_chunk_map_errG`）だけだった。段階74・76・78 の
`to_a`・`select`・`filter_map`・`partition`・`reject`・`each_with_index`・`take_while`・`drop_while` は、予約された Symbol の場合
（`*_errK`）しか述べていなかった。

## 何を示したか（`ChunkKeyIndexLemmas.lean`・`ChunkErrMoreLemmas.lean`・`TakeWhileErrLemmas.lean`・`ChunkEachLemmas.lean`）

- `enumr_chunk_pack_errG`: `%each_pack` が `ChunkStop` で止まる形の、ブロックが `break` しない版（書き換えてよい番地 `W` は自由）。
  `partition`（結果の配列を2つ作る）と `each_with_index`（書き換えない）が使う
- `enumr_chunk_to_a_errG`・`enumr_chunk_select_errG`・`enumr_chunk_filter_map_errG`・`enumr_chunk_partition_errG`・
  `enumr_chunk_reject_errG`・`enumr_chunk_each_with_index_errG`・`enumr_chunk_take_while_errG`・`enumr_chunk_drop_while_errG`・
  `enumr_chunk_take_while_errStopsG`: 止まる理由を `ChunkStop` にして、例外を `.exc cl msg rv` にした形
- 段階73〜78 の `*_errK` 版（と `enumr_chunk_pack_errK`）は、`ChunkStop.reserved` を渡した系にした（名前と主張は変えていない）

証明は `*_errK` の本体の `enumr_chunk_pack_errKF` を `enumr_chunk_pack_errGF` に取りかえただけで、新しい場合分けはない。
9本を手で書き写さず、`*_errK` から `*_errG` と系を作る小さなスクリプトで書き換えた（どの本も、キーの前提 `hkeyr`・`hr` を
`hstop` に置きかえ、`chunkReservedError` を `.exc cl msg rv` にする同じ変換）。

## 例（`tests/programs/chunk_raise.rb`・`Specs/ChunkRaise.lean`）

ブロックは段階86 と同じ `{ |x| raise ArgumentError, "negative" if x < 0; x.even? }`。

- `runs_err`: `e = xs.chunk { ... }; e.to_a` は、`xs` に負の数があれば ArgumentError で止まり、出力は変えない
- `even_runs_err`: `xs.chunk { ... }.select { |k, _v| k }` も同じ
- `split_runs_err`: `xs.chunk { ... }.partition { |k, _v| k }` も同じ
- 3つの共通の前提（最初の負の数より前のキーと、その数で止まること）は `ck_facts` に1回だけ書いた

`xs.chunk { ... }.to_a` とすぐに書くと、`harness/ast.rb` は段階48 の読み替えで区切りを先に作る `%chunk` に読むので、
`to_a` の例は Enumerator を変数に入れてから回す形にした（段階74 の `runs_of` と同じ）。ファイル全体の出力は両モードで証明。
CRuby・Spinel・意味論で一致する。

## Spinel との差

段階86 と同じく、Spinel は区切りを先にまとめて作るので、例外の前に閉じた区切りをブロックに渡すかどうかが CRuby と違う
（`reports/2026-12-04-slice-when-eager-raise.md`、束 T24）。テストプログラムの `select`・`partition` のブロックは出力を変えない形にした。
新しい下書きは作っていない。

## 見送ったもの

- 段階48 の読み替え `%chunk`（`xs.chunk { ... }.to_a`）のブロックが例外を起こす形の一般の仕様。差分テストと全体の出力の定理で
  確かめるだけにした
- 状態を変える `uniq` のブロック、NaN・-0.0 の Hash のキー: 意味論の定義に手を入れる必要があり、この段階の範囲から外した
- Float が絡む終わりのない列（束 T26）と `first(0)`
