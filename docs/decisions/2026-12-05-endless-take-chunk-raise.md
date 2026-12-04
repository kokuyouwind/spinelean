# 段階86: 終わりのない列の `take`・`find`・`take_while` と、`chunk` のブロックの例外（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階85 の「見送ったもの」から、
`PackUntilW` で示せる終わりのない列の `take(n)`・`find`・`take_while` と、段階80 から残っていた `chunk` のブロックが例外を起こす形を選んだ。
意味論（`Eval.lean`）と `harness/ast.rb` は変えていない。凍結した主張も変えていない。

## 何が足りなかったか

- 段階85 の `enumr_first_untilW` は `first` だけで、同じ本体（`enumTakeE`）の `take(n)` を述べていなかった
- `find`（`enumr_find_*`）と `take_while`（`enumr_take_while_endW`）の一般の仕様は `%each_pack` が値を `n` 個渡して終わる形
  （`PackStopsW`）だけを前提にしていた。終わりのない列は満たさない
- `chunk` のブロック（Proc）が途中で止まる形は、キーが予約された Symbol のときの RuntimeError（段階73、`chunkReservedError`）だけを
  扱っていた。ブロックの中の `raise` は述べていなかった

## 何を示したか

### 終わりのない列（`EndlessAseqLemmas.lean`・`EndlessTakeLemmas.lean`・`PartitionLemmas.lean`）

- `enumr_take_untilW`: `first(n)`・`take(n)`（`n ≥ 1`）の一般の仕様。`enumr_first_untilW` はその `first` の場合の系に、
  `enumr_aseq_inf_first` は `enumr_aseq_inf_take` の系にした（主張は変えていない）
- `enumr_find_endW`: Enumerator の `find` の一般の仕様。`PackStopsW` の形（見つからなければ nil）と `PackUntilW` の形
  （`N` 番目までに必ず見つかるなら、見つけた値）の2つを1本で示す
- `enumr_take_while_endW` に3つ目の終わり方を足した: `PackUntilW` の形で、`N` 番目までにブロックが偽を返すなら、そこまでの値の配列
  （既存の2つの結論はそのまま。使っていた `TakeWhileErrLemmas.lean` は `.2` を `.2.1` にしただけ）
- `enumr_aseq_inf_find`・`enumr_aseq_inf_take_while`: 終わりのない列 `a.step(nil, s)` の `find`・`take_while`

### `chunk` のブロックの例外（`ChunkPLemmas.lean`・`ChunkEachLemmas.lean`・`ChunkReservedLemmas.lean`）

- `ChunkStop`: `chunk` のブロックが値 `x` で止まる2つの形をまとめた述語。予約された Symbol を返す（RuntimeError）か、
  Proc の呼び出しが例外 `.exc cl msg rv` で止まる（出力は変えず、ヒープには足すだけ）
- `chunk_p_step_stop`・`arr_chunk_p_errStopsG`: 中心の繰り返し `%chunk_p` が `ChunkStop` で止まる形。段階73 の `arr_chunk_p_errStopsK` は
  `ChunkStop.reserved` を渡した系にした
- `arr_chunk_y_errStopsG`・`enumr_chunk_pack_errStopsG(F)`・`enumr_chunk_each_errStopsG`・`enumr_chunk_pack_errGF`・`enumr_chunk_map_errG`:
  受け渡しの段と `map`。それぞれ段階73・74 の `*K` 版はその系にした（主張は変えていない）

`ChunkStop` を新しい述語にしたのは、予約された Symbol の場合（Proc は値を返し、`%chunk_p` が例外にする）と `raise` の場合
（Proc の呼び出しそのものが例外）で、評価器の通る道が違うため。どちらも「その要素で `%chunk_p` が例外で止まる」ことしか
上の段は使わないので、要素1つぶんの補題 `chunk_p_step_stop` で2つを1つにした。

## 例（`tests/programs/endless_take.rb`・`Specs/EndlessTake.lean`）

- `take_k_call`: `a.step(nil, s).take(k)`（`k ≥ 1`）は `[a + i * s | i < k]` の新しい配列
- `next_multiple_call`: `a.step(nil, 1).find { |x| x % m == 0 }`（`m > 0`）は `a` 以上で最初の `m` の倍数
- `below_call`: `a.step(nil, s).take_while { |x| x < lim }` は `a + i * s < lim` が続くところまでの新しい配列
- `chunk_sizes_err`: `xs.chunk { |x| raise ArgumentError, "negative" if x < 0; x.even? }.map { |_k, v| v.size }` は、`xs` に負の数があれば
  ArgumentError で止まり、出力は変えない

ファイル全体の出力は両モードで証明。CRuby・Spinel・意味論で一致する。

## Spinel との差

`chunk` は区切りを先にまとめて作るので、例外の前に閉じた区切りをブロックに渡すかどうかが CRuby と違う。これは
`reports/2026-12-04-slice-when-eager-raise.md`（束 T24）と同じ原因なので、新しい下書きは作っていない。テストプログラムでは、
例外を起こすのをブロックの値を捨てる `map` だけにした（段階80 の `slice_raise_rotate.rb` と同じ）。

## 見送ったもの

- 状態を変える `uniq` のブロック、NaN・-0.0 の Hash のキー: 意味論の定義に手を入れる必要があり、この段階の範囲から外した
- `chunk` のブロックの例外を `to_a`・`select`・`partition` などへ広げること: `enumr_chunk_pack_errGF` から段階74・76 と同じ形で出せる。
  必要になったら足す
- Float が絡む終わりのない列（束 T26）と `first(0)`（段階85 と同じ理由）
