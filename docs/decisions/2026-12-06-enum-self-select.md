# 段階110: Enumerator 自身を書き換えるブロックを渡す `select`・`reject`・`filter_map` と、段階108 の `diffs` の仕様（2026-12-06）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階109 の「次にやること」から選んだ。
意味論は変えていない。凍結した主張も、既存の補題の主張も変えていない（足したのは新しい定理と、既存の補題4本の証明の組み直しだけ）。

## Enumerator 自身を書き換えるブロックを渡す `select`・`reject`・`filter_map`

段階64・65 の `enumr_select_endW`・`enumr_reject_endW`・`enumr_filter_map_endW`（Enumerator の `select`・`reject`・`filter_map` の
一般の仕様）は、ブロックがヒープの末尾に足すだけの形だった。ブロックの中で同じ Enumerator の `next` を呼ぶと Enumerator の位置が
書き換わる。

```ruby
e = [3, -1, 4].each
e.select { |x| e.next > 0 }   # => [3, 4]
```

段階109 の `enumr_map_endWM` と同じ形で、ブロックが呼び出しの前からある番地 `W0` を書き換えてよく、`%each_pack` の約束ごと
（`ChunkYieldsW`・`ChunkErrW`）を呼ぶときの状態の前提 `P` つきで受け取る `enumr_select_endWM`・`enumr_reject_endWM`
（`lean/SpinelSem/EnumrSelectLemmas.lean`）と `enumr_filter_map_endWM`（`lean/SpinelSem/SliceMapLemmas.lean`）を足した。
もとの `*_endW` はその系として証明し直した（主張は同じ。`W0` を空、`P` を自明にしたもの）。証明は `*_endW` の証明を機械的に
書き換えたもの（ブロックの後のヒープを「末尾に足しただけ」から `HeapUpd W0` に、結果の配列の番地が `W0` に入らないことを
`hW0` から出す）。

配列の `each` の Enumerator への当てはめが `enumr_arr_select_mut`・`enumr_arr_reject_mut`・`enumr_arr_filter_map_mut`
（`lean/SpinelSem/EnumSelectMutLemmas.lean`）。`%each_pack` の約束ごとを出すところは段階109 の `enumr_arr_map_mut` と同じなので、
`arr_enum_packYieldsW`・`arrEnumRecv_of_append`（`lean/SpinelSem/EnumStopIterLemmas.lean`）に切り出し、`enumr_arr_map_mut` も
それを使う証明に組み直した（主張は同じ）。

## 仕様（`tests/programs/enum_self_select.rb`・`lean/SpinelSem/Specs/EnumSelfSelect.lean`）

CRuby・Spinel・意味論の出力が一致することを `bin/spinelean run` で確かめた。`i` 回目のブロックでは `next` の位置も `i` なので、
`e.next` は渡された要素と同じ値を返す。

- `pos_by_next_call`: `e.select { |x| e.next > 0 }` は正の要素の配列
- `nonpos_by_next_call`: `e.reject { |x| e.next > 0 }` は正でない要素の配列
- `twice_pos_call`: `e.filter_map { |x| y = e.next; x + y if x > 0 }` は正の要素の 2 倍の配列

テストプログラムを書くときに、`x + e.next if x > 0` と書くと正でない要素では `next` を呼ばないので位置がずれ、
`[3, -1, 4, 0, 5]` で `[6, 3, 9]` になることに気づいた（CRuby も Spinel も同じ）。このテストプログラムでは `next` を毎回呼ぶ形にした。

## 段階108 の `diffs`（`lean/SpinelSem/Specs/EnumStopIter.lean`）

`diffs(xs)` は先に1つ `next` してから（長さが 2 以上のときだけ）、`each` の中で外の変数 `i` が `n = xs.length - 1` より小さいときだけ
`e.next - x` を足す。`diffs_call` は、`diffs(xs)` が段階109 の `pair_diffs(xs)` と同じ値（となりどうしの差の配列
`diffsL xs (xs.length - 1)`）を返すことを示す。`each` は止まらないので段階108 の `arr_enum_chunkStopsW` を使う。
ブロックは外の変数 `i` を書き換えるので、不変条件は呼び出し元の変数の積み `frames` の先頭が `i` 回目の値になっていることを含める。
Enumerator の位置は「`i < n` なら `i + 1`」だけを持つ（最後の回は `next` を呼ばないので、位置は述べなくてよい）。

## 対象にしなかったもの

- 回数が `2^970` を越える `ruby_float_step`（段階104 の `|n| < 2^970` の前提を外す）
- 配列以外（Range・ArithmeticSequence・`with_index` など）の Enumerator の `next` を、同じ Enumerator の `select` などの中で呼ぶ形
- 条件によって `next` を呼ばない回があるブロック（上の `[6, 3, 9]` の形）の仕様。位置と渡された要素の関係を不変条件に入れれば示せる
