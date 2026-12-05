# 段階103: 終わりのない列の `with_index(offset)`・`first(0)` と Float の終わりのない `step`（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階102 の「次にやること」から選んだ。
凍結した主張も、既存の補題の主張も変えていない。

## 意味論の変更: `with_index` の Enumerator の `each`

`[1, 2, 3].map.with_index(1)` のようなブロックなしの `with_index(offset)` は、これまでも Enumerator を返し、`next`・`first(n)` は
CRuby と一致していた。その Enumerator にブロックを渡す `each` だけが、`enumrCallE` の値を使うメソッドの検査で意味論の対象外になっていた。

- `enumrCallE` で、`%each_pack` を経由しない `with_index` の `each` を、受け手の Enumerator の `%with_index_each(offset)` に渡す
- `%with_index_each`（`enumrOwnMethods`）は、元のメソッドがブロックの値を使うもの（`enumrValueKinds`。`map` など）なら意味論の対象外、
  そうでなければ `each_with_index` と同じ本体 `enumrWithIndexE` を `offset` から数える形で使う
- 元のメソッドがブロックの値を使う形（`[1, 2, 3].map.with_index(1).each { ... }`）は、Spinel が CRuby と違う値を返すので
  （下記）、差分テストで固められるまで意味論の対象外のままにした

## 補題

- `wi_core_untilW`（`lean/SpinelSem/EndlessIndexLemmas.lean`）: `each_with_index` と `with_index` の本体に共通する繰り返し。
  `%each_pack` が自分では終わらない形（`PackUntilW`）で、添字を `o + i` から数える。段階102 の `enumr_each_with_index_untilW` は
  これを `o = 0` で使う形に証明を書き直した（主張は同じ）
- `enumr_with_index_untilW`・`enumr_wi_each_untilW`（`lean/SpinelSem/EndlessWithIndexLemmas.lean`）: ブロックつきの `with_index(o)` と、
  ブロックなしの `with_index(o)` の Enumerator の `each`。利用者のブロックが遅くとも `N` 番目で `break w` すれば、その `brkOut` を返す
- `enumr_aseq_inf_with_index`・`enumr_aseq_inf_wi_each`: 終わりのない ArithmeticSequence の当てはめ
- `enumr_first_zero`: `first(0)`・`take(0)` は `%each_pack` を呼ばずに空の新しい配列を返す（終わりのない列でも止まる）
- `blockLoop_endless_stops_le`（`lean/SpinelSem/EndlessStepLemmas.lean`）: 次の値を返す関数が `N` 番目まで決まっていればよい形。
  段階84 の `blockLoop_endless_stops` はその系にした（主張は同じ）

## Float の終わりのない `step`

`1.0.step(nil, 0.5) { ... }` は、終わりを `+Infinity`（幅が負なら `-Infinity`）にした `ruby_float_step` になる（`numStepO`）。
`float_step_inf_breaks`（`lean/SpinelSem/FloatEndlessStepLemmas.lean`）は、ブロックが `N` 番目までに `break` すれば、渡す値は
`i * u + b`（`fstepInfVal`）で、`break` の値を返すことを示す。

次の2つは前提に残した:

- `hsz`: `floatStepSize a ±Infinity u false = Infinity`（回数が無限になる）
- `hidx`: `i ≤ N` の `intToFloat i` が `Infinity` より小さい

どちらも具体的な値では `decide` で閉じるが、一般には `Float.Model` の丸め（`ofInt` が有限になること）の解析が要る。
具体的なプログラムの仕様（`Specs/EndlessWithIndex.lean` の `float_over_call`・`float_under_call`）では、具体的な値で閉じた。

## ハーネス: Spinel の実行のメモリの上限

Spinel は終わりのない ArithmeticSequence を配列で作るので（`reports/2026-12-04-arith-seq-array.md`）、`with_index` を渡すと
メモリを使い切る。差分テストの途中でコンテナが止まったので、`harness/runners.rb` の `run` に `mem:` を足し、Spinel で作った
実行ファイルを `rlimit_as`（既定 4 GiB、環境変数 `SPINEL_RUN_MEM`）で動かすようにした。上限を越えると異常終了になり、
`spinel-bug` の印のあるプログラムとして扱われる。

## Spinel との違い

- 終わりのない ArithmeticSequence の `with_index`・`each_with_index` は、Spinel ではメモリを使い切る。有限の ArithmeticSequence の
  `with_index` は NoMethodError（`reports/2026-12-04-arith-seq-array.md` に追記）
- `[1, 2, 3].map.with_index(1).each { |x, i| x * i }` は、CRuby では `[1, 4, 9]`、Spinel では `[1, 2, 3]`
  （`reports/2026-12-05-with-index-enumerator-each-value.md`。新しい下書き）

`tests/programs/endless_with_index.rb` は CRuby と意味論（両モード）で一致し、Spinel は上のバグの印（`spinel-bug`）で扱う。

## 残したこと

- `kth_value`（`a.step(nil, s).with_index.first(k)` の最後）の仕様は書いていない（`first(n)` の一般の仕様の当てはめで書ける見込み）
- `intToFloat i` が有限であることの一般の証明（上の `hidx`・`hsz`）
- Integer の受け手で Float の幅の終わりのない `step`（`1.step(nil, 0.5)`）の補題
- 元のメソッドがブロックの値を使う `with_index` の Enumerator の `each`（`map.with_index(1).each`）
