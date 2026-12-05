# 段階92: ブロックが受け手そのものを書き換える Hash・`include Enumerable` の `uniq`（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階91 の次の候補に残っていた
「ブロックが受け手そのものを書き換える Range・Hash・`include Enumerable` の `uniq`」を選んだ。
調べる途中で意味論の誤り（例外で抜けたときに呼び出し元の変数の書き換えが消える）を見つけたので、あわせて直した。凍結した主張は変えていない。

## CRuby の挙動（4.0.4 で確かめた）

- **Range**: 凍結されていて書き換えられない。新しく示すものはない（段階91 の `range_uniq_blk_inv` がそのまま当てはまる）
- **Hash**: `Enumerable#uniq` は `each`（`st_foreach`）でブロックを呼ぶ。`each` は回ごとにいまの組を読み直すので、
  ブロックがまだ読んでいない組の値を書き換えると、書き換えた値を読む。いま読んでいる組の書き換えは、渡した組の配列 `[k, v]` には効かない
- **Hash に新しいキーを足す**: `each` の間は RuntimeError（can't add a new key into hash during iteration）。例外で抜けると
  `each` の数は戻るので、そのあとは足せる。意味論は段階17 から `hashIterAddError` で同じ挙動
- **Hash#delete**: `each` の間に消すと、CRuby は消した位置によって組を読み飛ばす。意味論では段階17 から対象外のまま（今回も足さない）
- **`include Enumerable`**: `def each = @xs.each { |x| yield x }` の形では、ブロックが `@xs` を書き換えると組み込みの `Array#each` が
  長さを読み直す（段階90 と同じ）。`pop` で縮めれば早く終わり、`push` で伸ばせば足した要素も渡る

## Spinel の挙動（固定版）

Hash と `include Enumerable` のクラスの `uniq { ... }` は、ブロックを呼ぶ前に要素を全部読む。書き換えた値が見えず、
新しいキーを足しても RuntimeError にならない（Hash に足されたまま終わる）。下書き `reports/2026-12-05-enum-uniq-reads-first.md`（束 T10）。
テスト `tests/programs/uniq_receiver_mut.rb` は `# spinel-bug:` の印をつけ、CRuby と意味論が一致することを確かめる。

なお、Spinel で `h.map { |k, v| h[k + 100] = v }` のようにキーを足し続けるプログラムは終わらずにメモリを使い切った。
テストには入れていない（同じ下書きに書いた）。

## 意味論の修正: 例外で抜けたときの `frames`

ブロックが例外を起こしたとき、`blockO`（組み込みの繰り返しが呼ぶブロック）・`yieldBlkO`（`yield` で呼ばれるブロック）・
`popFrameSt`（ブロックを渡した呼び出しから例外で抜ける）は、`frames` を入ったときのものに戻していた。そのため、
Enumerable の本体（`group_by`・`find`・`min_by`・`uniq`。本体が Ruby で書かれていて中で `yield` する）や、
`@xs.each { |x| yield x }` の形の `each` に渡したブロックが、例外の前に書き換えた呼び出し元の変数が消えていた。

```ruby
calls = 0
begin
  [1, 2, 3].group_by { |x| calls += 1; raise "stop" if calls == 2; x }
rescue RuntimeError
end
p calls   # CRuby・Spinel: 2、段階91 までの意味論: 0
```

直し方: 例外のときも `frames` は本体の後のものを残す（`popFrameSt` は積んだ1つを取り除いた残り）。本体の中の呼び出しは
例外のときもそれぞれ積んだ分を戻すので、長さは入ったときと同じになる。回帰テストは `tests/programs/block_exc_outer_vars.rb`
（`group_by`・`find`・`min_by` と、`include Enumerable` の `each`・`map`）。

この修正で、ブロックを走らせる等式の補題のうち例外の場合の形が変わった（`docs/trust-boundary/statement-history.md`）。
`BlockRunOk`（ブロックの本体がよく振る舞う）と `loop` の一般の仕様では、例外で終わる場合に「`frames` が変わらない」ことを前提に足した。
前提を足すのは弱める方向なので、PR の「定理の主張の変更」節に書いてユーザーの承認を待つ。`tame` な本体ではこの前提は自動で示せる
（`blockRunOk_of_tame`）ので、それを使う定理（`Specs.IntTimes` の `int_times_eq_times_tame` など）の主張は変わらない。

## 何を示したか

- `each_assoc_mut`・`blockLoop_assoc_mut`（RangeHashFindLemmas.lean）: ブロックが Hash の値を書き換えてよい `%each_assoc` の一般の仕様。
  `i` 番目を読むときのいまの組が `es[i]` であることを不変条件から言う。段階57 の `each_assoc_stops`・`blockLoop_assoc_stops` はその系
- `uniq_blk_step_exc`（ShiftUniqLemmas.lean）: `uniq` の本体の1歩で、ブロックが例外を起こせば本体も同じ例外で止まる
- `hash_uniq_blk_end`（UniqEnumLemmas.lean）: ブロックが Hash の値を書き換え、例外で止まってもよい Hash#uniq の一般の仕様。
  正常に終われば段階91 と同じ結果、例外なら同じ例外で止まり `Q` が成り立つ。`hash_uniq_blk_mut_inv`（例外なし）と
  段階91 の `hash_uniq_blk_inv` はその系
- `EachYieldsMW` と `enum_uniq_blk_mut_inv`: `each` が受け手のいまの中身を読み直す形の約束と、それを使う `include Enumerable` の `uniq`。
  段階91 の `EachYieldsW`・`enum_uniq_blk_inv` はその系
- `Specs.UniqReceiverMut.hash_uniq_raise_call`: 1回目のブロックで新しいキーを足すと、`uniq` は RuntimeError で止まり、出力と Hash は元のまま
- ファイル全体の出力は両モードで証明（`program_output`）

## 見送ったもの

- `bag_uniq_pop` など `include Enumerable` のクラスのメソッドの仕様（`Bag#each` が `EachYieldsMW` を満たすことの証明が要る。
  全体の出力の定理では値を確かめた）
- `each` の間の Hash#delete（意味論の対象外のまま）
- ブロックなしの Range・Hash・`include Enumerable` の `uniq`、Float のキーの `tally`・`group_by`
