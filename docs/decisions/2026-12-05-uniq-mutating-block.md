# 段階90: 元の配列を書き換えるブロックを渡す `Array#uniq`（2026-12-05）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階89 の「次の候補」の先頭にあった
「ブロックが元の配列を書き換える `uniq`」を選んだ。
意味論（`Eval.lean`）と `harness/ast.rb` は変えていない。凍結した主張も変えていない。

## CRuby と意味論の挙動

CRuby 4.0.4 の `rb_ary_uniq` は、要素が2つ以上でブロックがあれば `ary_add_hash_by` で

```c
for (i = 0; i < RARRAY_LEN(ary); ++i) {
    VALUE v = rb_ary_elt(ary, i), k = rb_yield(v);
    rb_hash_add_new_element(hash, k, v);
}
```

と、毎回いまの長さと `i` 番目を読み直す。ブロックが元の配列を縮めれば早く終わり、伸ばせば足した要素もブロックに渡り、
まだ読んでいない位置を書き換えればその値を読む。

意味論の `uniq` は段階46 から `each` でブロックを呼んでおり、組み込みの `Array#each`（`blockLoop` と `arrNext`）も毎回いまの配列の
`i` 番目を読み直す。なので意味論は変えなくてよかった。足りなかったのは、元の配列が書き換わる場合の一般の仕様だけだった。
`tests/programs/uniq_mutating.rb` で CRuby・Spinel・意味論が一致することを確かめた。

## 何を示したか

- `NumMixLemmas.lean`: `blockLoop_arr_mut`・`each_arr_mut`。元の配列が書き換わりうる `Array#each`。`i < N` の回では不変条件
  `I i` のもとで配列の `i` 番目が `x` にあり、`I N` のもとで配列の長さが `N` 以下（そこで終わる）。段階50 の
  `blockLoop_arr_stops`・`each_arr_stops` はこの系にした（主張は変えていない）
- `ShiftUniqLemmas.lean`: `arr_uniq_blk_mut_inv`。`each` が `i` 番目に読む要素を `xs[i]` として与え、`J i` のもとで配列の `i` 番目が
  `xs[i]`、`J xs.length` のもとで長さが `xs.length` 以下なら、結果は `uniqKeysL xs (ks.map keyNorm)`。ブロックが書き換えてよい
  番地 `W` に元の配列を入れてよい。段階89 の `arr_uniq_blk_eql_inv` はこの系にした（主張は変えていない。`xs` をはじめの中身とし、
  元の配列は `W` の外なので書き換わらない）

## 例（`tests/programs/uniq_mutating.rb`・`Specs/UniqMutating.lean`）

- `uniq_pop_half`: `xs.uniq { |x| xs.pop; x }`。前から半分（切り上げ）だけを読み、元の配列には前から半分（切り捨て）が残る
- `uniq_grow`: 10 より小さい要素を読んだらその 10 倍を末尾に足す（足した要素もブロックに渡る）
- `uniq_shift`: 毎回先頭を取り除く（読む位置は進み、配列は前から縮む）
- `uniq_overwrite`: まだ読んでいない 1 番目を上書きする

メソッドの仕様 `uniq_pop_half_call` は、要素が2つ以上で `hashKeyOk` の配列 `xs`（長さ `n`）について、`uniq_pop_half(xs)` が前から
`(n + 1) / 2` 個の `uniqL` の新しい配列を返し、元の配列には前から `n / 2` 個が残り、出力は変えないことを示す。不変条件は
「`i` 番目を渡す前は配列が `xs.take (n - i)`」で、`i < n - i` のあいだ `i` 番目は `xs[i]`、`i = (n + 1) / 2` で長さ `n - i` が `i` 以下になる。
ファイル全体の出力は両モードで証明した。

## 見送ったもの

- 組み込みの Range・Hash と `include Enumerable` のクラスの状態を変えるブロックの `uniq`（受け手を書き換えたときの
  CRuby の挙動は種類ごとに違うので、別の段階で確かめる）
- `uniq_grow` のように伸びる配列の一般の形（長さが変わる列を `xs` に与えれば今の `arr_uniq_blk_mut_inv` で書けるが、メソッドの仕様は書いていない）

## Spinel との差

要素が1つ以下の配列では、Spinel はブロックを呼ぶ（段階77 の下書き `reports/2026-12-03-uniq-block-single.md`、束 T22）。
テストプログラムは要素が2つ以上の配列だけを使った。元の配列を書き換える場合の差は見つからなかった。
