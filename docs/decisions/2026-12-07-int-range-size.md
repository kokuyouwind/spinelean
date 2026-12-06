# 段階125: Integer の Range の size（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階124 の次の候補3つ（Integer の Range の `size`、回数が
`2^970` を越える Float の `step`、Enumerator を受け手にした `each_slice` などの `next`）から、Integer の Range の `size` を選んだ。
ふつうに書く Ruby でいちばんよく出会う形で、段階99 から Float・端のない Range の `size` はあるのに Integer どうしの Range だけが
意味論の対象外だった。凍結した主張は変えていない。

## CRuby 4.0.4 の挙動

`range_size`（range.c）は、端がどちらも Integer なら `ruby_num_interval_step_size(b, e, 1, excl)` で要素の数を返す。空なら 0。
`count`（引数・ブロックなし）も同じ数になる。Spinel も同じ値を返す（`tests/programs/int_range_size.rb` で確かめた）。

```ruby
p (1..10).size   # 10
p (1...10).size  # 9
p (5..1).size    # 0
p (1..10).each_slice(3).size  # 4
```

## 意味論（`Eval.lean`）

- `evalSendMore` の Integer の Range の枝（`begin`・`end`・`exclude_end?`）に `size` を足し、`count` と同じ `rangeCountE` にした
  （Spinel モードで int64 を越える数は意味論の対象外。`count` と同じ）。`evalSend` の `match` に枝を足すと `BuiltinLemmas` の
  `simp [evalSend]` が whnf の上限に当たる（段階123）ので、`evalSendMore` の if に入れた
- 段階123 で Range の Enumerator の `size` のために置いた回り道 `enumrRangeSizeE`（端がどちらも Integer なら `count` を呼ぶ）を消し、
  `enumrRecvSizeE`・`rangeRevSizeE` は受け手の `size` をそのまま呼ぶようにした

## 証明（`RangeSizeLemmas.lean`）

- `evalSend_range_size`・`dispatch_range_size`: `(a..b).size` は、要素の数 `rangeSize a b x` がモードに収まれば、その数
- `rangeSize_eq`: `rangeSize a b x = max (最後の要素 - a + 1) 0`
- `enumr_size_range`: Range の `each`・`map`・`select` などの Enumerator の `size` は Range の要素の数
- `range_each_slice_enumr`・`enumr_slice_size_range`: ブロックなしの `(lo..up).each_slice(n)` は Enumerator を作り、その `size` は
  要素の数を `n` で割って切り上げた数

## 仕様（`tests/programs/int_range_size_spec.rb`・`Specs/IntRangeSizeSpec.lean`）

- `span_call`: `(a..b).size` は `max (b - a + 1) 0`
- `gap_call`: `(a...b).size` は `max (b - a) 0`
- `groups_call`: `(1..n).each_slice(k).size` は `(max n 0 + k - 1) / k`

## 差分テスト

- `tests/programs/int_range_size.rb`: 端を含む・含まない・空・負の端・`2^40` の端の `size` と、Range の `each`・`map`・`each_slice`・
  `each_cons`・`reverse_each` の Enumerator の `size`。CRuby・Spinel・意味論で一致する

## 対象にしなかったもの

- 回数が `2^970` を越える Float の `step`、Enumerator を受け手にした `each_slice`・`each_cons`・`reverse_each` の Enumerator の `next`
  （段階124 から残るもの）
