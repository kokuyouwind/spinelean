# 段階124: Enumerator を受け手にした、ブロックなしの Enumerable の呼び出し（2026-12-07）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階123 の次の候補の1つ目「Enumerator を受け手にした、
ブロックなしの Enumerable の呼び出し」を選んだ。凍結した主張は変えていない。

## CRuby 4.0.4 の挙動

Enumerator は Enumerable を include していて、`map`・`select`・`each_slice` などは Enumerable の本体（enum.c）が動く。ブロックなしで
呼ぶと、Array・Range・Hash と同じく `RETURN_SIZED_ENUMERATOR` で、受け手（Enumerator）とメソッドの名前と引数を覚えた Enumerator を返す。
大きさの関数は `enum_size`（受け手の `size`）、`each_slice` は `enum_each_slice_size`、`each_cons` は `enum_each_cons_size` で、段階123 の
`enumrPlainSizeE` がすでに受け手が Enumerator の形を数えている。

```ruby
p 3.times.each_slice(2).to_a        # [[0, 1], [2]]
p [1, 2, 3].each.map.class          # Enumerator
p 4.times.each_slice(2).map { |a| a.sum }  # [1, 5]
p 6.times.each_slice(2).each_slice(2).size # 2
```

## 意味論（`Eval.lean` の `enumrMethods`）

- Enumerator の Enumerable の本体にも、組み込みのクラスと同じ `enumrWrapM` をかけた。ブロックの要る本体のうち `enumrWrapNames` の名前
  （`map`・`collect`・`select`・`filter`・`find_all`・`reject`・`filter_map`・`flat_map`・`each_slice`・`each_cons`・`each_with_object`・
  `reverse_each`）は、ブロックなしなら Enumerator を作る（それまでは意味論の対象外）。`each_with_index` は Enumerator 自分のメソッド
  （段階105）が先に見つかるので変わらない
- 作った Enumerator の `each` は、段階50 からの `enumrCallE` で受け手の Enumerator のそのメソッドをブロックつきで呼ぶ。新しい評価の
  規則は要らない
- `next`・`peek`（`enumrNextOkE`）: Enumerator を受け手にした `each_slice`・`each_cons`・`reverse_each` の Enumerator は意味論の対象外にした。
  配列の `each_slice` と同じく、Fiber の中に組み立てかけの塊（`reverse_each` は `to_a` した配列）を持つので、`next` のたびに回し直す
  意味論は、あいだに配列を書き換えると CRuby と食い違いうる。受け手が Integer・Range のときは食い違わないが、受け手の Enumerator の
  元をたどる手間をかけずに、まとめて対象外にした（`3.times.each_slice(2).next` は対象外。Spinel は動く）

## 証明（`EnumrChainLemmas.lean`）

- `enumr_each_slice_enumr`・`enumr_each_cons_enumr`: ブロックなしの `e.each_slice(n)`・`e.each_cons(n)`（`e` は Enumerator、
  `0 < n < 2^62`）は、ヒープの末尾に、受け手 `e` とメソッドの名前と `n` を覚えた Enumerator を作る
- `enumr_slice_size_enumr`・`enumr_cons_size_enumr`: その Enumerator の `size` は、受け手の Enumerator の `size` が `m` なら
  `(m + (n - 1)).fdiv n`・`max (m + (1 - n)) 0`（受け手の `size` の値を前提に取るので、受け手が何の Enumerator でも使える）

## 仕様（`tests/programs/enumerator_chain_spec.rb`・`Specs/EnumeratorChainSpec.lean`）

- `pair_count_call`: `n.times.each_slice(2).size` は `(max n 0 + 1) / 2`
- `window_count_call`: `xs.each.each_cons(k).size` は `max (L + 1 - k) 0`

## 差分テスト

- `tests/programs/enumerator_chain.rb`: Integer・Array・Range・Hash の Enumerator を受け手にした、ブロックなしの `map`・`select`・
  `each_slice`・`each_cons`・`each_with_object`・`reverse_each` と、それに続く `to_a`・ブロックつきの呼び出し・`with_index`・`size`。
  CRuby・Spinel・意味論で一致する
- `tests/programs/enumerator_chain_more.rb`（`spinel-refuses`）: Spinel がコンパイルを断る、Enumerator の `each_with_index`・`each_slice`
  に続くブロックなしの `map`、Enumerator の `reject`、Enumerator の `map`・`select` の `size`、作ったあとに配列を書き換える形

## 対象にしなかったもの

- Enumerator を受け手にした `each_slice`・`each_cons`・`reverse_each` の Enumerator の `next`・`peek`（上）
- Integer の Range の `size`、回数が `2^970` を越える Float の `step`（段階123 から残るもの）
- Enumerator の `inspect`
