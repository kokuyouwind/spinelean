# Enumerator::Lazy と min_by(n)・max_by(n)（2026-12-15）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の続きで、
docs/coverage/features.md の数え方の直し（2026-12-15-range-cycle-slice.md）で新しく見えた Enumerable の未対応から、`lazy` と
`min_by(n)`・`max_by(n)` を選んだ。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。
意味論の根っこ（`eval`・`Value`・`HeapObj`）は変えず、Enumerable の本体と内部の配列のメソッドだけを足した。

## Enumerator::Lazy

CRuby 4.0.4 の `x.lazy` は `Enumerator::Lazy` を返し、`map { }`・`select { }`・`take(n)` などは段を足した Lazy を返す。`first(n)`・
`to_a`・`force` などで回すと、要素を1つずつ全部の段に通す（段のブロックは Proc にして覚える）。そのため、ブロックを呼ぶ順は
「1つ目の要素で map・select、2つ目の要素で map・select …」になり、`first(n)` は n 個目で止まる（終わりのない Range も回せる）。

意味論の Lazy は、新しいクラスを足さずに、内部の配列 `[前の段, :段の名前, 引数]` を受け手にした Enumerator（覚えるメソッドは
`%lazy_y`）にした。`harness/ast.rb` は次の形だけを読む（信頼する基盤）。

- `x.lazy` から始まり、段（`map`・`collect`・`select`・`filter`・`find_all`・`reject`・`filter_map`・`take_while`・`drop_while`・
  `flat_map`・`collect_concat` のブロックか `&:sym`、`take(n)`・`drop(n)`、`compact`）を0個以上つなげ、すぐにその場で回すメソッド
  （`to_a`・`force`・`first`・`include?`・`member?`・`count`・`sum`・`min`・`max`・`sort`・`sort_by`・`inject`・`reduce`・`find`・
  `detect`・`find_index`・`any?`・`all?`・`none?`・`tally`・`group_by`・`partition`・`min_by`・`max_by`）を呼ぶ形
- 段は `[前の段, :名前, 引数].%lazy_e`（`lazy` そのものは `[x, nil, nil].%lazy_e`）。ブロックは Proc にする（本体の break・return は
  読まない。CRuby では Proc から抜けるので LocalJumpError、Spinel はコンパイルを拒む）。`force` は `to_a` と同じ
- それ以外（Lazy を変数に入れる、`each`・`with_index`・`uniq`・`zip`・`eager` などを続ける）は読まない。Lazy が Ruby の値として
  外に出ないので、意味論の Enumerator の Enumerable の本体（Lazy にしない）を Lazy に呼ぶことがない

意味論（`lazyMethods`）:

- `%lazy_e` は段を作るときの検査をする。`take`・`drop` の負の n は ArgumentError（`attempt to take negative size`）、Integer でない
  n は対象外。`lazy` の元は Array・Range・Hash・Enumerator だけ（ほかは対象外）
- `%lazy_y { |v| }` は前の段を `each` で回し、段の名前どおりに覚えた Proc を呼んで次へ渡す。CRuby の `lazy_map_proc` などと同じ手順:
  `take_while` は偽で止める、`drop_while` は偽になってから Proc を呼ばない、`take(n)` は n 個目を渡したところで止め、0 なら前の段を
  回さない、`flat_map` は配列なら要素を1つずつ（Enumerator なら対象外。CRuby は `force` を持つものを回すが、意味論の Enumerator と
  Lazy を見分けない）
- `lazy` の元が値を2つ渡す Enumerator（`each_with_index` など）なら対象外にする。CRuby の Lazy は2つの値を配列にまとめて段の
  あいだを渡し、Proc には分けて渡し、`to_a` はまとめた配列を集める。意味論の段は値を1つずつ渡すので、この形をたどらない

## min_by(n)・max_by(n)

CRuby の `rb_nmin_run` は、要素を回す前に n を調べ（負なら ArgumentError `negative size (n)`、0 なら回さずに空の配列）、ブロックの値を
キーにして n の4倍まで組をため、あふれたら `nmin_filter` で半分に絞り、最後に `ruby_qsort` で並べる。キーが等しい要素の順は
qsort の実装（プラットフォーム）で変わるので、意味論はキーがどれも違う Integer か、どれも違う String のとき（`sort_by` と同じ
`sortByKeys`）だけ扱う。そのときの値はキーで並べた最初の n 個（`max_by` は大きい順）。n が 2^16 以上なら対象外（n の4倍の組の場所を
先に取るので NoMemoryError になりうる）。

ブロックなしの `min_by`・`max_by`（n つきも）は、`min_by` と n を覚えた Enumerator（`enumrWrapNames`・`enumrKinds`）。その `each { }` は
`min_by(n) { }` と同じで、値はブロックの値をキーにした結果。

ただし `x.min_by(n).to_a` は、`to_a` のブロックの値（CRuby では nil）がキーになり、どれも等しいので上の範囲に入らない。CRuby の `to_a` は
その結果を捨てて要素だけを集めるので、`harness/ast.rb` がこの形を内部の配列のメソッド `[x, n, nil].%by_n_to_a`（`max_by` は `[x, n, :max_by]`） に読む（n の検査は
`min_by(n)` と同じ。x が Enumerator なら値をまとめて集める）。

## 入れなかったもの

- Lazy を変数に入れる形、Lazy の `each`・`with_index`・`each_with_index`・`uniq`・`zip`・`grep`・`chunk_while`・`slice_when`・`eager`・
  `next`・`size`・`inspect`（`harness/ast.rb` が読まない）
- キーが等しい要素のある `min_by(n)`・`max_by(n)`、Float のキー
- Struct・Set・include Enumerable のクラスのブロックなしの `min_by(n)`（Enumerator にする表を通らない）

## Spinel との差（固定版）

- Lazy の `take(-1)` を空、`drop(-1)` を全部にする。`find_all(&:sym)` の段が nil。map のブロックの `next v` でその要素を落とす
  （下書き reports/2026-12-15-lazy-chain.md。tests/programs/enumerator_lazy_spinel_bugs.rb）
- ブロックなしの `min_by(n)` の Enumerator を回すと n を見ない（`min_by(0).to_a` が全部、`max_by(-2).to_a` が例外にならない。
  下書き reports/2026-12-15-min-by-count-enumerator.md。tests/programs/min_by_count_spinel_bugs.rb）
- 段のない `x.lazy.first`、Lazy の `find`・`detect`・`find_index`、Lazy の `each` をコンパイルで断る
