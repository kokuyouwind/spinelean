# 段階50: Enumerator・chunk・Integer と Float の混ざった配列の min・max・sort（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階48・49 の「次の候補」から、
Enumerator（ブロックが要る組み込みのメソッドをブロックなしで呼んだ形と `with_index`）、`chunk`、Integer と Float の混ざった配列の
`min`・`max`・`sort` を入れ、途中で止まる組み込みの `Array#each` の補題を足した。手順は CRuby の enumerator.c（`enumerator_each`・
`enumerator_with_index`）・enum.c（`chunk_ii`・`rb_enum_values_pack`）・array.c（`ary_min_generic` など）に合わせ（このスレッドではソースを取り寄せず、
知っている手順を CRuby 4.0.4 の実行で確かめた）、CRuby と Spinel（固定したタグ）で出力が一致することを先に確かめた。

## 入れたもの

- **Enumerator**（`Eval.lean` の「Enumerator（段階50）」）: ヒープのオブジェクト（クラス `Enumerator`、インスタンス変数 `@%recv`・`@%meth`・`@%arg`）で、
  メソッドは組み込みのクラスの Enumerable の本体と同じ表（`builtinEnumTable`）に意味論の式で書く。新しい評価の規則と `Expr` の構成子は足していない
  - 作る: Array・Range の `each`・`map`・`select`・`filter`・`reject`・`each_with_index`・`each_slice(n)`・`each_cons(n)`・`each_with_object(m)`・
    `collect`・`find_all`・`filter_map`・`flat_map`（Range・Hash は Enumerable の本体のあるもの）、Hash の `each`（組の配列を渡す `%each_assoc` を覚える）、
    Integer の `times`・`upto(m)`・`downto(m)`、String の `each_char`、Enumerator の `with_index`。どれもブロックなしで呼んだとき
  - `each { ... }`: 覚えたメソッドに、受けた値を `yield` するブロックを渡す（`enumrEachE`。値が2つのもの、`each_with_index` などは2つのまま）
  - `with_index(offset)`・`each_with_index`: 元のメソッドに渡すブロックの中で添字を数え、`yield(値, 添字)` の値を元のメソッドに返す。
    だから `map.with_index { ... }` は値を集めた配列、`select.with_index { ... }` は選んだ要素になる
  - Enumerable のメソッド（`map`・`to_a`・`first`・`select`・`each_slice`・`sort_by`・`zip` など）は、段階44〜48 の本体の `self.each` を
    `self.%each_pack` にしたもの。`%each_pack` は値が2つのものを配列1つにまとめて渡す（`rb_enum_values_pack`。`each_with_index.map { |x, i| ... }` の
    `|x, i|` は段階48 の分解で受ける）
  - Enumerable の本体のうち `enumNeedBlockE` で始まるもの（と `each_slice`・`each_cons` の大きさの検査のあと）は、組み込みのクラスでは
    ブロックなしなら Enumerator を返す（`Expr.withEnumr`）
- **`chunk`**（`enumChunkE`。内部の名前 `%chunk`）: `chunk_ii` と同じ手順。nil と `:_separator` は要素を捨て、`:_alone` は1つだけの区切り、
  ほかの `_` で始まる Symbol は RuntimeError。キーの比べ方は `rb_equal`（`opCall .eq`）
- **Integer と Float の混ざった配列の `min`・`max`・`sort`**（`numOrd`・`numsPick`・`numSort`）: Integer と Float を正確に比べ（`cmpIntFloat`）、
  「真に小さい（大きい）ときだけ入れ替える」。`sort` は挿入ソート
- `harness/ast.rb`: `x.chunk { ... }.to_a` を `x.%chunk { ... }` に読む（段階48 の `chunk_while` と同じ。信頼する基盤）。ブロックなしの
  `each`・`times`・`upto`・`downto`・`each_char`・`with_index` を組み込みのメソッドの呼び出しとして読み、ブロックつきの `with_index(offset)` を読む。
  `Enumerator.new` は読まない。`is_a?(Enumerator)` を読む
- `Integer` の `times`・`upto`・`downto`、`String` の `each_char` は、ブロックなしの呼び出しが開いたクラスのメソッドと同じ道を通るように、
  組み込みのメソッドの名前の表（`builtinMethodNames`）から外し、開いたクラスに定義させない名前の表（`isReservedOpen`）に入れた。ブロックつきは今までどおり `blockSendO`
- 定理（`NumMixLemmas.lean`）: `numsPick_ints_min`・`numsPick_ints_max`・`numSort_ints`（Integer だけの配列なら段階19 と同じ値）、`numSort_perm`・
  `numsPick_mem`、`arr_min_nums_run` など、`each_arr_stops`（途中で止まりうる組み込みの `Array#each`。`break v` は値 v に、ほかの失敗はそのまま）と
  `each_arr_inv_of_stops`（段階4 の形が系として出る）
- 定理の対象: `tests/programs/enumerator_chunk.rb`（`Specs/EnumeratorChunk.lean`。全体の出力の定理）

## 決めたこと

- **Enumerator は外部イテレータとしては使えない**: `next`・`peek`・`rewind`・`size`・`Enumerator.new { |y| ... }`・`inspect`（`p e`）は意味論の対象外か
  `harness/ast.rb` が読まない。CRuby の `next` は Fiber で動くので、`each` に渡すブロックとして書けない
- **ブロックの値を使うメソッドの Enumerator の `each { ... }`・`each_with_index { ... }` は意味論の対象外**（`map`・`select`・`with_index` など）。
  CRuby では `xs.map.each { |x| x * 2 }` が配列を返すが、`harness/ast.rb` は `each` のブロックの値を使わないとみなして最後の多重代入の値を nil に読む
  （段階38）ので、食い違いうる。`map.with_index { ... }` と `each_with_index.map { ... }` は読む（Spinel も `map.each_with_index` は NoMethodError）
- **`chunk`・`chunk_while`・`slice_when` は、今までどおりすぐに `.to_a` をつけた形だけ**。CRuby はブロックを覚えた Enumerator を作り、続けて
  `.each { ... }` で回すと中のブロックと外のブロックの呼び出しが交互になる。ブロックを覚える Enumerator（Proc にしたブロック）は次の段階に回す
- `with_index` の offset は Integer だけ（CRuby は `NUM2LONG` で Float を切り捨てる。nil は 0）
- Integer と Float の `sort` で、値として区別できる等しい要素（`1` と `1.0`、`0.0` と `-0.0`）があれば意味論の対象外（CRuby の並べ方は安定でない）。
  NaN を含む配列の `min`・`max`・`sort` も対象外（CRuby は ArgumentError、Spinel は値を返すことがある）
- Integer と Float の混ざった配列の `min`・`max` の「並びの中で一番小さい」性質（推移律が要る）は、Float.Model の比較の推移律を示す道具がまだないので
  示していない。Integer だけの配列では段階19 の値と一致すること、結果が要素のどれかであることを示した

## Spinel との差（reports/ に下書き。提出はしていない。束 T18）

- `reports/2026-12-03-chunk-special-keys.md`: `chunk` のブロックの nil・`:_separator`・`:_alone`・`_` で始まる Symbol をふつうのキーにする
  （`tests/programs/spinel_bug_chunk_keys.rb`・`spinel_bug_chunk_reserved_key.rb`）
- `reports/2026-12-03-enumerator-map-each-with-index.md`: `ary.map.each_with_index { ... }` が NoMethodError（意味論は対象外の形なのでテストなし）
- `reports/2026-12-03-array-min-nan.md`: NaN を含む Float の配列の `min`・`max` が ArgumentError にならない

## 次の候補

ブロックを覚える Enumerator（`chunk_while { ... }.each { ... }`・`chunk { ... }.map { ... }`）、Enumerator の `next`、`step` の Enumerator（ArithmeticSequence）、
Float.Model の比較の推移律と混ざった配列の `min` の一般の仕様、組み込みの Array の `find`・`any?` の一般の仕様（`each_arr_stops` から）、
`chunk_while` の一般の仕様、`%e`・`%g`、値オブジェクトの `inspect`。
