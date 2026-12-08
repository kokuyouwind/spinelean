# 値を2つ渡す Enumerator の値を、Enumerable のメソッドごとにどう渡すか（2026-12-08）

## 背景

`[5].each_with_index.map { |x| x }` は CRuby 4.0.4 では `[5]` だが、意味論は `[[5, 0]]` だった（docs/decisions/2026-12-08-symbol-block.md の
作業中に見つけた）。意味論の Enumerator は、値を2つ渡すもの（`each_with_index`・`with_index`・`each_with_object`）の値を、Enumerable の本体には
いつも配列1つにまとめて渡していた（`%each_pack`、CRuby の `rb_enum_values_pack`）。ブロックの引数が2つなら配列が分解されるので同じ結果に
なるが、引数が1つのブロックでは、CRuby はメソッドによって2つの値を分けて渡す。

## CRuby で確かめたこと

`e = [5, 6].each_with_index` に `{ |*a| ... }` と `{ |x| ... }` のブロックを渡して、メソッドごとに確かめた（CRuby 4.0.4）。

- **分けて渡す**（`{ |*a| }` の a は `[5, 0]`、`{ |x| }` の x は `5`）: `map`・`collect`・`flat_map`・`collect_concat`・`filter_map`・
  `count`・`all?`・`any?`・`none?`・`take_while`・`find_index`・`uniq`・`to_h`（と `each`）
- **まとめて渡す**（a は `[[5, 0]]`、x は `[5, 0]`）: `select`・`filter`・`find_all`・`reject`・`find`・`detect`・`drop_while`・`partition`・
  `group_by`・`sort_by`・`min_by`・`max_by`・`minmax_by`・`sum`・`each_slice`・`each_cons`・`reverse_each`・`chunk`、
  `inject`・`each_with_index`・`each_with_object`・`zip`・`chunk_while`・`slice_when`（ほかの値と一緒に、まとめた配列を1つの値として渡す）
- 集めるもの（`take_while`・`uniq` が集める要素、`to_a`・`first`・`include?` など）は、どちらでもまとめた配列

## 決めたこと

- Enumerator の Enumerable の本体のうち、分けて渡すメソッド（`enumValsNames`）は、覚えたメソッドの名前で分ける（`enumrValsE`）。
  値を2つ渡す Enumerator なら、`%each_pack` がまとめた新しい配列 `[x, y]` を、本体の `yield(%x)` で `yield(%x[0], %x[1])` に分けて渡す
  （`Expr.splitYield`）。ほかの Enumerator は今までの本体のまま（名前で分ける1歩が増えるだけ）。まとめて渡すメソッドは今までどおり
- はじめは、値を印つきで渡す別の内部のメソッド（`%each_vals`）を回す形を試したが、`%each_pack` の約束（`ChunkYieldsW` など）で書いた
  一般の仕様が全部使えなくなるのでやめた。`[x, y]` は `%each_pack` が毎回新しく作る2要素の配列なので、分けても値は同じ
- `map`・`flat_map`・`filter_map` は受けた値をそのまま利用者のブロックに渡すので、これらを覚えた Enumerator（`e.map` など）は、元のレシーバが
  値を2つ渡す Enumerator なら自分も値を2つ渡す（`enumrFwdNames`・内部のメソッド `%two`）。そうしないと
  `[5].each_with_index.map.with_index { |x, j| x }`（CRuby は `[5, 0]`）が、上の修正で値の1つ目しか受けなくなる
- `&:sym` の読み替え（`%sym_ok`）は変えない。分けて渡すメソッドでは CRuby の `&:sym` が2つ目の値を引数にし、まとめて渡すメソッドでは
  読み替えのブロックと同じになるが、読み替えはメソッドを見ずに Enumerator を断っている。まとめて渡すメソッドを通すのは別の変更でできる

## テスト

- `tests/programs/enumerator_values.rb`: each_with_index・each_with_object の Enumerator の各メソッドに引数1つ・2つのブロック（CRuby・Spinel・意味論が一致）
- `tests/programs/enumerator_values_chain.rb`: Enumerator を受け手にした Enumerator（`.map.with_index`・`.each_with_index.each_with_index` など。Spinel はコンパイルを断る）
- `tests/programs/spinel_bug_ewi_one_param.rb`: Spinel のバグ（下書き ewi-enumerator-one-param-block）。変数に入れた each_with_index の
  Enumerator の `uniq { |x| }` が要素だけを集め、`to_h { |x| }` に `[要素, 添字]` を渡す

## 範囲の外

- Enumerable を include したユーザーのクラスで、`each` が値を2つ以上 `yield` するものは、今までどおり `harness/ast.rb` が読まない
  （「yield one array instead」）。この変更は組み込みの Enumerator だけに関わる
