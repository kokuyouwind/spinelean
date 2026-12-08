# 値を2つ渡す Enumerator の count・any? などの仕様と、まとめて渡すメソッドの &:sym（2026-12-08）

## 背景

docs/decisions/2026-12-08-enumerator-values.md で、値を2つ渡す Enumerator（`each_with_index`・`with_index`・`each_with_object`）の
`map`・`count`・`any?` などは、2つの値を分けてブロックに渡すように意味論を直した。一般の仕様は `map`・`filter_map` の `_two` の版だけで、
`count`・`any?`・`all?`・`none?` は、値を1つ渡す Enumerator の版もまだなかった。

`&:sym` の読み替え（`%sym_ok`）は、値を2つ渡す Enumerator を、メソッドを見ずに意味論の対象外にしていた。

## 決めたこと

- 値を2つ渡す Enumerator の `count`・`any?`・`all?`・`none?` の一般の仕様を足す（`EnumrTwoCountLemmas.lean`・`EnumrTwoPredLemmas.lean`）。
  ブロックの前提は、分けた2つの値 `[x0, x1]` を受けたときの形で書く。`enumr_map_stopsE_two` の `hsplit`（ブロックが2要素の配列1つと
  その要素2つを同じに受ける）は要らないので、引数が1つのブロック（`{ |x| }`。1つ目の値だけを受ける）にも使える
- `any?`・`all?`・`none?` は本体の形が同じ（値が truthy か falsy になったら `%r` を書き換えて `break`）なので、1つの補題
  （止まる条件と初めの値を引数にする）から3つを出す
- `&:sym` の読み替えは、値をまとめて渡すメソッド（`select`・`filter`・`find_all`・`reject`・`find`・`detect`・`sort_by`・`group_by`・
  `partition`・`min_by`・`max_by`・`sum`・`drop_while`）では `%sym_ok` を確かめない（`harness/ast.rb` の `SYM_BLOCK_PACKED`）。
  これらは CRuby でも2つの値を配列1つにまとめてブロックに渡すので、`&:sym` はその配列に sym を呼び、読み替えたブロック
  `{ |__sym_x| __sym_x.sym }` と同じになる（CRuby 4.0.4 で `[[5, 7], [6, 8]].each_with_index` に各メソッドを `&:first` で呼んで確かめた）。
  分けて渡すメソッド（`map`・`count` など）と `each`・`each_slice`・`each_cons` は今までどおり確かめる

## テスト

- `tests/programs/ewi_count_pred.rb`: each_with_index の Enumerator の count・any?・all?・none? に引数1つ・2つのブロック（定理の対象）
- `tests/programs/enumerator_sym_packed.rb`: 値を2つ渡す Enumerator に、まとめて渡すメソッドを `&:sym` で
