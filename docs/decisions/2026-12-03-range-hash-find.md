# 段階57: 組み込みの Range・Hash の find・any? の一般の仕様（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階56 の「次の候補」から、
組み込みの Range と Hash の `find`・`any?`（ブロックつき）の一般の仕様を選んだ。意味論・`harness/ast.rb`・凍結した主張は変えていない
（証明を足しただけ）。

## 証明したもの（`lean/SpinelSem/RangeHashFindLemmas.lean`）

段階54 の `arr_find_call`・`arr_any_call`（組み込みの Array）と同じ形の仕様を、Range と Hash について示した。どれも Enumerable の
本体（`builtinEnumTable` の `Range#find` など）が動かすので、違うのは本体の中の `self.each { ... }` がどの繰り返しになるかだけ。

| レシーバ | 本体の `each` | 途中で止まる繰り返しの補題 | 状態 |
| --- | --- | --- | --- |
| Array（段階54） | 組み込みの `Array#each` | `each_arr_stops` | 変わらない |
| Range `lo..hi`・`lo...hi` | 組み込みの `Range#each` | `each_range_stops'`（段階53 の `each_range_stops` を値の列の添字で書いたもの） | 変わらない |
| Hash | `%each_assoc`（`Expr.assocEach` が読み替える） | `each_assoc_stops`（新しく示した） | ヒープの末尾が伸びるだけ |

- `range_find_call`・`range_any_call`: ブロックが状態を変えずに要素 `v` について `q v` を返すなら、`find` は `rangeVals lo up x` で
  `q v` が真になる最初の要素（なければ nil）、`any?` はそういう要素があるかを返し、状態を変えない
- `hash_find_call`・`hash_any_call`: ブロックが組の配列 `[k, v]` について状態を変えずに `q k v` を返すなら、`find` は
  `q k v` が真になる最初の組の配列（`HashFound`: その番地の配列の中身が `[k, v]`。なければ nil）、`any?` はそういう組があるかを返す。
  状態は「ヒープの末尾に何かが足されるだけ」（`{ st with heap := st.heap ++ ys }`）
- `each_assoc_stops`: Hash の Enumerable の本体が使う `%each_assoc` の、途中で `break` しうる繰り返しの一般の補題。
  始める前に Hash の `each` の数を1つ増やし、組ごとに新しい配列 `[k, v]` をヒープの末尾に作ってブロックに渡し、終わったら
  （`break` で抜けても）数を1つ減らす。`hashIterSet_back_append` で「数を増やして末尾が伸びたヒープから数を減らすと、元のヒープの
  末尾が伸びたもの」になることを示した
- ブロックの前提は、Array と同じく積んだ変数（`frames`）がメソッドを呼んだ時点のものであることと、Hash では「渡された番地の
  配列の中身が `[k, v]`」であることだけ（ヒープのほかの部分によらない）。`{ |k, v| ... }` のブロックは、配列を1つ受け取って
  `yieldArgs` がヒープから分解するので、この形で書ける
- 例: `tests/programs/range_hash_find.rb`。`first_over_r`（`(lo..hi).find { |x| x > t }`）・`any_over_r` は、どんな Integer の
  `lo`・`hi`・`t` でも、`lo..hi` の中で `t` より大きい最初の数（なければ nil）・あるかどうか、を返す。`first_val_over`
  （`h.find { |k, v| v > t }`）・`any_val_over` は、どんな Integer のキーと値の Hash でも、値が `t` より大きい最初の組（の配列）・
  あるかどうか、を返す（`Specs/RangeHashFind.lean`）

## 決めたこと

- **Hash の `find` の値は「番地」で言う**: `find` が返す `[k, v]` はブロックに渡したのと同じ配列（新しく作ったもの）なので、値は
  `.ref "Array" b` で、`b` は実行の途中で決まる。仕様は「ある `b` があって、結果の状態のヒープの `b` 番地の配列が `[k, v]`」とした
  （`HashFound`）。CRuby でも `find` は `each` が作った配列をそのまま返す
- **状態はヒープの末尾が伸びる形で言う**: Hash の Enumerable の本体は組ごとに配列を作るので、Array・Range のように「状態を変えない」
  とは言えない。出力・ローカル変数・積んだ変数は変わらず、ヒープは前の番地を変えずに末尾が伸びるだけ、という形にした
  （Hash の `each` の数は元に戻る）

## まだないもの（次の候補）

ブロックなしの `each_with_index` の Enumerator、ブロックを覚える Enumerator（`chunk { }.each`）、Integer・String の Enumerator の
StopIteration#result の補題、Range・Hash のほかの Enumerable のメソッド（`all?`・`none?`・`find_index` など）の一般の仕様。
