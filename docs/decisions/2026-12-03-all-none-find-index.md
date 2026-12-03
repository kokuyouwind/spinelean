# 段階58: `all?`・`none?`・`find_index` の一般の仕様（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階57 の「次の候補」から、
Enumerable の `all?`・`none?`・`find_index`（ブロックつき）の一般の仕様を、`include Enumerable` したクラス（`EachStops`）と
組み込みの Array・Range・Hash について選んだ。意味論・`harness/ast.rb`・凍結した主張は変えていない（証明を足しただけ）。

## 証明したもの（`lean/SpinelSem/PredIndexLemmas.lean`）

段階45〜57 の `enum_find_call`・`enum_any_call`・`arr_find_call`・`range_find_call`・`hash_find_call` などと同じ形。

| 定理 | 受け手 | 結果 | 状態 |
| --- | --- | --- | --- |
| `enum_all_call`・`enum_none_call` | include したクラス（`EachStops`） | `xs.all p`・`!xs.any p` | 変わらない |
| `arr_all_call`・`arr_none_call`・`arr_find_index_call` | 組み込みの Array | `xs.all p`・`!xs.any p`・`idxVal (xs.findIdx? p)` | 変わらない |
| `range_all_call`・`range_none_call`・`range_find_index_call` | 組み込みの Range | `rangeVals lo up x` について同じ | 変わらない |
| `hash_all_call`・`hash_none_call`・`hash_find_index_call` | 組み込みの Hash | 組の列 `es` について同じ（ブロックは組の配列 `[k, v]` を受ける） | ヒープの末尾が伸びるだけ |

- `p x` はブロックの値 `q x` の真偽（`(q x).truthy`）。`all?` は偽になった最初の要素で、`none?` と `find_index` は真になった最初の
  要素で `break` して `each` を止める（CRuby の `ENUMFUNC` と `find_index_iter_i` の `rb_iter_break`）。それより後の要素ではブロックは動かない
- `idxVal o` は見つけた添字の Integer（なければ nil）
- 例: `tests/programs/all_none_index.rb`（`Specs/AllNoneIndex.lean`）。Integer の配列・範囲・Hash にブロック `{ |x| x > t }`
  （Hash は `{ |k, v| v > t }`）をつけて呼ぶメソッド 8 個の仕様。Range は閉じた形（`(lo..hi).all? { |x| x > t }` は `hi < lo ∨ t < lo`、
  `find_index` は `max lo (t + 1) - lo`）で書いた

## 決めたこと

- **`find_index` の添字のあふれは前提にする**: 本体は添字 `%i` を `%i + 1` で足すので、Spinel のモード（固定長）では添字が
  `2^63 - 1` を越えるとあふれる。CRuby のモードか、要素の数が `2^63 - 1` より小さいこと（`hmode`）を前提にした（段階55 の
  `with_index` と同じ扱い）。実際の繰り返しは fuel の上限で止まるので、意味のある制限ではない
- **本体に名前をつけた**: `enumerableMethods` の中の `all?`・`none?`・`find_index` の本体と同じ式を、補題のファイルで `enumAllM`・
  `enumNoneM`・`enumFindIndexM` と名づけた（`builtinEnumTarget?` の値が `with_unfolding_all rfl` で一致することを確かめる）。
  Eval.lean を書き換えると全体の作り直しになるので、意味論の定義には手を入れていない
- **値の形（`find_index(obj)`）とパターンの引数（`all?(Integer)` など）は扱わない**: どちらも本体は同じ形で書けるが、
  `==`・`===` の仕様が要るので次に回した

## まだないもの（次の候補）

ブロックなしの `each_with_index` の Enumerator（組み込みの繰り返しで組の配列を作る `PackSeqR`）、`find_index(obj)`（`include?` と同じく `==` の仕様を前提に）、
ブロックを覚える Enumerator（`chunk { }.each`）、Integer・String の Enumerator の StopIteration#result の補題、Float の比較の推移律、`%e`・`%g`。
