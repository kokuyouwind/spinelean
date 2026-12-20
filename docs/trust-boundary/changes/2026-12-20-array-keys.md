# Array を Hash のキーにする・Set のキーの Hash#== の誤りを直す

docs/decisions/2026-12-20-array-keys.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hashLookupR_noOut`** | 中身で比べるキーを探す `hashLookupR` は、呼び出しの印をつけた失敗を出さない（BlockRunLemmas.lean） |

`eqH_noOut`・`hashLe_noOut`・`Good.arrDiffO` は、意味論の新しい枝に合わせて証明を直した（主張は変えていない）。

## 主張の変更

次の主張に、キーについての前提を足した（弱める変更）。前の主張は、Set のキー（と、この変更で入れる Array のキー）を同一性で比べた
結果を述べていて、同じ要素の別の Set のキーで CRuby と違っていた。2026-12-20 にユーザーの承認を求めた。

| 定理 | 足した前提 |
| --- | --- |
| `eqH_hash_plain`・`binopM_hash_eq`・`binop_hash_eq`（HashEqLemmas.lean） | `hks : ∀ p ∈ es, refKey p.1 = false`（左辺のキーに Array・Set・Hash がない） |
| `Specs.HashEq.same_map_call`（tests/programs/hash_eq.rb） | 同じ `hks` |
| `hashSendO_merge`（HashMoreLemmas.lean） | `hke : es.any (fun p => refKey p.1) = false`・`hkf : fs.any (fun p => refKey p.1) = false` |

凍結した主張（Correct.lean）は変えていない。

## 意味論の範囲

- Array を Hash のキーにする（要素が Integer・String・Symbol・nil・true・false・NaN でも -0.0 でもない Float か、そういう Array）。
  `[]`・`[]=`・`store`・`key?` の仲間・`fetch`・`delete`・Hash リテラル・`==`・`eql?`・`<=` などの比較・`merge`・`update`・
  `rehash`・`inspect`。キーにしたときの形をヒープに残し、キーにした後で書き換えた Array は CRuby と同じく探しても当たらない
  （残した形とまざって決められなければ意味論の対象外）
- これで Enumerable の `group_by`・`tally`・`uniq`・`to_h` と Set に Array を値として渡せる。Hash の `tally` を足した
- Array の `-`・`&`・`|`・`difference`・`union`・`intersection`・`intersect?` の要素に Array を許す
- 誤りの修正: Set をキーにした Hash どうしの `==`・`eql?`・`<=`・`merge`・`update` が Set のキーを同一性で比べていた
- `Time#to_r` と、秒の端数のある `Time#subsec`（Rational）
- テストプログラム: `array_hash_keys.rb`・`array_key_mutated.rb`・`set_key_hash_eq.rb`・`time_to_r.rb`

## 信頼する基盤

変えていない。Array のキーを中身で比べるとき、CRuby の `Array#hash` がぶつからない（中身の違う Array が同じハッシュ値にならない）
ことを仮定している（docs/decisions/2026-12-20-array-keys.md）。この仮定が効くのは、キーにした後で書き換えた Array を探すときだけで、
ほかのキーの比べ方と同じ前提。
