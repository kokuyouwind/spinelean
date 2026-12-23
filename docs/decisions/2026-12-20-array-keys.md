# Array を Hash のキーにする・Set のキーの Hash#== の誤りを直す（2026-12-20）

ユーザーの方針（並行で進めるほうは対応するクラスやメソッドを広げる）と、「実装範囲はおすすめで進めてよい」（2026-12-02）に沿って決めた。
基準は CRuby 4.0.4。Value・HeapObj と評価の規則（`eval`）は変えていない。

## なぜ

`docs/coverage/features.md` の Hash の `group_by`・`tally`・`uniq { }`（組の配列 `[k, v]` が値になる）と `store` が未で、
どれも「Array を Hash のキーにする」が意味論になかったのが理由だった。`memo[[i, j]] ||= ...` のメモ化、`[[1, 2], [1, 2]].uniq`、
組の配列の `tally`・`group_by` もふつうの Ruby でよく書くのに、意味論の対象外だった。

調べる途中で、既存の意味論の誤りを見つけた: Set をキーにした Hash どうしの `==`・`eql?`・`<=` と `merge`・`update` が、キーの Set を
同一性で比べていた（`hashLookup`）。CRuby は Set の `hash` と `eql?` を要素で決めるので、同じ要素の別の Set のキーは同じキーになる。
`h1[Set[1]] = 1; h2[Set[1]] = 1; h1 == h2` は CRuby が true、意味論が false だった。

## Array のキーの比べ方

CRuby の Array は `hash` と `eql?` が要素で決まる。意味論は、要素が `hashKeyOk` の値（Integer・String・Symbol・nil・true・false・
NaN でも -0.0 でもない Float。書き換えできる String はいまの中身）か、そういう Array（入れ子も）の Array だけを、値で比べる。

- キーの形 `keyForm`: `hashKeyOk` の値はその値1つ、Array は要素の数つきの印と要素の形を並べたもの。形が等しいことと `eql?` が
  同じになる（1 と 1.0 は違う形）。ほかの値（ユーザーのオブジェクト・Set・Hash・NaN など）を含む Array と、自分を含む Array は
  形が決まらず、意味論の対象外
- 新しい Array のキーを足すときは、そのときの形を、どこからも指されないヒープの配列 `[%akey 番地, 形…]` に残す（`akeySnapObj`）。
  CRuby がキーを入れたときに覚える `hash` の代わり
- 探すとき（`arrKeyFind`）は、表のキーのうち、いまの形が探す形と同じものについて、残した形を見る。どれも探す形なら当たり、
  どれも違えば当たらない（CRuby は覚えた `hash` で探すので、キーにした後で書き換えた Array は、いまの中身でも前の中身でも
  見つからない。`rehash` するまで）。両方あれば、その Hash がどちらを覚えたかわからないので意味論の対象外
- `hash` はぶつからないとする（ほかのキーの比べ方と同じ前提）

キーを足す操作はどれも形を残す（`[]=`・`store`・Hash リテラル・`merge`・`update`）。組をそのまま写す操作（`select`・`dup` など）は
CRuby も覚えた `hash` を写すので、残した形のどれかがその Hash の覚えた `hash` になる。`rehash` は、Array のキーを書き換えて
いなければそのまま、書き換えていれば意味論の対象外（いまの中身で覚え直すが、前の形も残るので、後で探すと対象外になるため）。

扱うメソッド: `[]`・`[]=`・`store`・`key?`・`has_key?`・`include?`・`member?`・`fetch`・`delete`（`hashArrKeyO`）、Hash リテラル
（`hashLitArr`）、`==`・`eql?`・`<=` などの比較（`hashLookupR`）、`merge`・`update`（`hashMergeR`）、`rehash`、`inspect`・`p`。
Enumerable の `group_by`・`tally`・`uniq`・`to_h` と Set は Hash の `[]=`・`key?`・`fetch` で書いてあるので、そのまま Array を
値にできる。`dig`・`assoc`・`values_at`・`slice`・`except` などの Array のキーは、これまでどおり意味論の対象外。

Hash の `tally`（組の配列を数える）を Enumerable の本体に渡すようにした。

## Array の集合の演算

`-`・`&`・`|`・`difference`・`union`・`intersection`・`intersect?` の要素に Array を許す。どの要素も形（`keyForm`）が決まれば、
形で比べる（`formPairs`・`formMem`・`formUniq`）。演算の途中でユーザーのコードは走らないので、いまの中身で比べてよい。
Integer などだけのときは前の計算のまま（形の比べ方はその外側の枝）。

## 中身で比べるキーの比べ方を直した

Array・Set・Hash のキー（`refKey`）を、ほかの Hash の組の列で探すときは `hashLookupR` を使う（Array は `arrKeyFind`、Set は
`setKeyFind`、Hash のキーは意味論の対象外）。`eqH`（Hash どうしの `==`）・`hashLe`・`hashEql` がこれで探す。`merge`・`update` は、
どちらかに中身で比べるキーがあれば、組を `hashInsertR` で順に足す。Set の部品（`setKeyElems`・`setKeyFind` など）は `eqH` より前に
移した。

これにともない、次の補題の主張に「左辺（`merge` は両方）のキーに Array・Set・Hash がない」前提を足した（弱める変更。前の主張は Set の
キーで CRuby と違う結果を述べていた）: `eqH_hash_plain`・`binopM_hash_eq`・`binop_hash_eq`・`Specs.HashEq.same_map_call`・
`hashSendO_merge`。

## Time の端数

`Time#to_r` と、秒の端数のある `Time#subsec` を Rational（約分した分子・分母）にした（前は対象外）。Spinel モードでは、`to_r` の
分子が 2^31 以上なら意味論の対象外（Rational を作るときの `%spinel_small` と同じ）。

## 入れなかったもの

- 1引数のブロックの `sort { |v| v }`: 比べ方が一貫しない（ブロックの値が要素そのもの）ので、結果は CRuby の並べ方の手順で決まる。
  これまでどおり対象外
- `Complex#arg`・`polar` と `Math.atan2` の多く: 真の値が丸めの境目から 1/8 ULP より近いと対象外にする決まり
  （docs/decisions/2026-12-18-math-hypot-atan2.md）で、`atan(1/2)`・`atan(2)`・`atan(4/3)` は境目から 0.09 ULP ほど。glibc の
  `atan2` の誤差の上限がわからないので広げない
- Float を部分にする Complex の Spinel モード（Spinel は部分を double と型の印で持つ。docs/decisions/2026-12-15-rational-complex.md）
- Hash をキーにする Hash（`h.store({ c: 3 }, ...)`）: Hash の `hash` は組の集まりで決まり、`eql?` は値も `eql?` で比べる。Array と同じく
  形を残せば入れられるが、組の順によらない形が要る
- 書き換えた Array のキーの `rehash`

## テスト

tests/programs に `array_hash_keys.rb`（メモ化・リテラル・比較・merge・tally・group_by・uniq・集合の演算）、
`array_key_mutated.rb`（キーにした後で書き換えた Array）、`set_key_hash_eq.rb`（Set のキーの `==`・`merge`）、`time_to_r.rb` を
足した。どれも CRuby・Spinel・意味論で一致する。

`array_key_mutated.rb` の Hash には、先に別のキーを9個入れておく（2026-12-24）。CRuby は組が8個までの Hash（`ar_table`）では、
覚えた `hash` の下位1バイトだけを比べてから `eql?` を呼ぶ。書き換えた後の中身の `hash` とその1バイトが偶然同じだと、見つからないはずの
キーが見つかる（6,000 回のうち 23 回。1/256 とほぼ同じ）。組が9個以上なら `hash` の全部を比べるので、同じ条件の 6,000 回で
答えは1通りだった。意味論の「`hash` はぶつからないとする」は、小さい Hash では 1/256 で外れる前提になる。
`hash_key_hash.rb` も同じ理由で 6,000 回に 28 回ずれていたので、キーを書き換える前に組を9個以上にした。
`Array#hash`・`Hash#hash`・`Set#hash` をいつも 0 にして tests/programs の 882 本を流すと、出力が変わるのは、この2本と、
中身の番地を出す3本（`freeze_object.rb`・`inspect_point.rb`・`user_inspect.rb`）だけだった。
