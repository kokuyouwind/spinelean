# Hash のメソッドに引数1つのブロックを渡す形（2026-12-12）

ユーザーの方針（2026-12-11「並行で進めるほうは、コンフリクトしにくい範囲で対応するクラスやメソッドを広げる」）の1本。
直前の Hash の select! など（docs/decisions/2026-12-12-hash-bang-dig.md）で入れなかった「引数1つのブロック（`|pair|`）を Hash の
メソッドに渡す形」を足す。範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従って決めた。

## CRuby の挙動

CRuby 4.0.4 の hash.c では、引数1つのブロックに渡るものがメソッドで2通りに分かれる。

| メソッド | 引数1つのブロックに渡るもの | 理由 |
| --- | --- | --- |
| `each`・`each_pair` | 組の新しい配列 `[k, v]` | `rb_hash_each_pair` はブロックの引数が2つ以上（`rb_block_pair_yield_optimizable`）ならキーと値の2つを、そうでなければ `rb_assoc_new` で作った配列を1つ渡す |
| `map`・`sum`・`count` ほか Enumerable のメソッド | 組の新しい配列 `[k, v]` | Enumerable の本体が `each` を呼ぶ（本体のブロックは引数2つ以上でない） |
| `select`・`filter`・`reject`・`select!`・`filter!`・`keep_if`・`reject!`・`delete_if` | キーだけ | `rb_yield_values(2, key, value)` で2つ渡し、Proc は多い値を捨てる |

Spinel（固定版）も、tests/programs/hash_one_param_block.rb の範囲では CRuby と同じだった。

## 意味論

1. `blockO`（組み込みのメソッドから呼ぶブロック）: 引数が1つのブロックに値を2つ以上渡すと、今までは意味論の対象外だった。
   これを Ruby の Proc と同じく「最初の値を束縛して残りを捨てる」にした。`ps.length ≠ 1` のときの場合（`yieldArgs` で配列1つを
   分解してから束縛する）にまとめた。引数1つのブロックには `yieldArgs` は何もしないので、束縛は `bindParams` のとおり最初の値になる。
   これで `select` などのキーだけを渡す形と、`each_with_index { |x| }`・`inject { |acc| }`・`each_with_object(m) { |x| }` が入る
2. Hash の `each`・`each_pair`・`map`・`sum`・`count` は、意味論ではキーと値の2つをブロックに渡している（`hashEntryBlk`）。
   引数が2つ以上のブロックには組の配列を渡しても分解されて同じになるので、違いが出るのは引数が1つのときだけ。
   そこで `eval` と `RubyM.sendBlock` の `.sendBlock` は、呼ぶ名前を `pairBlockName ps v f` にする。ブロックの引数が1つで
   レシーバが Hash のときだけ、`each`・`each_pair` を `%each_assoc`（Enumerable の本体が使っている、組の配列を渡す内部のメソッド）に、
   `map`・`count` を新しい内部のメソッド `%map_assoc`・`%count_assoc`（`hashBangSendO`。`hashAssocBlk` で組の配列を渡す）に替える。
   `sum` は `%sum_assoc` に替えて意味論の対象外にした（`blockSumO` の Integer のモードを `hashBangSendO` まで渡していないため。
   替えないとキーだけを渡す誤りになる）

`eval` は名前を `withPairName ps v f (fun f' => ...)` の形で渡す（替えないときは AST の `f` をそのまま渡す。`withPairName_eq` で
`pairBlockName` と同じ）。はじめは `pairBlockName ps v f` を直接渡していたが、`blockSendO` の名前の場合分けが文字列のリテラルでない
値を比べることになり、`decide +kernel` で全体の出力を計算する定理（Specs/EnumeratorRevDeepNextSpec.lean など4つ）の kernel の
検査が 64 秒から 80 秒に延びて上限を超えた。リテラルのまま渡す形にして、45 秒（main と同じ程度）に戻した。

引数が2つ以上のブロック・引数のないブロックの評価は変わらない（`pairBlockName` は名前を替えず、`blockO` の場合分けもその範囲では同じ）。
`&:sym` の読み替え（`harness/ast.rb`）は、Hash の `select`・`filter`・`reject` に渡したとき受け手が Hash なら意味論の対象外にする
（`%sym_hash_two`）。CRuby の Symbol#to_proc はキーをレシーバ、値を引数にするが、読み替えのブロック `{ |__sym_x| ... }` はキーだけを受け取るため。

## 入れなかったもの

- 引数1つのブロックの Hash の `sum`（上）
- `each_key`・`each_value`・`transform_values` などのブロックつきの呼び出し（`harness/ast.rb` が読まない。別の変更）
