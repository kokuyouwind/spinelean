# 段階46: 組み込みの Array・Range・Hash で Enumerable を使う（2026-12-02）

docs/roadmap.md の L1 の続き。段階45 の「次の候補」から、組み込みのクラスの `sort_by`・`group_by`・`tally` など（Enumerable の本体を
そのまま使う形）、Hash の `each_with_object`、途中で止まる `include?`・`any?`・`first` の一般の仕様を入れた。
範囲は、ユーザーの「実装範囲はおすすめで進めてよい（最終的に全部やる）」（2026-12-02）に従ってスレッドで決めた。
Float の `step` は、CRuby の `ruby_float_step`（回数を `float_step_size` で先に計算し、最後の値を終わりに丸める）を Float.Model で
写す作業が別に要るので、次の段階に回した。

`Correct.lean` の主張の文面と凍結した主張（`DenoteCorrect`・`RunDenoteCorrect` など）は変えていない。`Expr`・`ClassDef` の構成子も増やしていない。
`DenoteProof.lean` には、意味論に足した場合（`invokeO` の新しい探し先・`dispatchO`・`blockDispatchO` の振り分け・`hashAssocBlk`）の分を足した。

CRuby 4.0.4 で、Array・Range・Hash がどのメソッドを自分で定義しているか（`instance_method(m).owner`）を確かめ、CRuby と Spinel（固定したタグ）で
出力・例外クラス・メッセージが一致することを先に確かめた（`tests/programs/builtin_enum.rb`・`vote_tally.rb`）。食い違った形は reports/ に下書きした（下記）。

## 何をしたか

- `Eval.lean`:
  - 段階43〜45 の Comparable・Enumerable の本体の定義（`comparableMethods`・`enumerableMethods`・`enumMoreMethods` とその部品）を、`invokeO` より前に移した
    （中身は変えていない。`first`・`any?`・`include?` の本体に `enumFirstM`・`enumAnyM`・`enumIncludeM` の名前をつけた）
  - `builtinEnumTable`: Enumerable の本体を、クラス名を `Array`・`Range`・`Hash` にして並べた表。`invokeO` は、メソッド表・ブロックつき・Proc の
    どれでもない名前を、最後にこの表から探す（`builtinEnumTarget?`・`invokeBuiltinO`。`blockName` の形ならブロックつき）
  - `enumFallback c f blk`: 組み込みのクラス `c` のメソッド `f` を、Enumerable の本体に渡すか。`dispatchO`（ブロックなし）と `blockDispatchO`（ブロックつき）が、
    組み込みのメソッド（`arraySendO`・`hashSendO`・`evalSend`・`blockSendO`）が扱わない名前のときだけ、`Array#sort_by` などの名前で呼ぶ
  - Hash の本体では `self.each { ... }` を内部のメソッド `self.%each_assoc { ... }` に置き換える（`Expr.assocEach`）。`blockSendO` の `%each_assoc` は、
    キーと値の組の新しい配列 `[k, v]` を1つ渡す（`hashAssocBlk`。CRuby の `each_pair_i` が `rb_assoc_new` で作る）。`each` と同じく、繰り返しの間に
    新しいキーを足すと RuntimeError
- `harness/ast.rb`: Enumerable の本体の名前（`BUILTIN_ENUM_SENDS`）を、レシーバつきの呼び出しとブロックつきの呼び出し（引数も）として読む
- 補題: `dispatch_array`・`dispatch_hash`・`dispatch_range`・`sendBlock_array`・`sendBlock_hash`・`sendBlock_range` は、呼び出しが組み込みのメソッドに
  なること（型クラス `EnumBuiltin`）を前提にした。意味論が組み込みとして扱う名前ごとにインスタンスを置いたので、使う側の証明は変えずに済んだ。
  `Value.builtinSend` の Range の場合も、Enumerable の本体の名前を除いた。`StrLitSimp.lean` に `enumFallback` を計算する simp の手続きを足した
- 定理（`BuiltinEnumLemmas.lean`）: 段階45 の `EachStops` から、`find` と同じ形で
  **`enum_any_call`**（`any?` はブロックの値が真になる要素があるかを返し、真になったところで `each` を止める）、
  **`enum_first_call`**（`first` は最初の要素、空なら nil。最初の要素で `each` を止める）、
  **`enum_include_call`**（`include?(obj)` は `x == obj` が真になる要素があるか）を示した。`Specs/ScoreCard.lean` に当てはめた（`any_call`・`first_call`・`include_call`）
- 定理の対象: `tests/programs/vote_tally.rb`（`Specs/VoteTally.lean`。組み込みの `tally`・`sort_by`・`max_by`・`group_by`・`uniq`・`find_index`・
  `any?`・`each_cons`・`partition` を使う。全体の出力の定理）

## Enumerable の本体を使うメソッド

| クラス | ブロックつき | ブロックなし |
|---|---|---|
| Array | collect・find_all・filter_map・partition・find・detect・find_index・any?・all?・none?・min_by・max_by・sort_by・group_by・each_cons・flat_map・collect_concat | entries・member?・tally・uniq・take・any?・all?・none?・find_index（と、ブロックが要るものは意味論の対象外） |
| Range | 上に加えて take_while・uniq・to_h・each_slice・reverse_each | to_a・entries・tally・uniq・to_h・take・sort・any?・all?・none?・find_index など |
| Hash | 上に加えて each_with_index・each_with_object・inject・reduce | to_a・entries・first・take・any?・all?・none?・find_index など |

`each`・`map`・`select`・`sum`・`count`・`inject`（Array・Range）・`each_with_index`（Array・Range）・`each_with_object`（Array・Range）・`each_slice`（Array）
と、ブロックなしの `first`・`include?`・`min`・`max`・`sort`・`sum`・`count` などは、これまでどおり組み込みのメソッド。

## 決めたこと

- **CRuby の Array・Range・Hash が自分で定義していて、Enumerable の本体と挙動が違うメソッドは使わない**。
  - Array の `to_a`（自分を返す）・`to_h`（メッセージに「at 0」がつく）・`take_while`（最後に配列から切り出すので、ブロックが配列を書き換えると違う）・
    `reverse_each`（縮んだ配列の扱い）・ブロックつきの `uniq`（要素が1つ以下だとブロックを呼ばない）
  - Range の `first(n)`（負のときのメッセージが違う）・`count(x)`・`include?`（`cover?` と同じ）
  - Hash の `to_h`（ブロックに値を2つ渡す）・`include?`（`key?` と同じ）・`min`・`max`・`sort`・ブロックなしの `sum`（組の配列どうしを比べる・足すので、
    意味論が扱わない Array の `<=>`・`+` になる）
  これらは、これまでどおり組み込みのメソッドか、意味論の対象外
- **Array の Enumerable のメソッドは、CRuby の Array が自分で定義していても、挙動が同じなら本体を使う**（`any?`・`all?`・`none?`・`find`・`find_index`・
  `collect`・`take`・`member?`・ブロックなしの `uniq`）。どれも、毎回いまの長さを読み直す Array#each で回る本体と、同じ順に同じ値をブロックに渡す
- **Hash の Enumerable のメソッドには、組の配列 `[k, v]` を1つ渡す**。ブロックの引数が `|k, v|` なら、`yield` の配列1つの分解（`yieldArgs`）で受け取れる。
  `each_with_object` のブロックは `|pair, memo|` で書く（`|(k, v), memo|` の入れ子の分解はまだ読まない）
- Spinel モードでも、Enumerable の本体の Integer の演算は添字・長さだけで、int64 をあふれない（段階44・45 と同じ）

## Spinel との差（reports/ に下書き。提出はしていない）

- `reports/2026-12-02-hash-each-add-key-kept.md`（束 T10）: Hash の `each`（と `each_with_index` など）で新しいキーを足すと、Spinel も RuntimeError を出すが、
  キーが足されたまま残る（CRuby は足さない）
- `reports/2026-12-02-enum-break-value-refused.md`（新しい束 T16）: 組み込みの `inject(init)`・`find_index`・`any?` のブロックの値つきの `break` をコンパイルで断る。
  ブロックがいつも `break` する `sort_by` は NoMethodError になる
- `reports/2026-12-02-range-to-h-blockless.md`（束 T12）: ブロックなしの `Range#to_h` が NoMethodError（CRuby は TypeError）
- 段階45 の `reports/2026-12-02-enum-to-h-message.md`（T15）と同じメッセージの違いが、組み込みの Range の `to_h` にもある（追記した）

## 次の候補

Float の `step`（`ruby_float_step`）、Hash の `each_with_object` の `|(k, v), memo|`（ブロックの引数の入れ子の分解）、`zip`・`minmax`・`sum` の Float、
組み込みのクラスの `EachStops`（`Array#each` の高階の仕様）と、それを使った組み込みの `any?`・`find` などの一般の仕様、`min_by` などの一般の仕様、
`Data#with` の一般の仕様、Comparable・Enumerable を include したクラスの継承、`format`・`print`。
