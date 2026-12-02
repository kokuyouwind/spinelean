# 段階44: include Enumerable（2026-12-02）

docs/roadmap.md の L1 の続き。段階43 で次に回した、組み込みのモジュール `Enumerable` の include を意味論と BalasRuby に足した。
範囲は、ユーザーの「実装範囲はおすすめで進めてよい（最終的に全部やる）」（2026-12-02）に従ってスレッドで決めた。
候補には `step`・`each_with_object`（組み込みのクラス）・`format`・`print`・`Data#with` の一般の仕様もあったが、`include Enumerable` は
「each を書けば CRuby の Enumerable がそのまま使える」というふつうの Ruby の書き方で、ユーザーのクラスに `map`・`sum`・`find` などを
まとめて足せるので、この段階はこれ1つに絞った（ほかは次の段階の候補に残す）。

`Correct.lean` の主張の文面と凍結した主張（`DenoteCorrect`・`RunDenoteCorrect` など）は変えていない。`Expr`・`ClassDef` の構成子も増やしていないので、
`DenoteProof.lean` も変えていない。ほかの補題・`Specs/*.lean` の主張も変えていない。

CRuby 4.0.4 と Spinel（固定したタグ）で、出力・例外クラス・メッセージが一致することを先に確かめた（`tests/programs/enumerable.rb`・`score_card.rb`）。
食い違った形は Spinel のバグとして reports/ に下書きした（下記）。

## 何をしたか

- `Eval.lean`:
  - `enumerableMethods C`: `include Enumerable` を書いたクラス C に、CRuby の enum.c と同じ手順のメソッドを、意味論の式（`Expr`）の本体で写す
    （`ClassDef.inclMethods`。段階43 の `comparableMethods` と同じ作り）。どれも `self.each { |%x| ... }` で要素を1つずつ受け取り、
    ユーザーのブロックは `yield` で呼ぶ。写すメソッドは次の 30 個（別名を含む）:
    - `to_a`・`entries`（要素の配列）、`sort`（その配列の `sort`。`enum_sort` と同じ）
    - `map`・`collect`、`select`・`filter`・`find_all`、`reject`、`filter_map`、`partition`、`take_while`
    - `find`・`detect`、`find_index`（ブロックか値）、`include?`・`member?`（`%x == obj`。`rb_equal` と同じく要素の側の `==`）
    - `count`（全部・ブロック・値）、`sum`（初期値つき・ブロックつき）、`min`・`max`、`inject`・`reduce`（初期値はあってもなくてもよい）
    - `each_with_index`（self を返す）、`each_with_object(memo)`（memo を返す）、`first`・`first(n)`・`take(n)`、`any?`・`all?`・`none?`
  - 途中で答えが決まるもの（`find`・`first`・`include?`・`any?` など）は、CRuby の `rb_iter_break` と同じく `break` で `each` の呼び出しを終える。
    ユーザーのブロックの `break` は、`yield` で呼ばれたブロックの `break` と同じ道（`brkOut`）で、Enumerable のメソッドの呼び出しを終える
  - `min`・`max` は CRuby の `min_i`・`max_i` と同じく、`x <=> いまの値` の符号で入れ替え、nil なら ArgumentError（`rb_cmperr(x, いまの値)`。
    段階43 の `cmpChkE` を使う）。`sum` は `+` で足す（`enum_sum`）
  - `ClassDef.enumerableOk`: Enumerable を include するのは、親クラスがなく、Struct・Data でなく、引数をとらない `each` を本体で定義したクラス。
    `each` は `&blk` を受け取らず、`yield` に値を2つ以上渡さない（`Expr.yieldsOk`）。そのクラスを継承しない（印 `enumMarker`）
- `harness/ast.rb`: `include Enumerable` を読み、上のメソッドの名前をレシーバつきで呼べる名前にする。継承・Struct や Data への include・
  `each` のないクラス・引数のある `each`・`yield` に値を2つ以上渡す `each` は、場所つきで知らせる（`harness/balas_hints.rb` に説明と書き換えの案）
- 定理（`EnumerableLemmas.lean`）: `each` の高階の仕様 `EachYields`（段階5 の `bag_each` と同じ形: ブロックが不変条件を1つずつ進めるなら、
  `each` は要素の数だけ進めて終わる）から、`enum_sum_call`（和）・`enum_count_call`（要素の数）・`enum_max_call`（`xs.max?`）を示した。
  `Specs/ScoreCard.lean` で、3つの点を `yield` するスコアカードの `each` について `EachYields` を示し、`sum`・`count`・`max` の仕様を出した

## 決めたこと

- **Enumerable のメソッドは意味論の式で書いた**。`each` の呼び出し・ブロック・`break`・例外の行き先は、すでにある `sendBlock`・`yield` の意味を
  そのまま使う。Enumerable のための新しい評価の規則はなく、`Expr` の構成子も増えないので、凍結した定理の証明に手を入れずに済む
- **`each` が `yield` に値を2つ以上渡すクラスは扱わない**。CRuby の Enumerable は、渡された値の並びを、`to_a`・`select` では配列1つにまとめ
  （`rb_enum_values_pack`）、`map` では最初の値だけをブロックに渡す（`rb_yield_force_blockarg`）など、メソッドごとに扱いが違うため。
  `yield [a, b]` と配列1つにすれば、ブロックの `|a, b|` で分けて受け取れる（意味論も CRuby も同じ）
- **Float が絡む `sum` は意味論の対象外**。CRuby の `enum_sum` は、Float が出てくると Kahan-Babuska の加算に切り替えるため（素直に足すと値が違う）。
  String の `sum("")` や Integer どうしは `+` で足す
- **ブロックが要るメソッドをブロックなしで呼ぶ形（CRuby は Enumerator を返す）、`find(ifnone)`・`any?(pattern)`・`inject(:+)`・`min(n)`・
  `min { |a, b| ... }`・`sort { ... }` は意味論の対象外**。BalasRuby のプログラムを書き換えるときの道しるべは docs/balas-getting-started.md
- 写さなかったメソッド（`sort_by`・`min_by`・`group_by`・`tally`・`zip`・`each_slice`・`each_cons`・`uniq`・`to_h` など）は、`harness/ast.rb` が
  読まない（レシーバつきの呼び出しの名前にならない）。Hash のキーが Integer と String だけ、などの制限があるので、次の段階で必要なものから足す
- Comparable と Enumerable の両方を include してもよい（名前が重ならない）。要素が Comparable のオブジェクトなら、`max` などはその `<=>` を呼ぶ

## Spinel との差（reports/ に下書き。提出はしていない）

- `reports/2026-12-02-enumerable-each-not-stopped.md`: include Enumerable したクラスで、`map`・`select`・`inject` のブロックの `break`、
  引数なしの `any?` と `all?`・`none?` の打ち切り、`min`・`sum` の例外が、`each` を最後まで回してから効く（`each` に副作用があると出力が違う）。
  `find`・`first`・`include?` は CRuby と同じく途中で止まる

`tests/programs/enumerable_spinel_bugs.rb`（`# spinel-bug:` の印つき）で、CRuby と意味論が一致することを確かめている。

## 次の候補

`sort_by`・`min_by`・`max_by`・`group_by`・`tally`・`each_slice`・`zip` などの残りの Enumerable、Array・Range の `each_with_object`・`step`、
`format`・`print`、`Data#with` の一般の仕様、Comparable・Enumerable を include したクラスの継承、`include?`・`find` など途中で止まるメソッドの
一般の仕様（`EachYields` に「ブロックが break したら each が止まる」を足す）。
