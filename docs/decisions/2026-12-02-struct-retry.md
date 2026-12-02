# 段階41: rescue の else・retry と Struct（2026-12-02）

docs/roadmap.md の L1 の続き。段階39 で残した `rescue` の `else` と `retry`、L1 の `Struct` を意味論と BalasRuby に足した。
範囲は決定カードの推奨案（else と retry は「両方入れる」、Struct は「よく使う形をひととおり」）で進めた。
`Correct.lean` の主張の文面と凍結した主張（`DenoteCorrect`・`RunDenoteCorrect` など）は変えていない（証明だけを直した）。

## rescue の else と retry

### 何をしたか

- `Syntax.lean`: `Expr.rescueEx body arms handlers els hasElse`（`else` か `retry` を使う `begin ... rescue ... end`）と `Expr.retry`
- `Eval.lean`: 例外の種類 `Error.retry`、`retryO`・`rescueExO`。`rescueEx` は本体を評価し、正常に終われば `else` の節
  （`hasElse` でなければ本体の値）、例外なら `rescueO` で節を選び、節の本体が `retry` で終われば **同じ `rescueEx` を fuel を1つ減らして
  評価し直す**。`retry` は `(.error .retry, st)`。`hasWhile` は `retry` を true にする（終わらないかもしれない繰り返しなので、
  DSL から生成したプログラムに入らないことの検査 `NoWhile` と同じ扱い）
- `RubyM.lean`: `rescueLoop body arms hs els he c i st`（i が繰り返しの上限）と `rescueExM := rescueLoop ... c.fuel`、`retryM`。
  while と同じく、上限は文脈の fuel
- `DenoteProof.lean`: `rescueExO`・`retryO` の `*_congr`・`*_eventually`、`eval_of_rescueLoop`（評価器の fuel と `rescueLoop` の上限の対応）。
  `denote_of_eval_aux` は rescueLoop の場合を4つ目の連言として持つ
- `RetryLemmas.lean`: `rescueLoop_ok`・`rescueLoop_caught`・`rescueLoop_retry`・`rescueLoop_uncaught`
- `harness/ast.rb`: `else` の節か、節の本体の `retry` があれば `rescue_ex` に読む。`retry` は rescue の節の本体の中でだけ読む
  （ブロック・proc・メソッドの定義・while の条件の中は読まない。while の本体はそのまま）。rescue のない `begin ... else ... end` は読まない
- テストプログラム: `rescue_else_retry.rb`、`retry_attempts.rb`（定理の対象。`Specs/RetryAttempts.lean`）

### 決めたこと

- `else` の節は、本体が例外なしで終わったときだけ評価し、その値が `begin` の値になる（Ruby と同じ）。`else` の中の例外は、同じ `begin` の
  `rescue` では捕まえない（`rescueExO` は本体の結果にだけ `rescueO` を当てる）。`ensure` がついていれば、`else` の後に `ensure` を評価する
  （`ensure` は外側の `Expr.ensure` のまま）
- `retry` は、いちばん内側の `rescue` の節からその `begin` の本体の先頭に戻る。意味論では `Error.retry` として伝え、`rescueEx` が受け取る。
  節の外へ漏れた `retry` は ast.rb が読まないので起きない（意味論では未捕捉の `Error.retry` になる）
- 繰り返しの上限は while と同じく fuel。上限に達すると `outOfFuel`（意味論の対象外ではなく、fuel が足りないという結果）
- 定理 `Specs/RetryAttempts.attempts_call`: 1 ≤ limit、Spinel モードで limit が int64 に収まり、limit < c.fuel のとき、
  `attempts(n, limit)` は n ≤ limit なら max(n, 1)、そうでなければ -1 を返す（状態は変えない）

## Struct

### 何をしたか

- `Syntax.lean`: `ClassDef.struct : Option (List String)`（メンバーの名前）、`MethodDef.arityMsg`（引数の数の誤りのメッセージを変える）
- `Eval.lean`:
  - ヒープの印 `HeapObj.strct C xs`（段階40 の `HeapObj.cls` と同じく、クラスの定義を実行したときヒープの末尾に置く）。
    `userParent` は "Struct"、`classAncestors "Struct"` は `Struct`・`Enumerable`・Object の並び。`is_a?(Struct)`・`is_a?(Enumerable)` は
    ヒープを見る（`isAVH`）
  - `structMethods C xs`: `initialize`（足りない引数は nil。多すぎると ArgumentError「struct size differs」）・`to_a`・`to_s`・`inspect`
    （`#<struct C x=1, y=nil>`）・メンバーごとの読み出しと書き込み。オブジェクトはヒープに置き、メンバー x の値はフィールド `@x` に持つ
  - `==`・`!=` がヒープを見る: `eqH`（同じ番地なら true、クラスが違えば false、同じ Struct のクラスならメンバーを順に `==`）。
    これに合わせて二項演算の評価を `binopO`（両辺がヒープの値のときだけ `eqH`、ほかは `evalBinOp`）にした。`include?`・`count(x)` の比較
    （`countEqE`）も `eqH` を使う
  - 表示: `inspectV?`・`putsLinesV?`・`objToS?` に Struct の場合。自分自身を含む Struct の表示と `==` は意味論の対象外
  - `ClassDef.structOk`: メンバーは1つ以上で重ならず、予約した名前でない。本体は `def` だけで、`initialize`・`to_a`・メンバーと同じ名前・
    インスタンス変数への代入を書かない。Struct のクラスを継承する形は `ClassDef.ok` が外す（すぐ上のクラスの initialize に `arityMsg` がある）
- `RubyM.lean`: `binop` は `binopO`。`RubyMLemmas.lean`: `binop_run` に「左辺がヒープの値でない」前提を足し、値の種類ごとの `rfl` の補題
  （`binop_int`・`binop_str`・…・`binop_r_int` など）を `rubym` に入れた。既存の仕様の証明はこれらに置き換えた
- `StructLemmas.lean`: `struct_reader_call`・`struct_writer_call`
- `harness/ast.rb`: トップレベルの `C = Struct.new(:a, ...)`（引数のない `do ... end` の中に `def` を書ける）と `class C < Struct.new(:a, ...)`。
  Symbol だけの引数、`keyword_init:` なし。本体はインスタンス変数・`&blk`・`initialize`・`to_a`・`to_s`・`inspect`・メンバーと同じ名前の
  `def` を書かない。Struct がすでに持つメソッドの名前（`size`・`each`・`to_h` など）はメンバーにしない。ほかの場所の `Struct.new`・
  Struct のクラスの継承は読まない。`is_a?(Struct)` を読む
- `Lift.lean`: `arityMsg` のあるメソッドは持ち上げない（DSL には Struct がない）
- テストプログラム: `struct_basic.rb`、`struct_vec.rb`（定理の対象。`Specs/StructVec.lean`）

### 決めたこと

- **メンバーをインスタンス変数のフィールド `@x` に置く**。Ruby の Struct のメンバーはインスタンス変数ではないが、BalasRuby では Struct の本体に
  インスタンス変数を書かせないので、名前が重ならず、外から見分けられない。これでヒープ・読み出し・書き込みの補題を段階4 から使い回せる
- **`==` はヒープを見る**。Struct は値として比べる（Ruby の `Struct#==`）ので、番地ではなくメンバーを比べる必要がある。ふつうのクラスの
  オブジェクトの `==` は、これまでどおり番地が同じかどうか（`Object#==`）。メンバーにヒープの値（配列など）を持つ Struct どうしの比較は、
  配列の `==` が番地で比べる意味論の都合で、別々に作った同じ中身の配列を等しくしない。この場合はテストプログラムに入れていない
- Struct のメソッドのうち `to_h`・`members`・`each`・`[]`・`eql?`・`hash` と Enumerable のメソッドは入れていない。呼ぶと意味論の対象外
  （`C#f` が見つからない）。CRuby では動くが、意味論は答えを出さないので、食い違いではなく「対象外」になる
- `to_s`・`inspect` を定義し直す形は読まない（CRuby では `inspect` と `to_s` の関係が Struct で特殊なため）
- 定理 `Specs/StructVec.dot_call`・`scale_call`: Struct.new のブロックに書いたメソッド（内積とメンバーの書き換え）の仕様
