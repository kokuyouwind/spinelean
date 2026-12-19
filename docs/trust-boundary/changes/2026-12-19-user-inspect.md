# ユーザーのクラスの inspect と p・puts・print

docs/decisions/2026-12-19-user-inspect.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `table_inspect_obj`・`table_inspect_obj_default` | `InspectLemmas.lean`。内部のメソッド `%inspect` は、値オブジェクトのクラスに `inspect` があればそれを呼び、なければ既定の表示の印 `inspectDefaultMark` を返す |
| `showO_plain`・`mapShowO_plain` | `InspectLemmas.lean`。オブジェクト・配列などでない値の `p` の表示は `inspectV?` のとおりで、状態を変えない |
| **`pD_obj_inspect`**・**`pD_obj_default`** | `InspectLemmas.lean`。`p obj` はクラスの `inspect` が返した ASCII の String を1行書く。`inspect` がなければ `#<C:0x0000000000000000 @a=1, @b=2>`（値は `inspectV?`）を1行書く |
| `pM_show` | `PLemmas.lean`。どれかの値の `inspect` が `inspectTop?` で決まらないとき、`p` は値ごとに表示して書く（`pLinesO`） |
| `mapShowO_eventually`・`mapPairsShowO_eventually`・`showO_eventually`・`pLinesO_eventually`・`pD_eventually`・`pD_congr` | `DenoteProof.lean`。評価器と翻訳の一致（`denote_correct`）を、ユーザーの `inspect` を呼ぶ `p` に広げるための補題 |
| `Env.lookup_put`・`Env.lookup_put_self`・`Env.lookup_put_of_ne`・`Env.put_of_not_mem`・`lookup_map_put` | `RubyMLemmas.lean`。位置を変えずに値を書き換える `Env.put` の読み出し |
| `mapM_printToS_of_noObj` | `FormatLemmas.lean`。オブジェクトを含まない `print` の値の文字列 |
| `topStep_of_pD` | `SpecSupport.lean`。ユーザーの `inspect` を呼ぶ `p` の文の一般の形 |
| **`show_call`**・**`show_cell_call`** | `Specs/InspectPoint.lean`（tests/programs/inspect_point.rb）。`show(x, y)` は `Point#inspect` の `(x, y)` を1行書き、`show_cell(v)` は既定の `#<Cell:0x0000000000000000 @v=v, @next=nil>` を1行書く。どちらも作ったオブジェクトを返し、ほかの状態は変えない |
| `point_inspect`・`point_new`・`cell_new`・`isAscii_toString_int` | `Specs/InspectPoint.lean`。`Point#inspect` は `(x, y)` を返す。`Point.new`・`Cell.new` の値（インスタンス変数の並び） |
| `program_output` | `Specs/InspectPoint.lean`。inspect_point.rb 全体の出力 |

## 主張の変更

凍結した主張は変えていない。意味論を広げたため、次の補題の主張が前のままでは偽になるので変えた（2026-12-19 にユーザーが承認）。

- `pM_outOfModel`（PLemmas）を消し、`pM_show` に置き換えた。前は「`inspectTop?` で決まらない値の `p` は意味論の対象外」。
  いまはユーザーのクラスのオブジェクトが表示できるので、その場合の結果を `pLinesO` で与える
- `topStep_of_p`（SpecSupport）に前提 `(vs.mapM (inspectTop? st1.heap)).isSome` を足した。前は `pO` の結果をそのまま使えたが、
  いまは `inspectTop?` で決まらない値（ユーザーのオブジェクト）では `pO` を通らない。一般の形は新しい `topStep_of_pD`
- `pM` が翻訳の呼び出し `call` を引数に取るようになった（ユーザーの `inspect` を呼ぶため）。`pM_*` の補題は `pM call ...` の形になった。
  `eval_pOut`・`denote_pOut`（DenoteProof）も `pD` で書いた
- インスタンス変数の代入が、すでにある名前ならその位置のまま書き換える（`Env.ivarUpd`）ようになったので、代入の結果を書く補題の
  右辺を `Env.set` から `Env.ivarUpd` にした: `ivarSetO_of_ctor`（Eval）・`ivarSetO_ref`（HeapLemmas）・`ivarSet_run_of`（ObjectLemmas）・
  `struct_writer_call`（StructLemmas）・`ivar_chain_run`・`recordFields`（DataLemmas）。名前に `%` を含む組み込みの内部の欄は `Env.set` のまま
- Specs の手で書いた仕様のうち、フィールドの並びを書いていたものを `Env.put` の並びにした: Ip4Addr・Ip6Addr の `maskedFields`・
  `netFields`・`hostFields`・`set_call`、StructVec の `writer_x`・`writer_y`・`scale_call`、Observable の `@observer_state`・
  `@observer_peers`・`@calls`・`@count` を書く補題。値の読み出し（`Env.lookup`）は前と同じで、変わったのは並びだけ

## 意味論の範囲

- `p obj`（ユーザーのクラスのオブジェクト。値オブジェクトもヒープのオブジェクトも）: クラスに `inspect` があれば呼び、ASCII の String
  （リテラルでも書き換えた String でも、ASCII のバイトだけのバイト列の String でも）ならそれを書く。String でない値・ASCII でない文字を含む String は対象外。`inspect` がなければ
  既定の `#<C:0x0000000000000000 @a=1, @b=2>`（インスタンス変数は最初に代入した順、値はそれぞれの `inspect`）。配列・Hash・Struct の
  要素の中のオブジェクトも同じ。表示の途中で配列などが書き換わったら対象外（要素を1つ表示するたびに確かめる）
- `puts obj`・`print obj`・`puts [obj, 1]`: `#<C:0x0000000000000000>`
- `inspect` を予約した名前から外した（ユーザーのクラスで定義できる）
- 対象外のまま: 既定の `obj.inspect`・`obj.to_s` を値として使う形、式展開 `"#{obj}"`、`[obj].inspect`

## 信頼する基盤

- 差分テストの比較（`harness/runners.rb` の `normalize_addresses`）は、CRuby・Spinel・意味論の出力の `#<名前:0x` と16桁の16進数を
  `0x0000000000000000` に置き換えてから比べる。アドレスは実行ごとに変わり、意味論は固定の文字列を書くため。名前が大文字で始まり、
  16進数がちょうど16桁（後ろに16進の文字が続かない）のときだけ置き換えるので、ほかの出力は変えない
