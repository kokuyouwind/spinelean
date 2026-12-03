# 段階56: StopIteration#result と、値を使う位置の loop（2026-12-03）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階55 の「次の候補」から
StopIteration#result（値を使う位置の `loop`）を選んだ。Range・Hash の `find`・`any?` と、ブロックなしの `each_with_index` の
Enumerator、`chunk {}.each` は次の段階に回した。

## 何が問題だったか

CRuby の `loop` は、ブロックの中で StopIteration が上がると、その例外の `result` を返す。`Enumerator#next` が上げる
StopIteration の `result` は、回していたメソッドの戻り値（`ary.each` なら配列そのもの、`n.times` なら `n`）になる。
段階51 までの意味論の例外 `Error.exc` はクラス名とメッセージしか持たないので、値を使う位置の `loop`（`%loop_v`）が
StopIteration で終わると意味論の対象外にしていた。

## 決めたこと

### 例外に3つ目の値 `result` を持たせる（既定値 nil）

`Error.exc : String → String → (result : Value := .nil) → Error` にした。`Value.exc`（`rescue => e` で束縛する値）にも
3つ目の値を足した（こちらは再帰する型なので既定値は付けられず、明示する）。

- 凍結した `Correct.lean` の文面（`.exc "RangeError" msg` など）は既定値で `.exc "RangeError" msg .nil` と読めるので、**文面を変えずに型が通り、
  意味も「result が nil の例外」で今までと同じ**。凍結した主張は変えていない
- 型の外から作る例外（`raise`、整数のあふれ、組み込みのメソッドの誤り）はすべて result が nil。CRuby でも
  `raise StopIteration` の `result` は nil
- パターンの `.exc c m` は既定値が埋まって「result が nil の例外」だけに合ってしまうので、例外を受け止める側（`rescueO`・`handleO` など）は
  3つの値を名前で受ける形に書き直した

### StopIteration#result を作る・読む

- 内部の String のメソッド `%stop_iteration`（`"msg".%stop_iteration(r)` が `.exc "StopIteration" msg r` を上げる）と、例外の値の
  `result`（StopIteration のときだけ）・`%result`（内部用）を足した。`evalSend` の match に直接足すとカーネルの型検査が重くなったので、
  最後の腕から呼ぶ別の関数 `evalSendMore` に置いた
- Enumerator の `next`・`peek` の回し直し（`%each_pack` を最初から回す）のブロックは、止まらない回では nil を返すようにした
  （CRuby の Fiber の `yield` が `next` の側から nil を受け取るのと同じ）。回し終えた値を局所変数 `%res` に受け、`@%result` に覚えてから
  StopIteration を `@%result` つきで上げる。終わった Enumerator の `next`・`peek` は `@%result` で上げ直す
- `%loop_v` は `rescue StopIteration => %stop` で受け、`%stop.%result` を返す。値を使わない位置の `%loop` は今までどおり nil を返す

### CRuby との違い（Spinel のバグの候補）

`ary.map` の Enumerator を `next` で最後まで回したときの result は、CRuby では `next` がブロックに返した nil を集めた `[nil, nil]`、
`select` では `[]` になる。意味論は回し直しのブロックが nil を返すので CRuby と一致する。Spinel は要素の配列を返す
（`reports/2026-12-03-stop-iteration-result-map.md`、`tests/programs/spinel_bug_stop_iteration_result_map.rb`）。

## 定理の主張の変更

凍結した主張（`Correct.lean`・`DenoteCorrect`）は文面も意味も変えていない。意味論が result を持つようになったので、例外の値について
述べる補題を、**result を任意にした形（強める方向）か、result を正しく述べる形**に書き直した。

| 補題 | 変更前 | 変更後 |
|---|---|---|
| `raiseVM_exc`・`rescueM_*`・`ensureM_exc`・`retryO_exc`・`rescueLoop` の補題、`binop_exc` など | `.exc cls msg`（result は nil） | `{rv}` で任意の result の `.exc cls msg rv`（変更前は `rv := .nil` の系） |
| `loop_while`・`loop_stops` の前提 | 本体が `∃ m s', ... .exc "StopIteration" m` で止まる | `∃ m r s', ... .exc "StopIteration" m r`（前提が弱くなり、主張は強くなる） |
| `arr_enum_next_end` | StopIteration（result は nil） | StopIteration の result が配列そのもの `.ref "Array" b` |
| `arr_enum_scan_end` | `%each_pack` が止まらずに終わる | 終わりの値が `.ok (.ref "Array" b)` であることも述べる |
| `enum_next_end`・`enum_peek_end`・`enum_next_end_r`・`enum_peek_end_r` | `.exc "StopIteration" msg`（nil） | `∃ res`、result は `res` で、Enumerator の `@%result` に `res` が入る（`enumResultOf`） |
| `enum_next_done`・`enum_peek_done` | `.exc "StopIteration" msg`（nil） | result は Enumerator の `@%result`（`enumResultOf st.heap a`） |

`arr_enum_next_end`・`enum_*_end` の変更前の主張は、変更後の意味論では偽になる（result が nil でない）。これは主張を弱めたのではなく、
意味論の拡張（例外に result を持たせた）に合わせて、同じことを正しく述べ直したもの。終わりの補題は result を `∃ res` で述べるが、
配列の Enumerator では `arr_enum_next_end` が具体的な値を与える。

新しい定理: `loop_value`（値を使う位置の `loop` の一般の仕様。本体が不変条件を進めるか StopIteration で止まるなら、`loop` は
その result `r` を返し `Q r` が成り立つ）、`arr_enum_pack_stops_v`（`arr_enum_pack_stops` を戻り値つきに強めたもの。旧定理はこれから導く）、
`Specs.LoopResult.drain_call`（`e = xs.each; loop { e.next }` はどんな配列でもその配列そのものを返す）。

## 信頼する基盤

`loop { ... }` を `%loop`・`%loop_v` に読む `harness/ast.rb` の読み替えは段階51 から変わらない。`harness/ast.rb` に、例外の値の
`result` を受け手つきの呼び出しとして読ませる1行を足しただけ（`ENUMERATOR_SENDS`）。信頼する基盤は増えも減りもしていない。
回し直しが CRuby の Fiber と同じ値になること（result を含む）は、段階51 と同じく手順の読みと差分テスト
（`tests/programs/stop_iteration_result.rb`）による。
