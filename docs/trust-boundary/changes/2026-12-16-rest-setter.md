# 段階287: 可変長引数・呼び出しの `*xs`・代入のメソッドと Observable の通知

docs/decisions/2026-12-16-rest-setter.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`table_call_rest`** | 可変長引数 `*r` のあるメソッドの呼び出しは、入りきらない引数を新しい配列（ヒープの末尾）にまとめて `r` に入れ、本体を実行する（RestLemmas.lean） |
| **`table_splat`**・**`table_splat'`** | `o.%splat(:m, xs)`（`o.__send__(m, *xs)`・`o.m(*xs)`）は、配列の要素を並べて `o.m(...)` を呼ぶのと同じ（RestLemmas.lean） |
| **`table_ivar_defined`**・**`table_respond_to`** | `defined?(@x)`・`respond_to?(:m)` のメソッド表の呼び出しの形（`notTaken`: 表が内部の名前を横取りしない） |
| **`hashRefKeyO_obj`**・**`hashObjKeyOk_append`**・**`objKey_ne`** | オブジェクトをキーにする Hash の補題 |
| **`notify_unchanged`** | changed でなければ `notify_observers(*xs)` は誰にも通知せず nil（Specs/Observable.lean、tests/programs/observable.rb） |
| **`notify_changed`** | changed なら、`@observer_peers` の組の順に `o.f(*xs)` を1回ずつ呼び（`Notified`）、`@observer_state` を false に戻して false を返す |
| **`add_observer_new`** | 新しい観測する側の登録は、組の末尾に足す（通知は登録した順） |
| **`prog_tables`** | ファイルのクラスが上の定理のメソッド表の前提を満たす |
| **`GenFn.codegen_rest`**・**`RecFn.codegen_rest`** | コード生成器が作るメソッドは可変長引数を持たない（NoWhile.lean） |
| **`invokeDefO_eq`**・**`invokeDefN_congr`**・**`invokeDefN_eventually`** | 可変長引数で分けた `invokeDefO` の形と、fuel を増やしても結果が変わらないこと（DenoteProof.lean） |

Specs/Observable.lean の `program_output` は tests/programs/observable.rb 全体の出力（両モード）。tests/programs/rest_setter.rb は差分テストだけ。

## 主張の変更

凍結した主張は変えていない。補助の補題に前提を足した（どれも「可変長引数を持たないメソッド」の前提で、既存の使い方では
`rfl` か既定の引数 `no_rest` が自動で示す）:

- `table_call`・`table_call_pure`・`table_call_error`・`table_call_ret`（RubyMLemmas）、ObjectLemmas・BlockCtlLemmas・ProcLemmas・
  BlockReturnLemmas・YieldLemmas・ReturnLemmas・RangeLemmas・ProcReturnLemmas・DataLemmas・UniqPlainLemmas の呼び出しの補題、
  Specs/IntArrays・DateJd・AliasMethod の補題: 既定の引数 `(hrest : m.rest = none := by no_rest)`
- GenProof・GenRangeError の section の前提 `hmr : md.rest = none`、`raises_call_body` の `hmr`: 呼ぶ側は `f.codegen_rest`
- `ivar_defined_heap`: `%splat` と別の名前であることを証明の中で足した（主張は同じ）

可変長引数のないメソッドの `invokeDefO` は前とまったく同じ式なので、これらの前提は弱める変更ではなく、新しい形
（可変長引数）を除くための前提。

## 意味論の範囲

- `MethodDef.rest`（可変長引数）、`MethodDef.restDef`、`restArityTag`（`expected 1+` の ArgumentError）
- `objIntrospect` の `%splat`（呼び出しの `*xs`。配列か nil）
- クラスのメンバーに代入のメソッドの名前 `x=`（`isSetterName`）
- 対象外: 可変長引数のメソッドにブロック・`&p` を渡す呼び出し（`restBlockOom`）、配列でも nil でもない `*x`
- テストプログラム: tests/programs/rest_setter.rb・observable.rb（CRuby・Spinel と一致）

## 信頼する基盤

`harness/ast.rb`:

- `def f(a, b = 1, *r)` の `rest`（名前のない `*`・後ろの必須の引数は読まない、可変長引数のメソッドの中の引数なしの `super` は読まない）
- 呼び出しの `*xs`（最後の引数1つ。ファイルのクラスのメソッド・`__send__`・`send` だけ）を `%splat` に読む
- `o.x = e`（クラスに def で書いた代入のメソッド）を、値が e になる形に読む（隠れた変数 `%asgnNr`・`%asgnNv`）
