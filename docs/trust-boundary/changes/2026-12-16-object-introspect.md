# オブジェクトのキー・respond_to?・__send__・defined?(@x)・モジュールのインスタンス変数

docs/decisions/2026-12-16-object-introspect.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`respond_to_defined`**・**`respond_to_undefined`** | `respond_to?(m)` はメソッド表に `C#m` があれば true、なく Object も持たない名前なら false（`ObjectIntrospectLemmas.lean`） |
| **`send_target`**・**`invokeO_send`** | `v.__send__(:m, ...)` は `v.m(...)` と同じメソッドを同じ引数で呼ぶ |
| **`ivar_defined_heap`** | `defined?(@x)` は、インスタンス変数の表に `@x` があれば `"instance-variable"`、なければ nil |
| **`hashObjKey_set`**・**`hashObjKey_get`**・**`hashObjKey_key`**・**`hashLookup_insert_ref`** | ヒープのオブジェクトのキーは同一性（クラスと番地）で比べる。`[]=` で入れたオブジェクトで引くと入れた値、別のオブジェクトで引くと元のまま |
| **`inclToMethods_heap`** | インスタンス変数に代入するモジュールを include したクラスは、initialize の先頭でオブジェクトをヒープに移す |

テストプログラム `tests/programs/object_introspect.rb` の全体の出力の定理（`Specs/ObjectIntrospect.lean`、両モード）。

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。`invokeO_congr`・`invokeO_eventually`（DenoteProof）は、
`invokeO` に足した枝（`objIntrospect` の `__send__` が呼ぶ `invokeDefO`）の分だけ証明を足した。

## 意味論の範囲

- 広げた: モジュールのメソッドの中のインスタンス変数への代入（include したクラスをヒープに置く）、`defined?(@x)`、
  ユーザーのクラスのオブジェクトの `respond_to?`・`__send__`・`send`、ヒープに置いたオブジェクトを Hash のキーにする `[]`・`[]=`・
  `key?` の仲間・`fetch`・`delete`
- 前に読めていたプログラムの意味は変わらない（どれも前は読まないか、意味論の対象外だった形）

## 信頼する基盤

変わらない（`harness/ast.rb` の読み取りに `defined?(@x)` と `respond_to?`・`__send__`・`send` を足した）。
