# クラスの値の new・比較と、フックを実際に呼ぶこと

docs/decisions/2026-12-23-class-hooks.md

## 補題と定理

- `ClassValueLemmas.lean`: `dispatchO_class_new`（クラスの値の `new` は、そのクラスの initialize を呼ぶ）
- `Specs/ShapeRegistry.lean`: `inherited_call`（フックは登録の配列の末尾にそのクラスを足す）、`build_call`（`i` 番目に登録したクラスのオブジェクトを作る）、
  `scale_call`（どのクラスのオブジェクトでも、`scale` は同じクラスのオブジェクトを返す）、`inherited_then_build`（登録したクラスは必ず作れる）、
  全体の出力 `program_output`

## 主張の変更

主要定理の主張は変えていない。

## 意味論の範囲

足したもの: クラスの値の `new`・`<`・`<=`・`>`・`>=`・`<=>`・`superclass`・`include?`、クラスの値へのクラスの関数の呼び出し、クラスの値の `raise`
（組み込みの例外クラスだけ）、本体を区切ったクラスの定義（`ClassDef.again`）。

テストプログラム tests/programs/class_hooks.rb・included_hook.rb・class_new_compare.rb・class_function_inherit.rb・shape_registry.rb・
class_super_self_spinel_bugs.rb・class_compare_object_spinel_bugs.rb。

## 信頼する基盤

- `harness/ast_class_body.rb`（新しいファイル。`harness/ast.rb` が読み込む）: フックを呼ぶ時点、クラスの本体の区切り、クラスの関数の継承・`extend`・`super`、
  クラス自身のインスタンス変数の読み替え。誤りがあれば、Ruby と違う順にコードが動くプログラムについての証明になる
- `harness/source_rewrite_namespaces.rb`: フックのあるファイルでも、モジュールの中のモジュールを外に出すようにした
- `spinel-sem lean-src` は、区切った2つ目からの定義に `«C%2»` のような名前をつけ、同じメソッドは1度だけ書き出す
