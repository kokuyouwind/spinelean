# クラスの本体の定数・クラスの関数・引数のない private・Array.new

docs/decisions/2026-12-13-class-consts-functions.md

## 主張の変更

変えていない。

## 意味論の範囲

- `ClassDef.ok`: モジュールでないクラスも `smethods`（クラスの関数 `def self.f`）を持てる。`ClassDef.methodsIn` はクラスの関数も
  `C.f` の名前でメソッド表に入れる
- `reservedMethodNames` から `allocate` を外した（インスタンスメソッドの `allocate` は `C.new` を変えない）
- tests/programs/class_consts_functions.rb、tests/spinelean/class_consts.rb

## 信頼する基盤

`harness/ast.rb` の読み替えを足した: クラスの本体の定数 `K = e` を定義の直後の `const_set "C::K"` に、本体の中の `K` を
`const "C::K"` に（字句のスコープ）、`def self.f` を `smethods` に、`C.f(...)` を `call "C.f"` に、`Array.new(n[, v])` を `[v] * n` に、
`'s'.freeze` を `'s'` に。引数のない `private` の後のメソッドを self 以外のレシーバで呼ぶ形は読まない。断る形は決定の記録に。
