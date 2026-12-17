# catch・throw、method(:name)、Math.hypot・Math.atan2

docs/decisions/2026-12-18-catch-throw-method.md・2026-12-18-math-hypot-atan2.md

## 意味論の範囲

- `catch(tag) { ... }`・`throw tag, v`（Symbol のタグ）。受け手のない `throw` は `UncaughtThrowError`（`ArgumentError` の下）
- `method(:f)` の Method オブジェクト（`call`・`[]`・`===`・`to_proc`・`arity`・`parameters`・`name`、`is_a?(Method)`）
- `Math.hypot`・`Math.atan2`（丸めの境目に近い値は対象外）

## 信頼する基盤

`harness/ast.rb`: レシーバなしの `catch`（ブロックつき、タグ1つ）を `%catch` のブロック呼び出しに、`throw` を `%throw` の呼び出しに、
`method(:f)` を `Method.new(lambda, :f)` に読む（`catch` を使うプログラムでは隠れた定数 `$%catch` を最初に作る）。
`&method(:f)` は lambda を渡す。`Math.hypot`・`Math.atan2` を読む。`is_a?(Method)`・`rescue UncaughtThrowError` を読む。
