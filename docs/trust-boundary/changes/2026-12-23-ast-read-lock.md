# 複数のスレッドから AST を読んでも1つずつ読む（2026-12-23）

- `harness/ast.rb` の `SpinelAst.program` と `SpinelAst.problems` は、読んでいる途中の状態をモジュールに持つ。差分テストのうち
  `math-more-check`・`sort-enum-check`・`sym-block-check` は、これをロックなしで複数のスレッドから呼んでいて、読み取りが例外で止まることや、
  違う AST になることがあった。2つのメソッドの入口で `Mutex` を取り、1つずつ読むようにした
- 1つのスレッドから呼ぶときの読み方は変わらない。証明と意味論は変わらない
- `make ast-threads-check` が、4本のスレッドで読んだ AST が1つずつ読んだものと同じかを確かめる
