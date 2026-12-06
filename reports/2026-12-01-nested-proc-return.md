# 下書き: proc や lambda の本体の中で作った proc の `return` が、その proc から戻るだけになる

> このファイルは matz/spinel への報告候補の**下書き**です（未提出。提出するかどうかは人間が判断する）。
> 見つけた経緯: 段階16（2026-12-01）で、作ったメソッドが動いている間の proc の `return` を意味論に足すときに、
> CRuby 4.0.4 と固定した Spinel を比べた。メソッドの本体・`yield` のブロック・`each` のブロック・`&blk` に渡すブロックの中で作った proc は
> CRuby と一致し、`proc { }`・`lambda { }` の本体の中で作った proc だけが違った。
> テスト: `tests/programs/proc_return_nested.rb`（`# known-diff: spinel-nested-proc-return`）。意味論の Spinel モードは、
> 本体に `return` を含む proc を書いた Proc の呼び出しを対象外（`nestedProcRetSpinel`）にしている。
> 束: T2・優先度: S

---

## `return` in a proc created inside another proc or lambda only leaves the inner proc

Environment: spinel 2026.10.25 (2814693f6) [gcc 13.3.0]. Compared with CRuby 4.0.4.

```ruby
def in_lambda
  l = lambda { pr = proc { return 1 }; pr.call; 2 }
  puts l.call
  3
end
puts in_lambda
# CRuby:  1, 3   (the proc's return leaves the lambda)
# Spinel: 2, 3

def in_proc
  p = proc { q = proc { return 5 }; q.call; 6 }
  p.call
  9
end
puts in_proc
# CRuby:  5   (the inner proc's return leaves in_proc)
# Spinel: 9
```

A `return` inside a proc returns from the method (or lambda) where the proc was created, even when that proc is
written inside another proc's body. Spinel seems to treat the enclosing proc body as the inner proc's home, so the
`return` only ends `pr.call` / `q.call`. The same `return` in a proc created directly in a method body, in a block
passed to `yield`, `each`, or a `&blk` method works as in CRuby (`test/proc_return_nested_lifted_blocks.rb` covers the
block case).

Expected: the same output as CRuby.
