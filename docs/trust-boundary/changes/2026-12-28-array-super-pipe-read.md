# Array の子クラスの super(n, x) と、先読みの後の IO#read(n)（2026-12-28）

docs/decisions/2026-12-28-array-super-pipe-read.md

## 信頼する基盤

- `harness/source_rewrite_core_subclass.rb` は、ブロックが渡りうる `super(n, x)` で、引数を全部使う。書いたブロックや `&b` のある形も読む
- `harness/library_sources/files.rb` の `read(n)` は、先読みの残りより多く読むとき、CRuby と同じだけ続きも先に読む
