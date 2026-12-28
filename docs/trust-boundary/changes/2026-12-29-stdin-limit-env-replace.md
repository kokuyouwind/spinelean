# 標準入力の gets(n) の終わり、ENV.replace の例外、引数のない lambda の given（2026-12-29）

docs/decisions/2026-12-29-stdin-limit-env-replace.md

## 信頼する基盤

- `harness/source_rewrite_input_pieces.rb` の `gets(n)` は、文字の終わりまで読んで行を読み切ったとき、空の行を戻さない
- `harness/library_sources/env.rb` の `replace` は、組ごとに名前を値より先に調べる
- `harness/source_rewrite_procs.rb` は、呼ばれるところを全部は追えない Proc の `f.call(*xs, k: v)` を、lambda のあるファイルでは書き換えない
