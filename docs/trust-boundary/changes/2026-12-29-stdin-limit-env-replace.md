# main の全体チェックで見つけた、読み方の誤りの直し（2026-12-29）

docs/decisions/2026-12-29-stdin-limit-env-replace.md

## 信頼する基盤

- `harness/source_rewrite_input_pieces.rb` の `gets(n)` は、文字の終わりまで読んで行を読み切ったとき、空の行を戻さない
- `harness/library_sources/env.rb` の `replace` は、組ごとに名前を値より先に調べる
- `harness/source_rewrite_procs.rb` は、呼ばれるところを全部は追えない Proc の `f.call(*xs, k: v)` を、lambda のあるファイルでは書き換えない
- `harness/source_rewrite_super.rb` は、extend したモジュールが持つ名前では、オブジェクトのメソッドとクラスの関数の super をまとめて書き換える
- `harness/source_rewrite_visibility.rb` は、上のクラスで見えないメソッドを開き直した本体が定義し直すとき、いまの可視性を変数で持つ
- `harness/library_sources/stdio.rb`・`files.rb` の `printf_on` は、IO でも StringIO でもない値に `printf` を呼んで断らせる
- `harness/ast.rb` は、かっこも引数もない呼び出しの名前がもうあるかを、別のトップレベルのクラスの def では判断しない
- `harness/source_rewrite_namespaces.rb` は、`equal?` などの受け手か引数の中に、ほかの呼び出しを挟んだクラスの `name` があるファイルを読まない
- `harness/source_rewrite_cursors.rb` は、`*r` のあるブロックや `&:f` を渡す `to_h`・`select` などの受け手が Hash なら、対象外で止める
- `harness/source_rewrite_error_fields.rb` は、Object などの組み込みのメソッドを private にするファイルを書き換えない
