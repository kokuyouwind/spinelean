# Struct の dig・===・Enumerator、Regexp のブロックつき match・~・timeout、String のブロックなしの each_line

docs/decisions/2026-12-16-struct-regexp-string-rest.md

## 主張の変更

凍結した定理の主張・既存の補題の主張は変えていない。

## 意味論の範囲

- Struct（`structMethods`・`structIndexMethods`）: `===`（`==` を呼ぶ）と `dig`（`structDigM`。選び方は `[]` と同じ `structPickWithE` で、外れは nil）を
  足した。Enumerable の本体を `enumrWrapM` に通し（ブロックなしなら Enumerator）、`cycle` を足した。`lazyEE` の元に Struct を足した
- `enumMoreMethods` の `sized`（`size` を定義するクラス）の `each_slice`・`each_cons` を、意味論の対象外から CRuby の `limit_by_enum_size`・
  `enum_size_over_p` を写した形（`enumSizeLimitE`）にした。`sized` が false の本体は前と同じ式
- Regexp（`regexpMethods`）: ブロックつきの `match`、`~`（nil）、`timeout`（nil）
- String: ブロックなしの `each_line(sep)` は `each_line` を覚えた Enumerator（`strEachLineEnumrM`、`enumrKinds` の末尾、`size` は nil）。
  `each_line` を `builtinMethodNames` から `primEnumrNames` に移した（ブロックつきは前と同じ `strValBlockO`・`strBlockO`）。書き換えできる String の
  ブロックなしの `each_line` も Enumerator にした（`strRefSendO`。`each_char`・`upto` は前と同じく対象外）。DenoteProof の `strRefSendO_congr`・
  `strRefSendO_eventually` の場合分けをそれに合わせた（主張は同じ）

テストプログラム tests/programs/struct_dig_pattern.rb・struct_dig_spinel_bugs.rb・regexp_match_block.rb・string_each_line_enum.rb。

## 信頼する基盤

`harness/ast.rb`: `timeout` をレシーバつきの呼び出しに、`each_line` をブロックなしで読む名前（`ENUMERATOR_SENDS0`）に、`match` をブロックつきで
読む名前に足した。`$~` を読むスコープでは `~` を `$~` を書く名前（`RE_SETTERS`）として読まない。`$_` は前と同じく読まない（`~re` が nil になる前提）。
