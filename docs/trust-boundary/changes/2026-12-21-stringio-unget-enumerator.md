# StringIO の ungetc・ungetbyte・binmode と、ブロックなしの each_*

docs/decisions/2026-12-21-stringio-unget-enumerator.md

## 補題と定理

新しい定理はない。下の2つの補題の前提を足し、Enumerator の `%next_ok` を開く補題（EnumNextLemmas・EwiEnumLemmas・EnumPeekLemmas・
EnumPrimLemmas）の証明を、足した枝（受け手が StringIO か）を閉じるように直した。

## 主張の変更

凍結した主張は変えていない。既存の補題の主張に前提を足した（意味論の誤りを直したため。どれも受け手が StringIO・Enumerator でないことで、
既存の使い方ではいつも成り立つ）。

| 補題 | 変更前 | 変更後 | 理由 |
| --- | --- | --- | --- |
| `enum_rewind` | どの受け手 `r` でも `rewind` は self を返し状態を戻す | 前提 `isAV r "StringIO" = false ∧ isAV r "Enumerator" = false` | CRuby の `rewind` は受け手の `rewind` も呼ぶ。StringIO の受け手は意味論の対象外にし、Enumerator の受け手はその `rewind` も呼ぶようにした（ヒープの内側の Enumerator も変わる） |
| `plain_nextOkNil` | 受け手が Enumerator・Hash・配列でなければ `%next_ok` は nil | 前提 `isAV v "StringIO" = false` も | StringIO の上の Enumerator の `next` は回し直すと値を飛ばすので対象外にした |

## 意味論の範囲

StringIO の `ungetc`・`ungetbyte`（ASCII の Integer と正しい UTF-8 の String、文字の境目だけ）、`binmode`（のあとの書き込み・押し戻し・
`string=` は対象外）、`each_codepoint`、ブロックなしの `each_byte`・`each_char`・`each_codepoint`・`each_line`・`each`（Enumerator）を足した。
StringIO の上の Enumerator の `next`・`peek` と、受け手が StringIO の Enumerator の `rewind` を対象外にした（前は値を飛ばす・
CRuby と違う値だった）。受け手が Enumerator の Enumerator の `rewind` は、CRuby と同じく内側の `rewind` も呼ぶようにした（前は呼ばず、
内側も外部イテレータに使うと CRuby と違う値だった。Spinel は呼ばない）。どれも意味論の誤りの修正。Lazy の `eager` の StringIO の検査を、重ねた Enumerator と chunk などの段にも広げた。
テストプログラム tests/programs/stringio_unget_enum.rb・enumerator_rewind_inner_spinel_bugs.rb、ランダム差分テスト harness/stringio_check.rb。

## 信頼する基盤

`harness/ast.rb` が `ungetc`・`ungetbyte`・`binmode` と、ブロックなしの `each_byte`・`each_codepoint` を読むようにした。
