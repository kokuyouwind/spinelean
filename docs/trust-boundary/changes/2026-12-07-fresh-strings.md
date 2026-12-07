# 計算した文字列を書き換えられるようにする

docs/decisions/2026-12-07-fresh-strings.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`hashSendO_ref_key`** | キーが書き換えできる String（中身 `s`）の Hash のメソッドは、`.str s` をキーにした呼び出しと同じ（FreshStringLemmas） |
| **`strOwnO_insert`** | 範囲の中の `s.insert(i, t)` は、中身を `strInsertPos` の位置で分けた間に t を入れ、自分を返す（同） |
| `strInsertPos_of_nonneg`・`strInsertPos_of_neg` | `insert` の位置: 0 ≤ i ≤ 長さなら i、-(長さ + 1) ≤ i < 0 なら 長さ + 1 + i（同） |
| `Specs.FreshStrings.program_output` | `tests/programs/fresh_strings.rb` 全体の出力（生成） |

## 主張の変更

凍結した主張は変えていない。`strRefSendO_congr`・`strRefSendO_eventually`（DenoteProof）と
`dispatchO_of_userTarget`・`blockDispatchO_of_userBlockTarget`（SpecSupport）は、場合が増えたので証明だけ直した
（`strBlockO_congr`・`strBlockO_eventually` を足した）。

凍結していない補題の主張を1つ変えた（前提を足したので弱める変更）:

| 補題 | 変更 | 理由 |
| --- | --- | --- |
| `sendBlock_ref`（EnumNextLemmas） | 自動で示す前提 `hs : (cls = "String") = False` を足した | 書き換えできる String へのブロックつきの呼び出しは、組み込みの名前なら `strBlockO` に分かれる。使っている10か所はどれも `decide` で示せるので証明は変えていない |

## 意味論の範囲

- 書き換えできる String の `to_s` は自分を返す（これまでは中身の `.str`。`t = s.to_s; s << "x"` で t が変わらず誤っていた）
- Hash の `[]`・`[]=`・`key?`・`fetch`・`delete` などのキーが書き換えできる String なら、中身の `.str` をキーにする（`hashRefKeyO`。
  これまでは意味論の対象外）。`hashSendO` は本体を `hashSendCore` に分けた（受けつけないキーのときの結果を引数にとる）
- 意味論の誤りの修正: 書き換えできる String への組み込みのブロックつきのメソッド（`each_char` など）が、何も渡さずに終わっていた
  （ブロックなしの `each_char` の Enumerator も空だった。ランダム差分テストが見つけた）。`each_char { }` は呼んだときの中身の複製を回して
  自分を返す（`strBlockO`）。ほかとブロックなしは意味論の対象外（`blockDispatchO`・`userBlockTarget`・`strRefSendO`・`userTarget`）
- 書き換えできる String の `insert(i, t)`・`upcase!`・`downcase!`（`strOwnO`）。`insert` の範囲外の i（IndexError）と ASCII でない文字は対象外
- テストプログラム `tests/programs/fresh_strings.rb`（CRuby・Spinel・意味論で一致）

## 信頼する基盤

`harness/fresh_strings.rb`（`harness/ast.rb` が最後に呼ぶ）: String を書き換えるメソッドを呼ぶプログラムで、式展開・片方が文字列の
`+`・`*`・`format` の式が、代入・`yield` とこのファイルのメソッドと `new` の引数・配列と Hash のリテラル・`h[k] = v` の v・
`push`・`unshift`・`append` の引数・書き換えるメソッドのレシーバにあるとき、`%str_new`（同じ中身の新しい書き換えできる String）で包む。包む式の値はいつも新しい String で、ほかから指されていないので、
複製と区別できない（決定の記録）。`harness/ast.rb` の SENDS に `upcase!`・`downcase!` を、OPEN_CLASSES の String に `insert`・`upcase!`・`downcase!` を足した。
`harness/fuzz.rb` の生成した AST にも同じ読み方をあてる（再パースの比較のため）。
