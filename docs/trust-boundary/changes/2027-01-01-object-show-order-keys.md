# オブジェクトの表示・`eql?`・Hash のキー・つなぐ形の残りを読む

docs/decisions/2027-01-01-object-show-order-keys.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs/JoinedLine.program_output` | tests/programs/joined_line.rb の全体の出力（bin/spinelean が作る） |
| `Specs/JoinedLine.join_wrong_separator` | 空でない配列の `join` に整数の区切りを渡すと、CRuby モードでも Spinel モードでも同じ TypeError |
| `Specs/JoinedLine.join_empty_any_separator` | 空の配列では、CRuby モードは区切りを見ずに空の String を返す |
| `nestEqlO_tame`・`rehashO_tame`・`ownKeySideO_tame`・`rootInspectO_tame`・`implicitPairsO_fol`（DenoteProof.lean） | 新しい計算が、評価器と翻訳の一致（`denote_correct`）に必要な性質を持つ |
| `pin_spinel`・`pin_at_start`・`pin_back_gone`・`startsOnly_examples`（RegexLeadLemmas.lean） | 先頭が `m` のつく `.*` の正規表現は、CRuby モードでは探し始めの位置だけで当たる。Spinel モードではふつうに探した答えのまま |

## 主張の変更

なし。凍結した主張も、前からある補題の主張も変えていない。直したのは `DenoteProof.lean`・`OwnKeyLemmas.lean`・`RestLemmas.lean`・`Specs/TextLimit.lean` の証明の中だけ。読み方が変わった対象の Ruby のファイルは
`FromRuby/` を作り直した（全体の出力の定理の主張は同じ）。

## 意味論の範囲

- `a.eql?(b)` の入れ子の中の自作の `eql?`、`Hash#rehash`、`values_at`・`fetch_values`・`slice`・`except` に渡す Array・Hash・オブジェクトのキー
- 何かを変える `hash`・`eql?` を持つキー（空の表で探す・9 組目を足す・同じ `hash` のキーが2つ以上ある・組み込みの値と同じ `hash` を持つ形を除く）
- 整数を直に返す `hash` を持つキーと、組み込みの値のキーが一緒にある Hash（前は `eql?` に組み込みの値を渡していた）
- 例外・Proc・Time・`x.hash` の値のキー、ASCII だけのバイト列と ArithmeticSequence の `hash`
- 書き換えが作った Enumerator の表示、Enumerator にないメソッドの NoMethodError、`1.step(10, by: 3)` の表示
- `def inspect = super`・`def to_s = super`、合わなかったパターンの例外の文に入るオブジェクトの `inspect`
- `ary * "-"`、String でない区切りの `join` の TypeError、`to_ary` を持つ要素の `to_h`
- Spinel モードの `throw` の例外の文（nil・true・false・Integer のタグは書かない）と `Integer#inspect(基数)`
- 先頭が `m` のつく `.*` の正規表現を探す位置（`ReProg.pin`）、Rational の部分を持つ Complex を Float で割る計算

## 信頼する基盤

- `harness/nested_eq.rb`: `eql?`・`rehash` の分け方（`mark_eql`）
- `harness/ast.rb`: `%shown`・`%root_inspect`・`%root_to_s` を出す名前、`[[C.new, v]].to_h` のキーのクラスをヒープに置くこと、後ろが空の折り返しのある String のリテラル
- `harness/ast_address.rb`: `x.inspect[0, 4]` も、番地によらない使い方に数える
- 検査: `object-key-check`（`harness/object_key_check.rb`）
- 検査: `regexp-lead-check`（`harness/regexp_lead_check.rb`）
