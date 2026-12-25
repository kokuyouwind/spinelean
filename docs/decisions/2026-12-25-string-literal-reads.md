# 同一性か凍結が見えうるリテラルを `%str_lit` に読む（2026-12-25）

## 決めたこと

[2026-12-25-string-literals.md](2026-12-25-string-literals.md) で意味論に入れた `%str_lit` を、`harness/ast.rb` が出すようにした。
包むのは、[2026-12-25-string-identity.md](2026-12-25-string-identity.md) の `harness/string_flow.rb` が、同一性か凍結が見えうると
判断したリテラルだけ。ほかのリテラルは、これまでどおり書き換えのない値のまま。

- Spinel は中身の同じリテラルを1つの String にする。リテラルを包んだプログラムの `equal?` は `%same_frozen` に読み、Spinel モードで
  中身が同じリテラルどうしのときは対象外で止める
- `+x` のあるファイルでは包まない。CRuby の `+x` は、x が一度も書き換えていないリテラルのときだけ複製し、書き換えた後は x 自身を返す。
  `+"abc"` のように、リテラルに直接書いた形は関係しない
- リテラルの `.freeze` があり、`frozen?` も FrozenError も書かないファイルでは包まない。その `.freeze` は、ただのリテラルに読まれているため

## 確かめ方

- `harness/string_identity_check.rb`: `# frozen_string_literal: true` のないファイルも、CRuby と Spinel の両方と比べる
- `tests/programs/tagged_name.rb`: 凍結していたら複製してから足すメソッド。リテラルの凍結が CRuby と Spinel で違っても、どちらのモードでも
  同じ結果になることを証明した

Spinel のテスト 16,992 本のうち、リテラルを `%str_lit` に読むのは 606 本。変える前の読み方と、同じ評価器で比べると、新しく 46 本が
期待どおりの出力になり、新しく違う出力になったものはない。止まるようになったのは1本（`poly_compare_recv_before_operand`）。
要素を入れ物で区別しないので、書き換えない配列の `"a"` もヒープに置き、`"a" <=> [1]` が対象外になる。
