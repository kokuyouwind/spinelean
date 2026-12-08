# 組み込みのメソッドに `&:sym` で渡す Symbol

docs/decisions/2026-12-08-symbol-block.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| `Specs.SymbolBlock.program_output` | `tests/programs/symbol_block.rb` 全体の出力（生成） |

## 主張の変更

変えていない。意味論に足したのは Enumerator のメソッドの表の1行（`%sym_ok`）だけで、新しい評価の規則はない。

## 意味論の範囲

- Enumerator の内部のメソッド `%sym_ok`（`enumrSymOkE`）: ブロックに値を2つ渡す Enumerator（`each_with_index`・`with_index`・
  `each_with_object`）と、それを元をたどった受け手に持つ Enumerator では意味論の対象外、ほかは自分を返す
- テストプログラム `tests/programs/symbol_block.rb`（CRuby・Spinel・意味論で一致）

## 信頼する基盤

- `harness/ast.rb` の読み替え: レシーバつきの `x.m(args, &:sym)`（`m` は `SYM_BLOCK_ONE` か `inject`・`reduce` で、ファイルの中で同じ名前の
  メソッドを定義していない）を、`((%sym<i> = x).is_a?(Enumerator) ? %sym<i>.%sym_ok : %sym<i>).m(args) { |__sym_x| __sym_x.sym }`
  （`inject`・`reduce` は `{ |__sym_x, __sym_y| __sym_x.sym(__sym_y) }`）に読む。ブロックの本体は `x.sym` と同じ道で読む
- 読み替えの裏づけは差分テスト `harness/sym_block_check.rb`（`make check` の `sym-block-check`。1387 組で、意味論が答えを出した組は
  どれも CRuby と一致し、まとめて Spinel とも一致）
