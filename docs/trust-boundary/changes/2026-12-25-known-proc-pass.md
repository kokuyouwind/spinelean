# いつも Proc とわかる変数を `&` で渡すときは、値を調べない

docs/decisions/2026-12-25-known-proc-pass.md

## 補題と定理

なし。

## 主張の変更

変えていない。

## 意味論の範囲

変えていない。

## 信頼する基盤

`harness/ast_block_pass.rb` が、`&q` の q を「いつも Proc」と決める条件（`proc_value?`）を足した。決め方を誤ると、Symbol や Hash を
Proc に変えずに渡す。ファイル全体の代入を見て、1つでもリテラル以外があれば、今までどおり値を調べる。
