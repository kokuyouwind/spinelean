# `&` で渡す値と、proc の return・break の残りを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-block-passing.md](../../decisions/2026-12-25-block-passing.md)。

## 補題と定理

`lean/SpinelSem/Specs/ThenPrice.lean` に、`tests/programs/then_price.rb` の仕様を足した。

- `program_output`: 全体の出力
- `with_tax_int`: 整数を渡した `with_tax(n)` は、組み込みの `then` を呼んで `n + n / 10` を返す（前提: 足した結果が整数の範囲に収まる）

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、LocalJumpError を受け取る `rescue` と proc の `return`・`break` の組み合わせ、Proc でない値を `&` で渡したときの
TypeError、実行時に決まる名前の `Symbol#to_proc`、省略できる引数のあるメソッドの `Method#to_proc` などに広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、`harness/source_rewrite_proc_jumps.rb` と `harness/source_rewrite_made_names.rb` が加わり、
`harness/ast_block_pass.rb` の呼び分けが広がった。ここに誤りがあると、元と違うプログラムについての証明になる。信頼するのは次の判定。

- 値になりうるブロックの `return`・`break` を、全部書き換えたこと（書き換えたファイルの `rescue` は、伝わる `return`・`break` を素通りさせる）。
  書き換えないのは、ブロックを呼び出しの間だけ動かす組み込みのメソッドの一覧（`ProcJumpPass::WALKS`）に渡したものと、`&blk` を受け取らない自作の
  メソッドに渡したもの
- ブロックを使わない組み込みのメソッドの一覧（`PASS_IGNORED`）と、受け手のクラスごとの、ブロックに渡す値の数（`PASS_BY_CLASS`）
- 文面の文字列からつくれるメソッドの名前（候補にない名前は、対象外で止まる）

確かめているのは `harness/block_passing_check.rb` と `harness/source_rewrite_check.rb`。
