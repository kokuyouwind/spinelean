# 変換や複製を自分で決めたクラス（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-own-protocols.md](../../decisions/2026-12-25-own-protocols.md)。

## 補題と定理

`lean/SpinelSem/Specs/DraftVersion.lean`（`tests/programs/draft_version.rb`）に、次の定理を足した。題と注記はどんな値でもよい。

- `title_kept`: 写しは、もとの下書きの題を引き継ぐ
- `note_dropped`: 写しの注記は nil になる
- `freeze_not_inherited`: 凍結した下書きを `clone` しても、写しは凍結していない
- `freeze_on_request`: `freeze: true` を渡すと、写しは凍結している
- `program_output`: ファイル全体の出力

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、`def self.to_hash`・`self.to_str`・`self.to_int`、`freeze:` を受け取る自作の `clone`、
組み込みのメソッドに渡りうる「中の値に受け流す `method_missing`」のクラスに広がった。

## 信頼する基盤

`harness/source_rewrite_convert.rb`・`source_rewrite_copies.rb`・`source_rewrite_missing.rb`・`source_rewrite_missing_flow.rb`・
`source_rewrite_to_proc.rb` の書き換える形と、`harness/ast.rb` が読むクラスの関数の名前が広がった。信頼するのは次のこと。

- `MissingPass` が、変換を尋ねる組み込みのメソッドに受け流すオブジェクトが渡りうる式を、もれなく包むこと
- `clone` を呼ぶ順と、`freeze:` に true・false・nil 以外を渡したときの例外が、CRuby と同じこと
- クラスの値の変換を呼ぶ順・回数・例外のメッセージが、CRuby と同じこと

`make own-protocol-check` と `source-rewrite-check` が、CRuby と比べて確かめる。
