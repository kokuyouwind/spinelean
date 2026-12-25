# 組み込みのメソッドに渡すキーワード引数の残りと、引数の数が合わない呼び出しを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-keyword-calls.md](../../decisions/2026-12-25-keyword-calls.md)。

## 補題と定理

`lean/SpinelSem/Specs/RadixLabel.lean`（`tests/programs/radix_label.rb`）の `program_output`: ファイル全体の出力。
引数を取らない `to_s` に基数を渡すと、ArgumentError を受け取った値になる。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。組み込みのメソッドのキーワード引数の残りと、引数の数が合わない呼び出しの例外を、いまある操作の組み合わせに書き換えて読めるようになった。

## 信頼する基盤

- `harness/source_rewrite_keyword_calls.rb`: 足す関数が、CRuby と同じ値・評価の順・例外になること
- `harness/source_rewrite_counts.rb`: 書き換えるときに CRuby で確かめた「引数の数が違う」例外が、空でない値でも同じこと
- `warn` のメッセージは標準エラー出力に出るので写さない。`encode` の結果が US-ASCII か UTF-8 かは区別しない（`encoding` は対象外で止まる）

確かめているのは `harness/keyword_call_check.rb`（`make check` の `keyword-call-check`）と `harness/source_rewrite_check.rb`。
