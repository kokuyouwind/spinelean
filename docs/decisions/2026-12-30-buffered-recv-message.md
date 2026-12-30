# 2026-12-30 先読みの後の recv_nonblock の例外の文と、検査の取りこぼし

main の全体チェックで、`struct-base-check` と、種を変えた検査（種 123016）が見つけたもの。意味論（Eval.lean）は変えない。

## 直したこと

`getc` などで先読みした後の `recv_nonblock`・`recvfrom_nonblock` の IOError は、CRuby では「recvfrom for buffered IO」。
書き換えのクラスは、待つ `recv` と同じ「recv for buffered IO」と答えていた。前からの誤り。

## 検査

- `struct-base-check` は、書き換えたファイルを10本に1本だけ動かしていた。どのファイルが当たるかは並びで変わるので、PR #633 の誤り
  （Struct の代わりのクラスと、値のインスタンス変数の表の `__sr_slot` の重なり。直しは PR #634、
  [2026-12-29-blockless-enumerable.md](2026-12-29-blockless-enumerable.md)）を PR の検査で見つけられなかった。
  全部でも 632 本、約 50 秒（ほかの検査と同時に流したとき）なので、全部動かす。止まっていた形も `harness/rewrite_found.rb` に足した
- `harness/pr_checks.rb`: `source_rewrite_value_ivars.rb`・`source_rewrite_reflection.rb`・`source_rewrite_ivar_lists.rb` を変えたときも
  `struct-base-check` を流す
- `proc-check`: `f[*xs, k: 1]` で数が合わない lambda の given は、CRuby では `&b` の有無で1つ違う。意味論はこの形を対象外で止めるが、
  検査は「読めない文面」のときしか、この違いを認めていなかった。意味論を動かして、対象外で止まることを確かめてから認める
- `regexp-syntax-check`: CRuby の `scan` が ArgumentError（negative string size）になる正規表現があり、検査が止まった。CRuby が断る正規表現と
  同じに捨てる
