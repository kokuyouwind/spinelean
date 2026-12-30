# 2026-12-30 書き換えが足す関数の名前の重なり

main の全体チェックで、`struct-base-check` が失敗した。PR #633（[2026-12-29-mark-stops.md](2026-12-29-mark-stops.md)）からの誤り。
意味論（Eval.lean）は変えない。

## 直したこと

`ValueIvarPass` は、String・Array・Hash・Struct の値のインスタンス変数を引く関数を `__sr_slot(o)` という名前で足していた。
Struct と Data の代わりのクラス（`harness/library_sources/core_struct.rb`・`core_data.rb`）も、メンバーの番号を返す `__sr_slot(k)` を持つ。
Struct をクラスに書き換えたファイルでは、`instance_variable_get` があると、表を足していないのに「もう足した」と読み違え、
定義のない関数を呼んで、対象外で止まっていた。ValueIvarPass の関数の名前を `__sr_ivar_row` に変えた。

## 同じ回に、種を変えた検査で見つけたこと

- `socket-check`: `getc` などで先読みした後の `recv_nonblock`・`recvfrom_nonblock` の IOError は、CRuby では「recvfrom for buffered IO」。
  書き換えのクラスは、待つ `recv` と同じ「recv for buffered IO」と答えていた。前からの誤り
- `proc-check`: `f[*xs, k: 1]` で数が合わない lambda の given は、CRuby では `&b` の有無で1つ違う。意味論はこの形を対象外で止めるが、
  検査は「読めない文面」のときしか、この違いを認めていなかった。意味論を動かして、対象外で止まることを確かめてから認める
- `regexp-syntax-check`: CRuby の `scan` が ArgumentError（negative string size）になる正規表現があり、検査が止まった。CRuby が断る正規表現と
  同じに捨てる

## 検査

- PR の検査で見つからなかったのは、`struct-base-check` が書き換えたファイルを10本に1本だけ動かしていたため。どのファイルが当たるかは並びで
  変わる。全部でも 632 本、約 50 秒（ほかの検査と同時に流したとき）なので、全部動かす
- `harness/pr_checks.rb`: `source_rewrite_value_ivars.rb`・`source_rewrite_reflection.rb`・`source_rewrite_ivar_lists.rb` を変えたときも
  `struct-base-check` を流す
- 止まっていた形を `harness/rewrite_found.rb` に足した
