# 読めないプログラムの、書き換えた文面も比べる（2026-12-26）

## 困りごと

main の全体チェックで、`source_rewrite_check.rb` の全部だけが、PR の検査から漏れた誤りを2回続けて見つけた（直しは #573 と #578）。
#576 で入った `String.new(*xs, capacity: 3)` の誤りは、Spinel のテスト `string_new_eval_order.rb` に出ていた。このテストは、ほかの行の
せいで全体としては読めない。`changed-programs` は AST が変わったものだけを動かすので、読めないままのプログラムは調べなかった。

## 決めたこと

2026-12-25-check-pr.md では、同じ検査が2回続けて取りこぼしを見つけたら `ALWAYS` に足すことにしていた。全部を流すと 10〜17分かかるので、
代わりに `harness/changed_programs.rb` の比べる範囲を広げる。

- 読めないプログラムは、書き換えた文面のハッシュを、読み方の代わりに残す
- 基準の側といまの側の両方で読めず、文面が違うものを、`source_rewrite_check.rb` に渡す。CRuby で書き換えの前後を比べるので、
  意味論が読めなくても誤りがわかる

## 確かめたこと

取りこぼしのあった PR の時点の `harness/` に、この変更だけを入れて動かした。

| PR | プログラム | 前 | 後 |
| --- | --- | --- | --- |
| #576 | `string_new_eval_order.rb` | 調べない | 失敗する |
| #568 | `conv_bridge_attr_reader.rb`・`method_to_proc_parameters.rb`・`oasgn_singleton_writer_value.rb` | 調べない | 失敗する |

残してある読み方の鍵を変えたので、最初の1回だけ、基準の側も全部読み直す。

## 追記（2026-12-27）: 読めるプログラムの文面も比べる

#587 の後の全体チェックで、`source_rewrite_check.rb` がまた1つ見つけた（Spinel のテスト `struct_written_each_enumerable.rb`。直しは
2026-12-27-struct-member-calls.md）。このプログラムは、すべての段を通した文面ではなく、別の段の並びで書き換えた文面で読める。
AST は変わらず、すべての段を通した文面だけが誤っていたので、`changed-programs` は飛ばしていた。

- 読めるプログラムも、すべての段を通した文面のハッシュを残す。AST が同じでも文面が違えば、`source_rewrite_check.rb` に渡す
- #587 の時点の `harness/source_rewrite*.rb` で動かすと、このプログラムで失敗する
