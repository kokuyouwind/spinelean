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
