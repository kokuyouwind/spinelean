# ブロックと yield の残りを読む（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-block-forms.md](../../decisions/2026-12-27-block-forms.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`GiftTag.gift_given`** | ブロックを渡せば、値札はそのブロックが付け、`block_given?` は真（tests/programs/gift_tag.rb） |
| **`GiftTag.plain_default`** | 省けば、値札は既定の Proc が付け、`tag` に Proc を入れた後でも `block_given?` は偽 |
| `GiftTag.ready_ok` | 上の2つの前提の状態が、トップレベルを動かした状態であること |

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、値にしたクラスの `new`・モジュールのメソッド・Proc へ渡すブロック、`Array.new(n, &b)`・`Hash.new(&b)`・
`loop(&b)`・`scrub { … }`、代入し直す `&b`、proc の既定値に広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、`HandedBlockPass`・`ProcBlockPass`・`BlockCallPass` と `harness/library_sources/block_calls.rb` を足した。
`YieldCallPass` と `KeywordBoxPass` の読む範囲も広がる。信頼するのは次の判定。

- 呼び出しが変数に入れたブロックを、その呼び出しが届くメソッドか Proc だけが受け取ること。届きうる def（同じ名前のもの全部）と Proc が、
  どれも最初の文で変数を空にする
- 変数に入れてから受け取るまでの間に、ほかの Ruby のコードが動かないこと（既定値の計算にメソッドの呼び出しやブロックがあれば断る）
- 名前を Symbol や文字列で使うメソッド、`define_method`・`method`・`to_proc` のあるファイルの Proc は、文面に見えない呼び方がありうるので書き換えないこと
- `scrub` の正しくないバイトの並びの分け方が、CRuby と同じこと

確かめているのは `harness/block_form_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`。
