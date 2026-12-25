# `require_relative` で分かれたプログラムを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-required-files.md](../../decisions/2026-12-25-required-files.md)。

## 補題と定理

`lean/SpinelSem/Specs/OrderShipping.lean`（`tests/programs/order_shipping.rb` と `order_shipping/shipping.rb`）。公理は `propext`・`Classical.choice`・`Quot.sound` だけ。

- `program_output`: 2つのファイルを合わせた、全体の出力
- `shipping_fee_call`: 小計が 5000 以上なら 0、そうでなければ 600。定数 `FREE_FROM` が 5000 のままであることが前提
- `order_total_call`: 小計に送料を足す。Spinel モードでは和が int64 に収まることも前提
- `free_shipping`・`cheaper_to_add`: 小計が 5000 以上なら合計は小計と同じ。4401 から 4999 なら、5000 まで買い足すほうが安い

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。トップレベルの `require_relative` で分かれたプログラムと、`if __FILE__ == $0` を読めるようになった。

## 信頼する基盤

- `harness/required_files.rb`: 分けたプログラムと、つなげた文面が同じに動くこと。とくに、次を文面から正しく決めること
  - 読み込む場所と、そこまでに読み込んだファイル
  - トップレベルの局所変数・`$~`・既定の可視性・`frozen_string_literal` の指定が、ファイルの間で混ざらないこと
- 定理の `program` は、証明を作ったときの、読み込むファイルの中身を全部合わせたもの。`make check` の `ruby-lean` が、いまのファイルと一致するかを確かめる
- 最初に動かすファイルを、`ruby <ファイル>` の形で動かすこと（`__FILE__ == $0` が真になる）

確かめているのは `harness/required_files_check.rb`（`make check` の `required-files-check`）。
