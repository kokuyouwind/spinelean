# 自作のメソッドの位置とトップレベルの @x を読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-method-places.md](../../decisions/2026-12-25-method-places.md)。

## 補題と定理

`lean/SpinelSem/Specs/DepositTotal.lean`（`tests/programs/deposit_total.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `deposit_call`: `@total` が t なら、`def deposit(n) = @total += n` は `@total` を t + n にして t + n を返す。ほかは何も変えない。
  前提は、Spinel モードで t + n が int64 に収まること（`Fits`）
- `deposit_refund`: `deposit(n)` の後に `deposit(-n)` を呼ぶと、状態は初めと同じに戻る
- `program_output`: ファイル全体の出力

どれも、`@total` をグローバル変数に書き換えた後のメソッドについての定理。元の `@total` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、自作のメソッドの `inspect`・`source_location`、`__FILE__`、キーワードのあるメソッドの `super_method`、
クラスのあるファイルのトップレベルの `@x`、トップレベルの `self.f` に広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- **前提**: `__FILE__` とメソッドの位置を表示するプログラムは、読んだときと同じファイル名（パスを含む）で始める
- `harness/source_rewrite_methods.rb`: 元のファイルから def の行を探すこと、`inspect` の文字列の組み立て。引数の並びは、書き換えを動かしている
  CRuby に聞く。固定した CRuby と違う版で動かすと、答えも変わりうる
- `harness/ast.rb`: `__FILE__` を始めに動かすファイルの名前にすること、`__FILE__ == $0` を true にすること
- `harness/runners.rb`: Spinel のコンパイル結果のキャッシュの鍵に、ファイル名を表示できるプログラム（`__FILE__`・`method` など）ではファイル名も入れること。同じ文面を別の名前でコンパイルした結果を使い回すと、古い名前が表示される
- `harness/source_rewrite_main_ivars.rb`: それぞれの `@x` のところで self が main かどうかの判定（`SelfPlace`）
- `harness/source_rewrite_main_self.rb`: トップレベルの `self.f(…)` を `f(…)` にすること
- `harness/source_rewrite_keyword_box.rb`: `bind_call` で呼ぶ上のクラスのメソッドにも、キーワードの目印を付けること

確かめているのは `harness/method_value_check.rb`・`harness/bare_call_check.rb` と `harness/source_rewrite_check.rb`。
