# メソッドを値として扱う形の残りを読む（2026-12-25）

決定の記録は [docs/decisions/2026-12-25-method-values.md](../../decisions/2026-12-25-method-values.md)。

## 補題と定理

`lean/SpinelSem/Specs/TaxMethod.lean`（`tests/programs/tax_method.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `total_spec`: `def total(n) = Tax.method(:with_tax).call(n)` は `n + n / 10`（割り算は切り下げ）を返す。状態は変えない。前提は、
  Spinel モードで `n / 10` と結果が int64 に収まること（`Fits`）
- `tax_bounds`: 足した額の10倍は `n` 以下で、`n` との差は 10 より小さい（モデルについての定理）
- `with_tax_call`: 呼ばれるクラスの関数の結果
- `program_output`: ファイル全体の出力

`total_spec` が述べているのは、`Tax.with_tax(n)` に書き換えた後のメソッドについて。元の Method の値を通す呼び出しと同じに動くことは、
下の信頼する基盤に入る。代わりのオブジェクトを通る形（`o.method(:f)` を変数に入れるなど）の仕様は、まだ証明していない。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、Method・UnboundMethod の値の演算子・キーワード・実行時の名前・比較・合成・`include` と `alias`・
組み込みのメソッドについての問い合わせに広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換に、次が加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- `harness/source_rewrite_methods.rb`: 見つかるメソッドを探す順（継承・`include`・`alias`・クラスの関数）、キーワードごとの呼び出し、
  Method の `==` と合成、例外の文。組み込みのメソッドの `arity`・`parameters`・`owner` などは、書き換えを動かしている Ruby に聞いて文面に書く。
  固定した CRuby と違う版で動かすと、答えも変わりうる
- `harness/source_rewrite_send.rb`: `method(name)`・`instance_method(name)` の名前の候補を集めること
- `harness/source_rewrite_dispatch.rb`: `K.method(:f).call(…)` を `K.f(…)` にすること
- 後の段（`source_rewrite_params.rb`・`source_rewrite_operators.rb`・`source_rewrite_keyword_box.rb`）が、`MethodPass` の作った文面を、
  メソッドの形を調べるコードとみなさないこと

- `harness/source_rewrite_missing_flow.rb`: 数の演算子の右の値に `method_missing` があるとき、`coerce` を尋ねるとみなすこと（誤りの直し）

確かめているのは `harness/method_value_check.rb`・`harness/rewrite_mix_check.rb` と `harness/source_rewrite_check.rb`。
