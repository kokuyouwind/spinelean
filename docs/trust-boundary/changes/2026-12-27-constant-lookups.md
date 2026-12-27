# 名前から定数を引く形を読む（2026-12-27）

決定の記録は [docs/decisions/2026-12-27-constant-lookups.md](../../decisions/2026-12-27-constant-lookups.md)。

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`RateCard.gift_by_string`**・**`RateCard.gift_by_symbol`** | `GIFT` を文字列で渡しても Symbol で渡しても、同じ 250 が返る（tests/programs/rate_card.rb） |
| **`RateCard.base_by_string`** | `BASE` なら 100 が返る |
| `RateCard.ready_ok` | 上の3つの前提の状態が、トップレベルを動かした状態であること |

## 主張の変更

変えていない。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、入れ子・継承・include のあるクラスとモジュールの `const_get`・`const_defined?` と、代入のメソッドの `public_send` に広がった。

## 信頼する基盤

Ruby ソースから意味論の AST への変換で、`ConstGetPass` を `ConstLookupPass`（`harness/source_rewrite_constant_lookups.rb`）に置きかえた。
`ValueConstantPass` と `DispatchPass` の読む範囲も広がる。信頼するのは次の判定。

- 文面からたどった定数の並びが、CRuby が探す順と同じこと。定数の表を文面に見えない形で変えるもの（`const_set`・`class_eval` など）があれば書き換えない
- 呼び出しより前の文面に、いつも動く本体で書いた定数は、呼び出しが動くときに値が入っていること。メソッドの中の呼び出しなら、後に続く定義だけの文
  （`defines_only?` と同じ判定）で書いた定数も入っていること
- 組み込みの定数の一覧（`CORE_NAMES`）が、起動したときの CRuby 4.0.4 の Object の定数と同じこと。RubyGems と一緒に読み込まれるものは答えない
- `NamespacePass` が、`ConstLookupPass` の関数に渡す文字列にクラスの名前が入りうるときも書き換えること。関数は、出した先の名前（`M__sr_C`）を渡されたら対象外で止まる

`harness/ast.rb` は、このファイルのモジュールと組み込みの定数の名前を、トップレベルで値を入れていなければ、クラスの中に同じ名前の定数があっても、
定数として読まなくなった。読む範囲は狭くなる。

確かめているのは `harness/constant_lookup_check.rb`・`harness/changed_programs.rb`・`harness/source_rewrite_check.rb`。
