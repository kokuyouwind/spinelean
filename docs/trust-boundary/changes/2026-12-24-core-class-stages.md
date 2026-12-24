# 組み込みのクラスを開く形を、定義の途中で動く文・クラスのメソッドまで広げる（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-core-class-stages.md](../../decisions/2026-12-24-core-class-stages.md)。

## 補題と定理

`lean/SpinelSem/Specs/WrapValues.lean`（`tests/programs/wrap_values.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `wrap_nil`・`wrap_int`・`wrap_array`: `Array.wrap(x)`（`class Array; def self.wrap`）は、nil なら新しい空の配列、整数ならそれ1つの新しい配列、
  配列ならその配列自身を返す。ほかのオブジェクト・ローカル変数・出力は変わらない。
- `wrap_wrap`: x が nil・整数・配列のとき、`Array.wrap(Array.wrap(x))` は `Array.wrap(x)` と同じ配列を返し、状態を変えない。
- `label_before`・`label_after`: `class Array; def label` の前に書いた `x.label` はどの値でも "value"、後に書いたものは配列なら "list"、整数なら "value"。
- `object_label`: `Object#label` は受け手によらず "value"。
- `program_output`: ファイル全体の出力。

定理が述べているのは、書き換えた後のトップレベルの関数について。元の `Array.wrap(x)`・`x.label` と同じに動くことは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、組み込みのクラスの定義の間で足したメソッドを呼ぶ文、組み込みのクラスに足したクラスのメソッド、
ブロックを渡す `super`、足したメソッドの `respond_to?` などに広がった。書き換えない条件は決定の記録にある。

## 信頼する基盤

`harness/source_rewrite_core_facts.rb` と `harness/source_rewrite_core_singleton.rb` が、Ruby ソースから意味論の AST への変換に加わり、
`harness/source_rewrite_core.rb` が広がった。ここに誤りがあると、元と違うプログラムについての証明になる。

- 「この名前のメソッドは、この文より前には呼ばれない」の判定。名前だけで呼び出しをたどり、文面に出ないまま呼ばれうる名前（`CoreFacts::UNWRITTEN`）は
  いつも呼ばれるとみなす。この一覧に抜けがあると、違う時点の定義を呼ぶ
- 組み込みのクラスに足したクラスのメソッドで、Ruby が暗黙に呼ぶ名前の一覧（`CoreSingletonPass::IMPLICIT`）
- 名前が値で決まる `send` が、足したメソッドを呼ばないことの判定

`harness/ast.rb` は、クラスの定義より後に書いた `def` の中で、そのクラスを値として使えるようになった。
