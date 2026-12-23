# 組み込みのクラスを開く形・継承する形の書き換え（2026-12-23）

決定の記録は [docs/decisions/2026-12-23-core-class-rewrite.md](../../decisions/2026-12-23-core-class-rewrite.md)。

## 補題と定理

`lean/SpinelSem/Specs/BlankValues.lean`（`tests/programs/blank_values.rb`。公理は `propext`・`Classical.choice`・`Quot.sound` だけ）:

- `object_blank`・`nil_blank`・`array_blank`: `Object`・`NilClass`・`Array` を開いて足した `blank?` の、それぞれの値。
- `on_blank`: `x.blank?` が、nil・整数・配列のどれに対しても、そのクラスの `blank?` を選ぶ。
- `or_default_nil`・`or_default_int`・`or_default_array`: `or_default(x, d)` は、nil と空の配列なら `d`、整数と中身のある配列なら `x` 自身。`d` はどの値でもよく、状態は変えない。
- `program_output`: ファイル全体の出力。

定理が述べているのは、書き換えた後の関数 `__sr_Array_blank_p` などについて。`x.blank?` がこの関数の呼び分けになることは、下の信頼する基盤に入る。

## 主張の変更

なし。

## 意味論の範囲

`Eval.lean` は変更なし。読める Ruby が、組み込みのクラスを開いてメソッドを足す（置き換える）形と、`Array`・`Hash`・`String` を継承する形の
一部に広がった。書き換えない条件は決定の記録にある。

## 信頼する基盤

`harness/source_rewrite_core.rb` が、Ruby ソースから意味論の AST への変換に加わる。ここに誤りがあると、元と違うプログラムについての証明になる。

- 足したメソッドの呼び出しを文面から見つけ、値のクラスで呼び分ける。組み込みのメソッドが中で呼ぶ名前の表（`IMPLICIT`・`INSIDE`）に抜けがあると、
  その呼び出しだけ足す前のメソッドを呼ぶ。表は CRuby 4.0.4 で名前ごとに実測して作った。
- 継承したクラスの値は、組み込みの値と、作った値を覚える表で表す。クラスの違いが見える操作の一覧に抜けがあると、組み込みのクラスの値として見える。

確かめているのは `harness/source_rewrite_check.rb` と `harness/core_class_check.rb`（どちらも書き換えの前後を CRuby で動かして比べる）。
