# 定義していないクラスの new と、大きい添字への代入（2026-12-24）

決定の記録は [docs/decisions/2026-12-24-new-before-class.md](../../decisions/2026-12-24-new-before-class.md)。

## 補題と定理

追加はない。

## 主張の変更

なし。`missingMethod` と `arrSet` の定義は変わったが、これらを使う補題の主張は変えていない。

## 意味論の範囲

- `ary[i] = v` で、いまの長さから 2^24 より先まで伸ばす添字を対象外にした（前は意味論のプロセスが落ちていた）。int64 に収まらない添字は RangeError にした
- メソッド表に `C#initialize` がないときは、CRuby モードでも対象外にした（前は NameError。文と、引数を評価する順が CRuby と違っていた）
- `ljust`・`rjust`・`center` の大きすぎる幅は直していない。`docs/trust-boundary.md` の「わかっている意味論の誤り」に足した

## 信頼する基盤

`harness/ast.rb` の `new_object`: 定義より前に動くかもしれないか、どこにも定義のないクラスの `L.new(args)` を、引数の前に定数 `L` を読む式にする。
