# Complex の arg・polar と `**`、整数と Float が混ざる Complex

docs/decisions/2026-12-22-complex-pow-arg.md

## 補題と定理

| 定理 | 内容 |
| --- | --- |
| **`floatAtan2E_zero_pos`**・**`floatAtan2E_zero_neg`** | 虚部が ±0 の `Complex#arg` は、実部の符号が正なら虚部そのもの、負なら ±π（ComplexArgLemmas.lean） |
| **`floatAtan2E_im_axis`** | 実部が ±0 で虚部が 0 でなければ ±π/2 |
| **`hypot_atan2_mode`** | `Complex#abs`・`arg` の部品は CRuby モードと Spinel モードで同じ値 |

## 主張の変更

変えていない。

## 意味論の範囲

- `atan2`・`atan` の余白を 1/8 ULP から 1/16 ULP に縮めた（`FloatRat.atanMargin`）。asin・acos・tan・hypot は 1/8 のまま
- `Complex#**`: Float・Rational・Complex の指数と、Float の部分をもつ Complex の Integer の指数。Spinel モードの Float の部分は Spinel の手順
- Spinel モード: 片方だけが Float の Complex、-0.0 の部分、Float の部分がある割り算、`hypot` による `abs`
- 誤りの修正: `Complex#**` の結果の、分母が 1 の Rational の部分を Integer にしていた（CRuby は `(16/1)` のまま）
- テストプログラム tests/programs/complex_pow.rb。harness/complex_more_check.rb の `**` に Float・Rational・Complex の指数と、角が π/4 の
  倍数の Complex を足した

## 信頼する基盤

`Math.atan2`・`atan`・`Complex#arg` の値の前提が「glibc の誤差は 0.625 ULP 以下」から「0.5625 ULP 以下」になった
（glibc 2.39 のソースの注記は 0.56 ULP、1億個ずつ測った最大は 0.523・0.521 ULP）。`harness/ast.rb` は変えていない。
