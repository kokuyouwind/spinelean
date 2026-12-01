# 2026-12-01 `begin … end while` / `until` と、15 桁以上の `Float#round(n)` を足す（BalasRuby 段階15）

段階14（PR #28）の「次の候補」のうち、(a) `begin … end while` / `begin … end until`、(b) 15 桁以上の `Float#round(n)` を進めた。
着手はコーディネーター経由のユーザーの方針（ツールとして使える完成を優先、凍結定理の主張は弱めない）に沿う。

## CRuby と Spinel の挙動（2026-12-01 に CRuby 4.0.4 と固定した Spinel で確かめた）

### `begin … end while`

- `begin 本体 end while c` は本体を先に1回実行してから c を見る（Prism は `WhileNode` の `begin_modifier` フラグで区別する）。
  `begin 本体 end until c` は `!c` で同じ
- 本体の `next` は条件の判定へ進む（本体の残りを飛ばす）。`break` は繰り返しを終える。値は nil（`break v` なら v）
- `x = begin … end while c` は「`x = begin … end` を本体にしたふつうの while」で、条件を先に見る（Prism でも `begin_modifier` が付かない）。
  rescue のない `begin … end` は文の並びをまとめるだけ
- CRuby と Spinel は、`tests/programs/do_while.rb`・`do_while_control.rb` のすべてで一致した（next・break・空の本体・
  値として使う形・ブロックの中の next・メソッドの中の return を含む）

### 15 桁以上の `Float#round(n)`

CRuby の `flo_round`（numeric.c）は、桁が精度を超える（そのまま）・小さすぎる（`0.0`）判定のあと、`n > 14` なら
`rb_flo_round_by_rational`（rational.c）で計算する:

1. `float_to_r`: 倍精度の正確な値の有理数
2. `f_round_common` と `nurat_round_half_up`: `q = round_half_up(x · 10^n)`（正確な整数）、`q / 10^n` を約分した `a / b`
3. `nurat_to_f` → `rb_int_fdiv_double(a, b)`:
   - `a` が Fixnum で `b` が Fixnum かつ `2^53` 未満: `(double)a / (double)b`（`fix_fdiv_double`）
   - `a` が Fixnum で `b ≥ 2^53`、または `b` が Bignum: `big_fdiv_int`（分母を上位 64 ビットに切り詰め、分子を 128 ビット前後にそろえて割る。
     BDIGIT は 32 ビット）
   - `a` が Bignum で `b` が Fixnum: `big2dbl(a) / (double)b`

どの経路も「正確な `a / b` に最も近い倍精度」とは限らない（`-10.184399793733979.round(15)` は CRuby では `-10.18439979373398`。
分子 `10184399793733979` が 2^53 を超え、倍精度に直す時点で丸まる）。

Spinel（`lib/sp_core.c` の `sp_prec_decimal_round`）は `n ≥ 15` を10進の文字列に直して丸める別の計算で、ランダムな値（約 1,200 件）の約 2% で
CRuby と違う値になった。違いには、Spinel の誤差（`10.6.round(15)` が `10.600000000000001`、`2.68142e-318.round(318)` が `2.0e-318`）と、
CRuby 自身の丸め（上の `-10.18…`。Spinel の方が正確な値に近い）の両方がある（`reports/2026-12-01-float-round-15-digits.md` に下書き、未提出）。

## 決めたこと

1. **`begin … end while` は意味論の新しい形 `Expr.doWhile body cond`**。評価器は本体を1回評価し、正常か `next` なら
   `whileLoop cond body` に進み、`break v` なら v で終わる（`while` の評価をそのまま使う）。翻訳は `doWhileM`（同じ形）。
   `denote_correct` / `runDenote_correct` の証明に場合を足した（凍結した主張は変えていない）。`hasWhile` は true
   （Spinel モードの整数のあふれは while と同じく対象外）
2. **`begin … end until c` は `harness/ast.rb` が `doWhile body (!c)` に読み替える**（段階11の `until` と同じ。`!` は再定義できない）。
   これは信頼する基盤の読み替え
3. **rescue / else / ensure のない `begin … end` は、`harness/ast.rb` が中の文の並びとして読む**（括弧と同じ）。
   rescue などのついた `begin` と、本体が `begin` 1つでない `… while`（Prism はそういう形を作らない）は `Unsupported`
4. **15 桁以上の `Float#round(n)` は、CRuby モードでは上の計算の手順を写す**（`FloatOps.lean` の `floatRoundRational`・`intFdivDouble`・
   `bigFdivInt`）。`big2dbl` は最近接偶数への丸め（`intToFloat`）として写す（bignum.c の `big2dbl` を読み、上位 54 ビットと残りの
   ビットで丸めを決めていることを確かめた）。Fixnum の範囲は `-2^62 ≤ n < 2^62`、BDIGIT は 32 ビット（x86_64 の CRuby の設定）
5. **Spinel モードでは、有理数の経路に入る `round(n)`（`usesRationalRound`）を意味論の対象外にする**。Spinel の計算（printf・strtod・pow を
   組み合わせる）は意味論で写していない。そのまま返す・0.0 にする場合と `n ≤ 14` は段階9のまま
6. **ファザー**: 段階14の追加の後に、3割くらいのプログラムへ `w = ((e) % 4)` と `begin w -= 1; 文...; end while (w > 0)`（か
   `end until (w <= 0)`）を足す。本体は each・times と同じ生成（外の変数への代入と puts、`next if c` / `break if c`）で、
   数を減らす文を先頭に置くので必ず終わる。決めるのは段階14と同じ別の乱数なので、足さないプログラムは段階14までと同じ。
   while を含むプログラムは Spinel モードのあふれが対象外になるので、`fuzz-smoke` の分類は `spinel-int64-overflow` が
   `spinel-out-of-model` に少し移る（固定シード 1 の 60 本: 44 agree / 8 int64-overflow / 8 out-of-model → 43 / 4 / 13）
7. **float-check**: CRuby とだけ比べる部分に、15 桁以上の `round(n)` を足した（指数がふつうの大きさのものと非正規化数の近く。
   桁が精度を超えない・小さすぎない桁数を選ぶ）

## 確かめたこと

- 15 桁以上の `round(n)`: ランダムな 12,161 件（指数 -1074〜7、正負、短い10進数を含む）で意味論の CRuby モードと CRuby が全一致
- ファザー: シード 41 の 300 本で新しい種類の不一致なし
- テストプログラム: `do_while.rb`（目標プログラム）、`do_while_control.rb`、`float_round_digits15.rb`（`# known-diff:`・
  `# lean-out-of-model: spinel`）

## 証明

- `DoWhileLemmas.lean`: `doWhileM_of_inv` / `doWhileM_inv_eq`（不変条件は本体の直前の状態に置く）、`doWhileM_once`（条件が偽でも本体は1回）、
  `doWhileM_of_body_brk`
- `DoWhileExamples.lean`: do_while.rb の `num_digits`（段階11の `until` で書いた `digits` と同じ値になる `num_digits_eq_digits`）、
  `popcount`、`at_least_once`（`max n 1`）と、ファイル全体の出力（両モード）
- `Round15Examples.lean`: `10.6.round(15)`、CRuby の丸めで値が変わる `-10.184399793733979.round(15)`、Spinel モードの対象外、
  float_round_digits15.rb 全体の出力（CRuby モード）
- `FloatModExamples.floatRoundN_cruby_pos` は桁数の上限 14 を外した `floatRoundN_cruby_pos_all` の系にした（主張は変えていない）

## 次の候補

- 作ったメソッドが動いている間の `proc { return }`（呼び出しごとの印が要る）
- Spinel モードの 15 桁以上の `round(n)`（Spinel の計算を写すか、Spinel 側が直るのを待つ）
- Struct・rescue・Hash（サブセットに入れる機能の追加なので承認が要る）
