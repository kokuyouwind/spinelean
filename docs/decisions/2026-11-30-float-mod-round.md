# 2026-11-30 Float の `%` と `round(ndigits)` を足す（BalasRuby 段階9）

段階6（docs/decisions/2026-11-30-float.md）で外した Float の `%` と桁数つきの `round` を足す。
段階8（Proc）の完了時に挙げた次の候補のうちの残り。着手は 2026-11-30 にユーザーが「つづきよろしく」で承認した
（サブセットへの機能追加の承認を含む）。

CRuby の挙動は `numeric.c`（`flodivmod`・`flo_mod`・`flo_round`・`round_half_up`・`float_round_overflow`・`float_round_underflow`・
`rb_int_round`）を読み、CRuby 4.0.4 の実機で確かめた。Spinel は `/opt/spinel/lib/spinel_rt.h`（`sp_fmod`）と `lib/sp_core.c`
（`sp_float_prec_op`）を読み、固定したバイナリで確かめた。

## 決めたこと

1. **`Float#%`**（`Integer % Float`・`Float % Integer` も。Integer は先に倍精度にする）: CRuby の `flodivmod` と同じ手順（`floatMod`、`FloatOps.lean`）
   1. 右辺が NaN なら NaN
   2. **右辺が 0（`0.0`・`-0.0`・`0`）なら ZeroDivisionError**（Ruby 4.0 の挙動。古い Ruby の NaN ではない。Spinel も同じ）
   3. 左辺が 0 か、右辺だけが無限大なら `mod = x`。それ以外は C の `fmod(x, y)`。`fmod` は正確なので、有限の値どうしは整数の剰余で計算する（`fmodFinite`）。左辺が無限大か NaN なら NaN
   4. 符号を合わせる: 必要なら `mod + y`（ここだけ丸める。`-1.0e-14 % 360.0` は `360.0`）
   - `-6.0 % 2.0` は `-0.0`（`fmod` が符号つきの 0 を返し、0 には符号を合わせない）。`-2.0 % Infinity` は `Infinity`
   - 数でない右辺は TypeError（`String can't be coerced into Float`）
2. **符号の合わせ方だけ CRuby と Spinel で違う**（`modNeedsAdjust`）。CRuby は `y * mod < 0` を倍精度の積で調べるので、積が 0 にアンダーフローすると
   合わせない（`-1000000.0 % 7.096367977191916e-247` が負になる）。Spinel は `mod != 0 && (mod < 0) != (y < 0)` で符号を直接比べる。
   意味論はモードごとに合わせる（`floatBinOp` にモードを渡すようにした）。違うのは積がアンダーフローするときだけ。
   CRuby の挙動のほうが「結果は右辺と同じ符号」という説明から外れるので、Spinel への報告はしない（分類は「CRuby 固有の挙動」。
   `known-diff: spinel-float-mod-sign-underflow`、`float_mod_underflow.rb`）
3. **`Float#round(ndigits)`**（`floatRoundN`、`Eval.lean`。引数は Integer のリテラルか変数）: CRuby の `flo_round` と同じ
   - 値が 0 なら、`ndigits > 0` で値そのもの（`-0.0` を保つ）、それ以外は Integer の 0
   - `ndigits = 0`: 引数なしの `round` と同じ
   - `ndigits < 0`: `to_i` してから Integer として 10^(-ndigits) の倍数に丸める（ちょうど半分は 0 から遠い方。`intRoundPow10`）。正確な整数の計算。
     NaN・無限大は FloatDomainError
   - `ndigits > 0`: 無限大と NaN はそのまま。`frexp` の指数で、桁が精度を超えるならそのまま（`roundOverflow`）、小さすぎるなら `0.0`（`roundUnderflow`、符号によらず）。
     それ以外は `s = 10^ndigits` として CRuby の `round_half_up(x, s) / s`（`roundHalfUp`）。`x * s` の丸めの誤差で一つずれた結果を
     `(f + 0.5) / s <= x` で直すので、`1.005.round(2)` は（倍精度の 1.005 は 1.005 より小さいのに）`1.01` になる
4. **意味論の対象外にしたもの**（推測で埋めない）
   - `ndigits > 14` で、上の overflow / underflow の判定に当たらないもの: CRuby は `10^ndigits` が倍精度で正確でないとして有理数で計算し
     （`rb_flo_round_by_rational`）、Spinel は10進の文字列で計算する。どちらも読み切っていないので両モードで対象外
   - `ndigits` が C の `int` に収まらないもの（CRuby は RangeError、Spinel は桁数を読み違えて値をそのまま返す）
   - Spinel モードの `ndigits < 0`: Spinel は `round(x / 10^-n) * 10^-n` を倍精度で計算するので、2^53 を超える値（`9.2233720368547e18.round(-1)`）や
     `10^-n` があふれる桁数（`123.456.round(-400)` が RangeError）で CRuby と違う（`known-diff: spinel-float-round-negative-digits-double`、
     `reports/2026-11-30-float-round-negative-digits.md`）
   - Spinel モードで、0 でない値の `round(n)` が `-0.0` になる場合: Spinel は桁数がリテラルのときだけ `0.0` を返す（変数なら `-0.0`）。
     同じ式の答えが書き方で変わるので Spinel のバグとして下書きした（`reports/2026-11-30-float-round-literal-digits-negative-zero.md`、
     `# spinel-bug:` の `float_round_neg_zero.rb`）
   - **Spinel で型が実行時まで決まらない値（poly）の `round(n)`** は、補正なしの `round(x * 10^n) / 10^n` になる（`sp_poly_round_n`）。
     静的な型で答えが変わるので意味論では表せない。Spinel のバグとして下書きした（`reports/2026-11-30-float-round-poly-receiver.md`、
     `# spinel-bug:` の `float_round_poly.rb`）。目標プログラム `angle.rb` は、最初は `normalize_deg(-720)` で Integer も渡していたため
     `show_fixed` の引数が poly になってこれに当たった。`-720.0` に直した（Integer を渡したときの仕様は `normalize_int_call` で証明してある）
5. **翻訳**（`RubyM.lean`）と一般の定理（`DenoteProof.lean`）は変えていない。`binop .mod` と `dispatch` の `"round"` はそのまま新しい評価器の枝に入る

## 外したもの（理由）

- `floor(n)` / `ceil(n)`・`truncate(n)`（CRuby は `round` と別の補正をする。必要になったら足す）、`round(half: ...)`、`divmod`・`modulo`・`remainder`
- `Integer#round(n)`、`Float#round` に Float の桁数を渡す形（`2.5.round(1.5)`）
- 有理数の計算に入る桁数（上の 4）

## 目標プログラムと定理（`FloatModExamples.lean`）

`tests/programs/angle.rb`: 角度の正規化 `normalize_deg(a) = a % 360.0`、2つの角度の差 `angle_diff(a, b)`（`(b - a) % 360.0` が 180 を超えたら 360 を引く）、
小数点以下 n 桁の表示 `show_fixed(x, n) = "#{x.round(n)}"`。

- `normalize_call` / `normalize_int_call`: どの Float（NaN・無限大を含む）/ Integer `a` でも、`normalize_deg(a)` は `normSpec cr a`（`fmod` と符号の合わせ。
  `cr` はモード）を返し、状態を変えない
- `angle_diff_call`: どの Float `a`, `b` でも `diffSpec cr a b` を返す
- `show_fixed_call`: `x.round(n)` が値 `v` を返すなら `show_fixed(x, n)` は `v.to_s`。`floatRoundN_cruby_pos`: CRuby モードで 1 ≦ n ≦ 14 なら `round(n)` は例外にならない
- 具体的な値（`decide +kernel`）: `normalize_tiny_neg`（`-1.0e-14` の正規化は `360.0`。結果は [0, 360) ではなく [0, 360] に入る）、
  `normalize_neg_720`（`-720` の正規化は `-0.0`。angle.rb では `-720.0`）、`lit_1005_below` / `round_1005` / `round_1005_naive`（倍精度の 1.005 は 1.005 より小さいが
  `round(2)` は `1.01`。CRuby の補正がなければ `1.0`）
- `angle_rb_program`: ファイル全体の出力（両モード）

## 差分テスト

- `harness/float_check.rb` に `%`（Float 同士・Float と Integer。右辺は 0 でない値）と `round(n)`（1 ≦ n ≦ 14 と、overflow / underflow に当たる 15 以上、
  x.xx5 の境目の値）を足した。CRuby と Spinel で答えが違う組（`%` の積のアンダーフロー、`round(n)` の `-0.0`）は作らない。
  負の桁数の `round` は CRuby と Lean(cruby) だけで比べるファイルを別に作る。2026-11-30 にシード 3・6・7・8・11・21・22 で計 10 万行あまり、全一致
- `harness/fuzz_gen.rb`: Float の式で `e % リテラル`（右辺は絶対値 1 以上）と `(正の値).round(n)`（1 ≦ n ≦ 14）を作る
- テストプログラム: `float_mod.rb`、`float_mod_zero.rb`、`float_mod_int_zero.rb`、`float_mod_type_error.rb`、`float_mod_underflow.rb`（known-diff）、
  `float_round_digits.rb`、`float_round_neg_digits.rb`（known-diff・Spinel モードは対象外）、`float_round_neg_zero.rb`・`float_round_poly.rb`（spinel-bug）と目標プログラム `angle.rb`

## 凍結済みの主張への影響

`Correct.lean` の主張の文面は一行も変えていない。評価器が変わったのは、これまで `outOfModel` だった組（Float が絡む `%`、Float の `round` に
Integer を1つ渡す形）だけで、それ以外のプログラムの振る舞いは同じ。`DenoteCorrect` / `RunDenoteCorrect` は評価器と翻訳の一致を全称で述べる主張で、
証明は変更なしで通った。

## ほかに見つけたこと

`harness/fuzz.rb --seed 9 --count 300` で、今回の機能と関係しないプログラム（`yield` の値と Integer を `if` で混ぜる形）が Spinel で
コンパイルできない（`spinel-compile-error`。C の型の不一致）ものが1本出た（`build/fuzz/seed-9/case-0229.rb`）。今回は調べていない。
