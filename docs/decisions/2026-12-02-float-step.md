# 段階47: Float の step（2026-12-02）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従ってスレッドで決めた。段階45 で見送った Float の `step` を入れる。

## 入れたもの

- `Eval.lean` の `blockSendO`: 始まり・終わり・幅のどれかが Float の `step` のブロックつきの呼び出し（`fstepO`）
  - `a.step(b) { |x| ... }`・`a.step(b, s) { |x| ... }`（a は Integer か Float、b・s は Integer か Float で、どれかが Float）
  - `(a..b).step(s) { |x| ... }`・`(a...b).step(s) { ... }`（a・b は Integer、s が Float。意味論の Range の端は Integer だけ）
  - 受け手を返す。幅が 0（`0.0`・`-0.0` を含む）なら ArgumentError「step can't be 0」。数でない引数は意味論の対象外
- `FloatOps.lean`: CRuby 4.0.4 の `ruby_float_step_size` を写した `floatStepSize` と、`ruby_float_step` の `i` 回目の値 `floatStepAt`
- `harness/float_step_check.rb`（`make float-step-check`）: ランダムな始まり・終わり・幅（10進の小数、逆向き、NaN・無限大、Integer との混在、
  Range の `...`）で CRuby・Spinel・意味論（両モード）を比べる
- 定理（`FloatStepLemmas.lean`）: `fstepNext_not_past_end`・`fstepNext_not_below_end`（ブロックに渡す値は、幅が 0 以上なら終わりを越えず、
  負なら下回らない。幅が有限で 0 でないとき）、`floatStepSize_tenths`（`0.0.step(0.3, 0.1)` は 4 回で、素朴な計算の 3 回と違う。`decide +kernel`）

## 決めたこと

- **CRuby の手順を倍精度の演算のまま写す**。CRuby は回数 `n` を先に計算し（`(end - beg) / unit` に誤差 `err` を足して床をとり、
  `(n + 1) * unit + beg` が終わりを越えなければ 1 足す）、`i` 回目の値を `i * unit + beg`（`i` を倍精度にしてから掛ける）で作り、
  終わりを越えたら終わりの値にする。足し込まないので、`0.1.step(1.0, 0.1)` の値は `0.30000000000000004` などになる
  （足し込む実装とは違う値になりうる）。CRuby のソース（numeric.c、タグ v4.0.4）を読んで写した。Spinel（`sp_float_step_size`・`sp_float_step_at`）も同じ手順
- 誤差の定数 `DBL_EPSILON` は `2^-52` を10進で正確に書いたもの（`5^52 × 10^-52`）。`floor` は Integer への床（`floatToIntWith .floor`）を倍精度に戻して計算する
  （有限の値の床は倍精度で正確に表せる）
- 幅が無限大なら、始まりの値を1回だけ渡す（向きが合うとき）。NaN が絡むと1回も渡さない。終わりが無限大で幅が有限なら止まらない（fuel 切れ）
- 幅が 0 の判定は CRuby の `rb_equal(step, 0)` と同じく、Integer の 0 と Float の `0.0`・`-0.0`
- `blockSendO` の場合は引数の組み合わせごとに書いた（`.int`・`.float` の組）。変数で受ける場合を足すと、`DenoteProof.lean` の
  `blockSendO_congr` の場合分けで仮定が簡約されなくなるため

## 差分テストの結果

`make float-step-check`（120 個）と、シード 2〜6 の 200 個ずつで、CRuby・Spinel・意味論（両モード）がすべて一致した。
`tests/programs/float_step.rb` もテストプログラム集に足した。Spinel の違いは見つからなかった。

## 次の候補

Float の端を持つ Range（`(1.0..2.0).step(0.5)`。意味論の Range の端を Float にする必要がある）、`step` のキーワード引数（`by:`・`to:`）、
ブロックなしの `step`（`Enumerator::ArithmeticSequence`）。
