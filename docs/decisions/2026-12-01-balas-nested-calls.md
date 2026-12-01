# 2026-12-01 --by-spec の文ごとの仕様を、入れ子の呼び出しの文に広げる（BalasRuby 段階31）

## 背景

段階28・30 の `bin/balas add --by-spec` は、トップレベルの文が呼び出しの形（`f(...)`・`obj.f(...)`・`C.new(...)`・ブロックつきの
呼び出しと、それを `x = ...`・`puts ...` にしたもの）なら、呼び出しの仕様 `Call<i>` から文の仕様 `Step<i>` を自動で出した。
呼び出しが式の中に入れ子になった文（`puts Fraction.new(1, 2).add(Fraction.new(1, 3)).show`、`s.push(2).push(3)`、
`puts sqrt_newton(2.0, 6) * sqrt_newton(2.0, 6)`、`puts "#{ps.size} primes, #{twin_pairs(ps)} twin pairs"` など）は、
文を `simp` で計算して途中の呼び出しにメソッドの仕様を当てる証明を手で書く必要があった（段階30 の「次にやること」の1番目）。

定理の対象の 34 ファイルを `--by-spec` で調べると、トップレベルの文 243 個のうち手で書く文が 38 個あり、そのうち 13 個は
Proc（ClosureCounter）、残りのほとんどが入れ子の呼び出しだった。

## 決めたこと

- Lean（`lean/SpinelSem/SpecSupport.lean`）に、部分式ごとに `TopStep` を組み立てる補題を足した（意味論・凍結した定理は変えない）:
  - `TopArgs`（引数の並びの仕様）と `topArgs_nil`・`topArgs_cons`・`topArgs_pure`
  - `topStep_pure`: メソッドを呼ばない部分式は、深さによらず同じ結果（`fun _ => rfl`）
  - 呼び出し: `topStep_of_call`・`topStep_of_new`・`topStep_of_send`・`topStep_of_callBlock`・`topStep_of_sendBlock`
    （引数やレシーバが `TopStep`・`TopArgs` で、それ自体に呼び出しを含んでよい）と、Proc の `call`（`topStep_of_procCall`。
    メソッド表の名前 `procCallName` で、Proc を1つ目の引数にして呼ぶ）
  - 呼び出しの間の計算: `topStep_of_binop`・`topStep_of_neg`・`topStep_of_not`・`topStep_of_puts`・`topStep_of_p`・
    `topStep_of_interp`・`topStep_of_arr`・`topStep_of_builtin`（組み込みのメソッド。`∀ inv, dispatchO m inv v f vs st = r` を
    `fun _ => rfl` で示す）。値と状態が決まった後の計算なので、どれも `rfl` で済む
  - 部分式の結果は値（`.ok`）のときだけ扱う。式全体の結果は例外でもよい
- `spinel-sem lean-steps` は、文が呼び出しの形でない（か、呼び出しの形でも結果を項にできない）とき、式の木を評価の順にたどり、
  呼び出しごとの名前・引数・前後の状態・結果と、上の補題を組み合わせた証明の項を出す（`kind: "nested"`）。証明の項の中の
  `(h<j> _)` が j 番目の呼び出しの仕様。メソッドを呼ばない部分式かどうかは、深さ 0・繰り返しの上限 0 でも同じ結果になるかで決める
- メソッドを呼ばないが評価器で示せない文（Proc を含む状態）は、同じ仕組みで呼び出しのない証明の項になる（`kind: "pure"`。
  `step<i>` を自動で証明）
- `bin/balas` は、入れ子の呼び出しの文に `Call<i>_<j>`（j は評価の順）と `step<i>_of_calls`（自動で証明）を作り、
  手で書く `call<i>_<j>` のひな形を作る。状態の名前は `st<i-1>_<j>a`（j 番目の呼び出しの前）・`st<i-1>_<j>b`（後）
- `tests/balas_add/nested.rb`（値オブジェクトのメソッドの連鎖・`sq(3) + 1`・`sq(sq(2))`・式展開の中の呼び出し）を
  `harness/balas_add_check.rb` に足し、埋めた例 `tests/balas_add/BalasNested.hand.lean` で Lean と `bin/balas specs` まで通す。
  `tests/balas_add/steps.rb` の `puts big(2) + y` も自動になったので、`BalasSteps.hand.lean` の手で書く `step5` を `call5_1` に変えた
- 手引き（`docs/balas-spec-guide.md`）に「入れ子の呼び出し」の節を足した

34 対象で `--by-spec` の生成部分がすべて Lean を通ることを作業中に確かめた。手で書く文は 38 個から 3 個になった
（入れ子の呼び出しの文 29 個と、Proc を含む状態でメソッドを呼ばない文 6 個が自動になった）。
残るのは `insertion_sort(c).each { |x| puts x }`（組み込みのメソッドへのブロックつきの呼び出し）と、ClosureCounter の
`apply_each([1, 2, 3], &inc)`・`apply_each([4, 5]) { |v| total = total + v * v }` の2つ。

## 変えていないこと

- 意味論・凍結した定理・既存の定理の主張
- 呼び出しの形の文（段階28・30）の生成。既存の 34 対象の生成部分（`bin/balas specs` が検査）も変わらない
- 信頼する基盤（docs/trust-boundary.md に、`lean-steps` が証明の項を選ぶだけであることを追記）

## 今回しないこと

- 組み込みのメソッドへのブロックつきの呼び出し（`xs.each { ... }`。繰り返しの上限が深さに依存するので `rfl` で済まない）と、
  `&blk` で Proc を渡す呼び出しの分割
- 途中の部分式が例外で止まる文
- 両モードで途中の状態が違うプログラムのモード別の文ごとの仕様
