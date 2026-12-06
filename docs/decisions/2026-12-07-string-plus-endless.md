# 段階121: 終わりのない String の Range の String の幅の `step`（`break` で抜ける形）

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階120 の次の候補から「終わりのない String の幅の `step`
（`break` で抜ける形）」を選んだ。段階119 で `(b..).step(t) { ... }`（`t` は String）を意味論に入れた（`strPlusNext b t none` を
`blockLoop` で回す）が、補題は終わりのある形（段階120、`str_plus_step_inv`）にしかなかった。証明だけの段階で、意味論・
`harness/ast.rb`・凍結した主張は変えていない。

## 何を言うか

終わりがないので、CRuby 4.0.4 の `range_step` の `+` で進む枝は止まらない（`("a"..).step("b")` は `"a"`, `"ab"`, `"abb"`, ... を
渡し続ける。幅が空でも同じ値を渡し続ける）。`i` 番目の値は終わりのある形と同じく `plusStr b t i` で、どの番号でも必ず渡す
（`strPlusNext_endless`。定義どおりなので `rfl`）。

繰り返しは自分では終わらないので、ブロックが `break` で抜けるところまでを言う。終わりのない `a.step(nil, s)` の
`inf_step_breaks`（段階84）と同じ形にした。

- `str_plus_step_inf_breaks`: ブロックが `N` 回目より前は成功して不変条件 `I` を進め、`N` 回目までのどこかで `break v` で抜ければ、
  呼び出しは `v` を返して `Q v` で終わる（上限は `N` より大きいこと）。証明は `blockLoop_endless_stops` の当てはめ
- `Q` は `break` したときの状態について言えるので、ブロックが外の変数を書き換えていれば、`break` のあとの状態にその値が残っている
  ことを言える（`count_upto_len_call`）

Integer の `a.step(nil, s)` と違い、Fixnum の範囲の前提は要らない（値は String で、あふれない）。

## 仕様（`tests/programs/string_plus_endless_spec.rb`・`Specs/StringPlusEndlessSpec.lean`）

- `first_long_call`: `(a..).step(t) { |w| break w if w.length >= n }` は、`K` 番目より前の長さが `n` より小さく `K` 番目が `n` 以上なら
  `plusStr a t K` を返す。`first_long_reach_call`（幅が空でなく `n = |a| + m * |t|` なら `m` 番目）はその系
- `count_upto_len_call`: 外の変数 `c` を数えながら進み、長さがはじめて `n` を越えたところで `break`。`K` を返す（Spinel モードでは
  `K` が int64 に収まる前提）。`count_upto_len_reach_call`（`n = |a| + m * |t|` なら `m + 1`）はその系

Spinel は String の幅を Integer に変えようとして TypeError になる（T30、`reports/2026-12-06-string-range-step.md`）ので、テストプログラムは
先頭に `# spinel-bug:` の印をつけた。

## 対象にしなかったもの

- 終わりのない String の Range の整数の幅の `step`（`("a"..).step(2) { ... }`、`walkEveryLoop` を終わりのない `StrWalk` で回す形）
- `step` の Enumerator の `size`（CRuby は nil。意味論は ArithmeticSequence でない Enumerator の `size` を対象外にしている）
- 回数が `2^970` を越える `ruby_float_step`、配列の `reverse_each` の Enumerator を包んだ Enumerator の `next`
