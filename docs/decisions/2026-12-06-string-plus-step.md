# 段階120: String の Range の String の幅の `step` の一般の仕様

範囲はユーザーの「実装範囲はおすすめで進めてよい」（2026-12-02）に従い、段階119 の次の候補から「String の幅の `step` の一般の仕様」を
選んだ。段階119 で `(b..e).step(t) { ... }`（`t` は String）を意味論に入れた（`strPlusNext` を `blockLoop` で回す）が、補題は
整数の幅（`strStepO_inv`）にしかなく、String の幅については具体的な値の `program_output` しかなかった。証明だけの段階で、
意味論・`harness/ast.rb`・凍結した主張は変えていない。

## 何を渡すか

`i` 番目の値は始まりに幅を `i` 回つないだ文字列 `plusStr b t i`（`b + t + ... + t`）。どこまで渡すかは始まりと終わりの辞書順
（`charsCmp`、`String#<=>`）で決まる。

- 始まりが終わりより後（`b > e`）: 何も渡さない（幅によらない。`b + t` は `b` より前に来ないので向きが合わない）。`strPlusNext_desc`
- 始まりと終わりが同じ: 端を含むときだけ始まりを1つ渡す。`strPlusNext_same`
- 始まりが終わりより前で幅が空でない: 終わりより前（端を含めば同じものも）の値を渡す（`plusIn`）。`strPlusNext_asc`
- 一度渡さなくなったら、そのあとも渡さない（`plusIn_mono`）。伸ばした文字列は伸ばす前より後に来るので、`v ≥ e` になった値を伸ばしても
  `e` より前に戻らない。だから渡す値は先頭から続く番号で、「最初の `N` 個を渡して `N` 番目で止まる」という前提の形で足りる
- 終わりが始まりに幅をちょうど `m` 回つないだ文字列なら、`m` 番目まで（端を含まなければ `m - 1` 番目まで）。`strPlusNext_reach`

止まらない形もある: `("a".."b").step("zz")` は `"a"`, `"azz"`, `"azzzz"`, ... がどれも `"b"` より前なので CRuby も止まらない。
始まりが終わりの前置きでないと、伸ばしても終わりを越えない。一般の補題は止まる番号 `N` を前提に取るので、この形は前提を満たさない。

## 補題（`StringPlusStepLemmas.lean`）

- 辞書順: `charsCmp_append_left`（共通の前置き）、`charsCmp_prefix`・`charsCmp_prefix_swap`（真の前置きは前）、`charsCmp_append_of_gt`、
  `charsCmp_cases`
- 値: `plusStr`・`plusStr_toList_add`・`plusStr_length`（長さは `b.length + i * t.length`）・`charsCmp_plusStr`（幅が空でなければ
  `i` 番目と `m` 番目の比べは番号の比べ）
- 繰り返し: `blockLoop_fun_inv`（番号だけで決まる値の `blockLoop`）と、それを当てはめた `str_plus_step_inv`。呼び出しの形は
  `blockSendO_srange_plus`・`sendBlock_srange_plus`

## 仕様（`tests/programs/string_plus_step_spec.rb`・`Specs/StringPlusStepSpec.lean`）

- `count_plus_call`: 最初の `N` 個を渡して止まるなら `N` を返す。`count_plus_reach_call`（終わりが `a + t * m` なら `m + 1`）と
  `count_plus_desc_call`（始まりが後なら 0）はその系
- `total_len_call`: 渡した値の長さの合計 `lenSum a t N`。`total_len_reach_call` は `2 * x = (m + 1) * (2 * a.length + m * t.length)`

Spinel は String の幅を Integer に変えようとして TypeError になる（T30、段階119 の `reports/2026-12-06-string-range-step.md`）ので、
テストプログラムは先頭に `# spinel-bug:` の印をつけた。

## 対象にしなかったもの

- 終わりのない Range の String の幅の `step`（止まらないので `break` で抜ける形の補題が要る）
- `step` の Enumerator の `size`（CRuby は nil）・`inspect`、幅を省いたブロックなしの `step`
- 回数が `2^970` を越える `ruby_float_step`、配列の `reverse_each` の Enumerator を包んだ Enumerator の `next`
