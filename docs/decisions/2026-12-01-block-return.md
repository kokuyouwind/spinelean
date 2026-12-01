# 2026-12-01 ブロックの中の return、proc の break と return、Integer の桁数つきの丸めを足す（BalasRuby 段階14）

段階13（PR #27）の「次の候補」のうち、(a) `yield` で呼ばれるブロックと proc の本体の `return`、(b) proc の `break`、
(c) `Integer#floor(n)` / `truncate(n)` を進めた。着手はコーディネーター経由のユーザーの方針（ツールとして使える完成を優先、
サブセット外の大きな機能追加は承認を待つ）に沿い、段階12・8 で「必要になったら足す」としていたものを埋める範囲にとどめた。
`begin … end while` は入れていない（次の候補）。

## CRuby と Spinel の挙動（2026-12-01 に CRuby 4.0.4 と固定した Spinel で確かめた）

次はすべて CRuby と Spinel で出力・終了ステータス・例外クラスが一致した（`tests/programs/block_return.rb`・`proc_break.rb`・
`proc_break_escape.rb`・`proc_break_plain.rb`・`proc_return_top.rb` に残した）:

- `yield` で呼ばれるブロックの `return v` は、ブロックを書いたメソッドから v で戻る。入れ子のブロック、`each` の中のブロック、
  lambda の本体に書いたブロック（lambda から戻る）でも同じ
- `&blk` を受け取るメソッドに書いたブロック（`m { ... }`）の `break v` は、その呼び出し `m(...)` を値 v で終える。
  受け取ったメソッドが別のメソッドに `&b` で渡してから呼んでも同じ。再帰の中で書いたブロックは、それを書いた回の呼び出しを終える
- 同じブロックの `return v` は、呼び出しを書いたメソッドから戻る。トップレベルに書いたものはプログラムを終える（終了ステータス 0、以降の出力なし）
- 呼び出しが終わった後で呼ばれたブロックの `break`、`proc { }` で作った Proc の `break` は LocalJumpError（`break from proc-closure`）
- メソッドが終わった後で呼ばれた Proc の `return` は LocalJumpError（`unexpected return`）。作ったメソッドが動いている間に呼べば、そのメソッドから戻る
- `Integer#floor(-k)`・`ceil(-k)`・`round(-k)`・`truncate(-k)` は 10^k の倍数への丸め（`round` はちょうど半分なら 0 から遠い方）。
  正の桁数と 0 は値そのもの、引数なしも値そのもの

**差があったもの**（Spinel のバグの候補。`reports/2026-12-01-int-round-digits-overflow.md` に下書き、未提出）:

- 結果が int64 を超える丸め（`9223372036854775807.ceil(-1)`）: CRuby は Bignum、Spinel は例外にならず違う値（`9223372036854775800`）
- 19 桁以上（`1234.ceil(-19)`）: CRuby は `10000000000000000000`、Spinel は `0`
- 桁数が C の int に収まらない（`1234.floor(2147483648)`）: CRuby は RangeError、Spinel はそのまま計算する

## 決めたこと

1. **`yield` で呼ばれるブロックの `return v`**: `yieldBlkO` が本体の `ret v` を新しい失敗 `Error.retOut d v`（`d` はブロックの中の `frames` の長さ。
   段階7の `brkOut` と同じ印）にする（`retToO`）。`retOut` は途中のメソッドの呼び出し（`catchRetO` は `ret` しか受け止めない）を通り抜け、
   ブロックを渡した呼び出し（`callBlockO`）が、`d` が自分の直前の `frames` の長さなら `ret v` に戻す。そこから先は段階12と同じで、
   ブロックを書いたメソッド（か lambda）の呼び出しが値 v にする。ローカル変数と `frames` は、その呼び出しが元に戻す
2. **proc の `break v`**: `invokeProcO` が、lambda でない Proc の本体の `brk v` を `Error.brkProc a v`（`a` は Proc のヒープの番地）にする。
   `&blk` を受け取るメソッドにブロックを書いた呼び出し（`callProc` / `sendProc` で、渡すものの AST が lambda でない `procLit` のもの。`Expr.isBlockLit`）は、
   結果に `homeO` を当て、渡した Proc の番地の `brkProc` を値 v にする（ローカル変数と `frames` は呼び出しの前に戻す）。
   Proc の番地は作るたびに新しいので、再帰の中で同じブロックを書いても、それを書いた回の呼び出しだけが受け止める
3. **proc の `return v`**: 同じく `Error.retProc a v` にし、ブロックを書いた呼び出しの `homeO` が `ret v` に戻す（呼び出しを書いたメソッドから戻る）
4. **トップレベルまで来たもの**（`topError`。`RunResult.adjust` で、while・ブロック・Proc を含むプログラムにだけ当てる）:
   - `ret v`: トップレベルに書いた `&blk` のブロックの `return`。プログラムを正常に終える
   - `brkProc`: どこにも受け止められない proc の `break`。LocalJumpError（`break from proc-closure`）。Ruby では `break` を実行したところで例外になるが、
     `rescue` を持たない意味論では、そこからトップレベルまで伝えても出力と例外クラスは同じ
   - `retProc`: 受け止められない proc の `return`。**意味論の対象外**。作ったメソッドがまだ動いていれば Ruby ではそこから戻るが、
     意味論は Proc を作ったメソッドの呼び出しを覚えていない（覚えるには、メソッドの呼び出しごとに区別できる印が状態に要る）
5. **`harness/ast.rb` が読まないもの**（信頼する基盤）:
   - `f(&proc { ... })`・`f(&Proc.new { ... })`（`&` の後ろに直接書いた lambda でない Proc）。意味論の AST が `f { ... }` と同じになるが、`break` と `return` の
     行き先が違う（`proc { }` の `break` は LocalJumpError）
   - `initialize` の本体（lambda の本体を除く）の中で `&blk` に書いたブロックの `return`。`ret` に戻すと `new` の値が変わってしまう（Ruby では変わらない）
6. **`Integer#floor(n)`・`ceil(n)`・`round(n)`・`truncate(n)`**（`intRoundN`）: 桁数が C の int の外なら対象外。0 以上なら値そのもの。負なら 10^k の倍数への丸め
   （`intRoundTo`。CRuby モードは正確な整数、`k > 400` は対象外）。Spinel モードは `k ≤ 18` で結果が int64 に収まるときだけ（それ以外は上の差があるので対象外）。
   引数なしの 4 つは値そのもの。ついでに Float の `truncate`（引数なし。`to_i` と同じ）も足した
7. **一般の定理 `DenoteCorrect` / `RunDenoteCorrect`（凍結済み）は主張を変えずに、新しい形まで証明を延ばした**（`DenoteProof.lean`。`conv_of_retToO`・`conv_of_homeO`・
   `homeO_congr`・`homeO_eventually`）。翻訳 `denote` の `callProc`・`sendProc` は、`callProcM` / `sendProcM` の最後の引数（既定 `false`）に `pe.isBlockLit` を渡す。
   `Correct.lean` の文面は変えていない（全称の主張は強めの方向）

### 試してやめた設計

- **トップレベルまで来た `retProc` を LocalJumpError にする**: 作ったメソッドがまだ動いている（`proc { return 1 }` を同じメソッドの中で呼ぶ）場合に、
  Ruby は値を返して続けるのに、意味論は例外で止まってしまう。対象外にした
- **Proc に「作ったメソッドの呼び出し」の印を持たせる**: 印に使えるもの（呼び出しの深さやヒープの大きさ）では、呼び出しが入れ子になったときに区別できない。
  呼び出しごとにヒープに印を置く形は、段階13までのすべてのプログラムのヒープの形を変えるので見送った

## 凍結していない補題の主張の変更

- `yieldBlkO_cons`（`YieldLemmas.lean`）: 右辺を `noRetO` から `retToO (.retOut F.length)` を通す形にした（定義を展開した形を言い直しただけ）
- `runProgram_of_noWhile`（`Eval.lean`）: 主張は同じ。`topError` は `hasWhile` が true のプログラムにだけ当てるので、証明に `h` を足しただけ

段階0〜13の例の定理の主張は変えていない（`RubyMLemmas.callsProgram_correct` などの証明で、`Option.bind_none` と `ite_self` を `simp` に足した）。

## 目標プログラムと定理（`BlockReturnExamples.lean`、補題は `BlockReturnLemmas.lean`）

`tests/programs/block_return_search.rb`:

- `index_of_found` / `index_of_missing`（**ブロックの中の `return` で早期に戻る探索**）: `each_below(xs.size) { |i| return i if xs[i] == t }; nil` は、
  t が最初に現れる位置 j を返し、なければ nil。状態は変えない。ブロックの `return` が `each_below`（while でブロックを呼ぶトップレベルのメソッド）を
  通り抜けて `index_of` の値になることを、段階7の `each_below` の高階の仕様（`each_below_run`）と `yieldBlkO_ret`・`callBlockO_retOut` で示した
- `bounded_call`（**`&blk` に渡したブロックの `break`**）: `apply_plus1(x) { |y| break cap if y > cap; y * 2 }`（`apply_plus1` は `b.call(n) + 1`）は、
  `x > cap` なら `+ 1` を飛ばして `cap`、そうでなければ `2x + 1`。ヒープの末尾に `cap` のセルとブロックの Proc を置く
- `round_gap_call`: `n.ceil(-2) - n.floor(-2)` は、n が 100 の倍数なら 0、そうでなければ 100（両モード。Spinel モードでは丸めた値が int64 に収まること）
- `block_return_search_rb_program`: ファイル全体の出力（両モード）

## 差分テスト

- テストプログラム: `block_return.rb`・`proc_break.rb`・`proc_break_escape.rb`・`proc_break_plain.rb`・`proc_return_top.rb`・`int_round_digits.rb` と目標プログラム、
  Spinel のバグの回帰 `int_round_digits_overflow.rb`・`int_round_digits_big.rb`（`# spinel-bug:`）
- ランダム差分テスト（`harness/fuzz_gen.rb`）: プログラムの最後に、(1) クラス K があれば、`yield` で呼ばれるブロックの中の `return (e) if c` を使うメソッドとその呼び出し、
  (2) `&b` を受け取る Integer のメソッドがあれば、ブロックの `break (e) if c` を使う呼び出し、(3) `((e) % 10^15).floor(-k)` などを足す。
  足すかどうかは別の乱数で決め、生成はそれまでの生成の後で行うので、足さないプログラムは段階13までと同じ。
  受け手を 10^15 で割った余りにするのは、結果が int64 を超える丸め（上の差）を生成しないため
- 結果（2026-12-01、縮小なし）: シード 41 の 300 本は 209 一致・91 既知、シード 42（`--procs`）の 300 本は 228 一致・72 既知で、どちらも新しい種類の不一致なし。
  受け手を 10^15 で割る前は、シード 41 の 16 番で上の Integer の丸めの差（`spinel-differs`）が出た
