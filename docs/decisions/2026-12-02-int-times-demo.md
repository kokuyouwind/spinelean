# 実証: Integer#times の裏づけ（2026-12-02）

docs/roadmap.md の「L0 で（いつでも始められる）」の実証のうち、`Integer#times` を行った。サブセットへの機能追加はしていない。

## 何をしたか

- `tests/programs/int_times.rb` に、CRuby 4.0.4 の `numeric.rb`（https://github.com/ruby/ruby/blob/v4.0.4/numeric.rb）にある
  `Integer#times` の Ruby の定義を BalasRuby で写した `int_times(n)` を置いた。変えたのは3つ:
  - 受け手 `self` を引数 `n` にした（組み込みクラスを開く形は L1）
  - ブロックなしで Enumerator を返す枝（`unless defined?(yield)` と `Primitive.cexpr!`）を除いた（Enumerator と Primitive は意味論の外）
  - `i = i.succ` を `i = i + 1` にした（意味論に `succ` がない。Integer では同じ値で、`i < n` なので Spinel モードでもあふれない）
- `lean/SpinelSem/Specs/IntTimes.lean` で、この Ruby の定義を評価した結果が、意味論が Lean で直接定めた組み込みの `times`
  （`blockSendO` の `.int n, "times"`。`blockLoop` と `timesNext`）と同じになることを示した。
  - `int_times_call`（値の段階）: 受け手が Integer `n` なら、`int_times` を呼ぶ `callBlockO` の結果は、組み込みの `times` の
    `blockSendO` の結果と**等しい**（メソッドの本体の fuel が `n + 12` 以上、組み込みの繰り返しの上限が `n + 1` 以上）
  - `int_times_eq_times`（式の段階）: 受け手の式が Integer に評価されるなら、十分大きなすべての fuel で
    `eval (int_times(e) { |ps| body })` = `eval (e.times { |ps| body })`。等式なので、出力・`break`・`next`・ブロックの中の
    `return`・例外・意味論の対象外のどれでも一致する
  - `int_times_eq_times_tame`: 受け手が変数で、ブロックの本体が `tame` の範囲なら、前提はメソッド表・引数の数・受け手の範囲だけ
  - 系「ブロックが受け手の変数を変えても回数は最初の値」: 組み込みの `times` は `timesNext n` で回り、`timesNext` は状態を見ない
    （`timesNext_indep`）。`int_times` も引数に値を写してから回る。ファイル全体の出力の定理（`program_output`）にも
    `int_times(n) { n = 10; c += 1 }` が 3 回まわる例が入っている
- `lean/SpinelSem/BlockRunLemmas.lean` に、ブロックの本体がよく振る舞うこと（`BlockRunOk`）と、それが成り立つ本体の範囲（`tame`）を置いた。
- `harness/int_times_check.rb`（`make check` の `int-times-check`）で、ランダムな受け手とブロックの本体について、`int_times` の
  CRuby・Spinel・意味論（両モード）の一致と、組み込みの `times` との一致を確かめる。

## 決めたこと

- **前提 `BlockRunOk` を置いた**: `yield` で呼ぶブロックは `break`・`return` を呼び出しの印 `d`（`frames` の長さ）つきの
  `brkOut d`・`retOut d` にして伝え、ブロックを渡した呼び出し（`callBlockO`）が印を見て受け止める。組み込みのブロックは印を使わない。
  二つが一致するには、ブロックの本体が「正常・`next`・`break` で終わるなら `frames` を変えず、この呼び出しの印の `brkOut`・`retOut` を
  自分から出さない」ことが要る。Ruby から読んだ本体はいつもそうだと考えているが、意味論のすべての式についての一般の証明はしなかった
  （評価器のすべての場合についての帰納法で、`DenoteProof.lean` の単調性と同じくらいの量になる見込み。さらに、メソッドの本体に直接
  `break` を書いた AST では成り立たない。Ruby はそれを構文エラーにするが、意味論の AST はその形を持てる）。
  代わりに、リテラル・変数・代入・演算・`if`・並び・`&&`・`||`・`!`・`puts`・式展開・`next`・`break`・`return` でできた本体（`tame`）
  について証明した（`blockRunOk_of_tame`）。メソッド呼び出し・`yield`・ブロックつきの呼び出し・Proc を含む本体は、前提として残る。
  これは既存の定理の主張の変更ではなく、新しい定理の前提。
- **ブロックの引数は 0 個か 1 個**: 組み込みの `times`（`blockO`）は引数 2 個以上のブロックを意味論の対象外にし、`yield` のブロックは
  足りない分を nil にする。2 個以上は両者が違うので、前提にした。
- **Spinel モードでは `n ≤ int64Max`**: 意味論の Spinel モードの値はいつも int64 に収まるが、それを定理の外から仮定せず、前提にした。

## 測った量

手で書いた証明は `Specs/IntTimes.lean` の仕様の部分が約 290 行、`BlockRunLemmas.lean` が約 270 行（見積もりは中・約 250 行）。
`tame` の範囲の証明（純粋な計算が呼び出しの印を出さないことを含む）が見積もりになかった分。

## 差分テストで見たこと

Spinel の組み込みの `times` は、ブロックが受け手の変数を書き換えると回数が変わる（既知のバグ。reports/2026-11-30-times-receiver-reevaluated.md）。
`x += 1` を書いたブロックでは止まらない。Ruby で書いた `int_times` は Spinel でも CRuby と同じに動く（引数に値を写すので）。
`int-times-check` は、受け手を書き換えるブロックを Spinel の組み込みの `times` では比べない。

## 次

- `BlockRunOk` を、Ruby から読める AST（メソッドの本体に直接 `break`・`next` を書かない形）のすべての本体について証明すると、
  前提なしで「どんなブロックでも」と言える。評価器のすべての場合についての帰納法になる
- `succ` を意味論に足すと、CRuby の定義をそのまま写せる（機能の追加なので承認が要る）
