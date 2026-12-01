# 2026-12-01 --by-spec の文ごとの仕様を、組み込みのメソッドへのブロックと `&` で Proc を渡す呼び出しに広げる（BalasRuby 段階32）

## 背景

段階31（docs/decisions/2026-12-01-balas-nested-calls.md）で、呼び出しが式の中に入れ子になった文も、文の中の呼び出しごとの
仕様 `Call<i>_<j>` から文の仕様 `Step<i>` を自動で出せるようになり、定理の対象の 34 ファイルで手で書くトップレベルの文は
38 個から 3 個になった。残りの3つは次の形だった。

- `insertion_sort(c).each { |x| puts x }`（InsertionSort）: 組み込みのメソッドへのブロックつきの呼び出し。
  ブロックの本体を繰り返す回数の上限が深さ `k`（文脈の fuel）なので、段階31 の補題のように `rfl` では示せない
- `apply_each([1, 2, 3], &inc)`（ClosureCounter）: `&` で Proc を渡す呼び出し（`callProc`）
- `apply_each([4, 5]) { |v| total = total + v * v }`（ClosureCounter）: `&f` を受け取るメソッドへのブロック。
  意味論ではブロックの Proc を作って渡す `callProc` になる

## 決めたこと

- Lean（`lean/SpinelSem/SpecSupport.lean`）に補題を3つ足した（意味論・凍結した定理・既存の定理の主張は変えない）:
  - `topStep_of_blockSend`: レシーバと引数の `TopStep`・`TopArgs` と、値が決まった後の組み込みのメソッドの計算を fuel `F` の
    評価器で計算した等式（`blockDispatchO` の呼び出し先は、いつも fuel 切れを返す関数にする。組み込みのメソッドは呼び出し先を
    使わないので、`blockDispatchO_congr` の仮定が空になる）から、文の仕様を出す。深さ `k ≥ F` への広げ方は、証明済みの
    `denote_of_eval`（評価器と Lean のコードの一致）と `blockDispatchO_congr`・`blockO_congr`
  - `topStep_of_callProc`: `f(args, &pe)` は、メソッド表の `procArgName f`（`f&proc`）を、渡す Proc を1つ目の引数にして呼ぶ
    （`TopCall`）。Proc の `break`・`return` を受け止める `homeO` は `rfl`
  - `topStep_of_sendProc`: `obj.f(args, &pe)` は `C#f&proc` を、渡す Proc・レシーバ・引数の順で呼ぶ。呼ぶメソッドの名前は
    `∀ inv, procDispatchO inv v f vs pv st = inv g (...) st` を `fun _ => rfl` で示す
- `spinel-sem lean-steps` の `nestStep` に3つの形を足した。組み込みのメソッドへのブロックつきの呼び出しは、評価器で同じ結果に
  なる fuel を探し、結果の項を `(res := ...)` で明示した証明の項を出す（入れ子の中でも結果が決まるように）。Proc を含む状態では
  評価器の結果と比べられないので扱わない。`&` で渡した Proc の `break`・`return` が呼び出しの外へ出る途中の形
  （`brkProc`・`retProc`）も呼び出しの結果の項にした
- `bin/balas` は、`callProc`・`sendProc` の呼び出しを `Call<i>_<j>`（`TopCall m methods "f&proc" ...`）にし、
  `&` で Proc を渡してだけ呼ぶメソッドにはブロックなしの仕様のひな形を作らない
- `tests/balas_add/blocks.rb`（`pair(3).each { ... }`・`twice(10, &add)`・`twice(20) { ... }`・`Box.new(5).apply(&add)`）を
  `harness/balas_add_check.rb` に足し、埋めた例 `tests/balas_add/BalasBlocks.hand.lean` で Lean と `bin/balas specs` まで通す
- 手引き（`docs/balas-spec-guide.md`）に節を足した

34 対象で `--by-spec` の生成部分がすべて Lean を通ることを作業中に確かめた。手で書くトップレベルの文は 3 個から 0 個になった
（どの対象も、手で書くのはメソッド・呼び出しの仕様だけ）。

## 変えていないこと

- 意味論・凍結した定理・既存の定理の主張
- 既存の 34 対象の生成部分（`bin/balas specs` が検査）
- 信頼する基盤（docs/trust-boundary.md に、`topStep_of_blockSend` の fuel と結果の項も Lean が確かめることを追記）

## 今回しないこと

- ブロックの本体の中の呼び出しを呼び出しごとに分けること（本体は評価器が計算する。重いなら本体を `def` に分ける）
- Proc を含む状態での組み込みのメソッドへのブロックつきの呼び出し
- 途中の部分式が例外で止まる文、両モードで途中の状態が違うプログラムのモード別の文ごとの仕様
