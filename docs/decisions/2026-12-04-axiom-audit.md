# 証明のルールの検査を、手で並べた定理から環境の全定数に広げる（2026-12-04）

段階79 のあとの「コードの検証とリファクタリング」のスレッドで、`scripts/check-proofs.sh` を読み直して見つけた穴をふさいだ。
定理の主張・意味論・信頼する基盤は変えていない（検査が強くなっただけ）。

## 穴

1. **`#print axioms` は手で並べた定理だけを見ていた。** `lean/Checks.lean` に並んでいるのは 1,993 件で、`lean/SpinelSem/` の
   定理はおよそ 2,985 件ある。並んでいない約 990 件は、並んでいる定理から使われていれば間接に確かめられるが、
   どこからも使われていない補題や、並べ忘れた定理は確かめていなかった
2. **文字の検査がすり抜けられた。** `axiom` は行頭のものだけを探していたので `private axiom`・`@[simp] axiom` を通した。
   コメント行を除く処理が `/-` で始まる行を丸ごと除いていたので、`/- 説明 -/ theorem foo : P := sorry` を通した
3. **`partial def`・`opaque` を見ていなかった。** 評価器に `partial` が混ざると、証明が見る定数は中身のない `opaque` になり、
   動かしている実装とずれる（`@[implemented_by]` を禁じているのと同じ理由）

どれも、いまの main に当てはまるものはなかった（下の検査が通る）。

## 決めたこと

`scripts/AxiomAudit.lean` を足し、`scripts/check-proofs.sh`（`make check` の `proofs`）から呼ぶ。
`lean/SpinelSem/` の全ファイルのモジュールを実行時に読み込み（`importModules`）、それらに属するすべての定数について次を確かめる。

1. 依存する公理が `propext`・`Classical.choice`・`Quot.sound` だけ（`sorry` は `sorryAx`、`native_decide` は
   `Lean.ofReduceBool`・`Lean.trustCompiler` として現れる）。Lean 4.36 の `#print axioms` は .olean に入っている計算済みの一覧を使うが、
   ここでは定数の型と値をたどり直して集める
2. `axiom` の宣言がない
3. `@[implemented_by]`・`@[extern]`・`unsafe` の定数がない。例外は、コンパイラが帰納型ごとに作る `T.ctorIdx` の実装
   `T.ctorIdx._impl` だけ
4. `opaque` の定数（`partial def` を含む）が、証明の外の表示用のものだけ: モジュール `SpinelSem.Print`（Ruby のソースへの文字列化）、
   `deriving Repr` のインスタンス（名前の部分が `instRepr` で始まる）、simp の集合の宣言 `SpinelSem.SimpAttr`

ビルドしていないファイルがあると、その .olean がなくて読み込みに失敗するので、`lean/SpinelSem.lean` から import し忘れた
ファイルもここで見つかる。

文字の検査も直した: `axiom` は修飾子（`private`・`protected`・`noncomputable`・`@[...]` など）が前にあっても探し、
コメント行として除くのは `--` で始まる行と、`/-` で始まってその行でコメントが終わらないか行末で終わる行だけにした。
文字の検査は「書いた場所を早く知らせる」ためのもので、決め手は 1〜4 の環境の検査。

`lean/Checks.lean` と `#print axioms` の検査は残した。CLAUDE.md の「定理を足したら `lean/Checks.lean` に `#print axioms` を追加する」と
`bin/balas specs`（対象ごとの定理が並んでいることの検査）がこれに依っている。全数検査があれば手で並べる一覧は要らなくなるが、
運用の決まりの変更になるので、このスレッドでは変えていない（ユーザーの判断）。

## 確かめたこと

- 直す前の main: `axiom-audit: ok (271 modules, 19840 constants, axioms: propext, Classical.choice, Quot.sound)`（約 7 秒）。
  同じスレッドで使っていない定義 5 つと補題 1 つを消したあとは 19829 constants
- わざと違反させたモジュール（作業用。リポジトリには入れていない）で、`private axiom`・`sorry`・`native_decide`・
  `@[implemented_by]`・`partial def`・`unsafe def` がそれぞれ見つかること

## 信頼する基盤

増えていない。検査の道具（`scripts/AxiomAudit.lean`）は Lean の `Environment` の API（`importModules`・`ConstantInfo`・
`Compiler.getImplementedBy?`・`isExtern`）を信頼している。これが間違っても定理が偽になるわけではなく、違反を見逃しうるだけ。
