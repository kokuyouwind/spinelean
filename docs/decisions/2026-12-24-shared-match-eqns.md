# match の等式を1回だけ作って使い回す

日付: 2026-12-24

[前の記録](2026-12-23-builtin-table-keys.md)の残りの案のうち、`match` の分解の補題（splitter）を作り直さないようにする変更。

## どこに時間がかかっていたか

`simp` や `split` は、`match` を開くときに、枝ごとの等式と場合分けの補題（splitter）を使う。Lean はこれを使うファイルごとに作り直す。
作ったものの名前がファイルごとの private になっていて、import した先からは見つからないため。

できあがった `.olean` から数えると、`Eval.lean` の 488 種類の `match` について、作り直しはのべ 3,514 回あった。1回の時間と掛けると CPU で
25〜30 分で、ほとんどが枝の多い `match` を持つ数個の関数だった。

| `match` のある関数 | 作っていたファイル | 1回の時間（ほかの計算と重なった状態） |
| --- | --- | --- |
| `arraySendO`・`arrFrozenO` | 102 | 9.7 秒 |
| `blockSendO` | 38 | 9.0 秒 |
| `evalSend` | 18 | 9.8 秒 |
| `nilConvO` | 6 | 12.5 秒 |

## 変えたこと

`EvalEqns.lean` で、枝の多い関数の `match` の等式を1度だけ作り（`make_match_eqns`）、ほかのファイルから使えるように記録する
（`share_match_eqns`）。仕組みは `MatchEqns.lean` にある。

使う側では、`namespace` コマンドを上書きして、記録された等式を「このファイルで作ったもの」として登録してから、元の `namespace` を実行する。
Lean は、いまのファイルの private な名前の splitter があれば作り直さない。どのファイルも `namespace SpinelSem...` で始まるので、
ファイルごとに書き足すものはない。評価器を開く証明のファイルは、`Eval.lean` でなく `EvalEqns.lean` を import する。

`Eval.lean` に置かないのは、実行だけの版 `spinel-sem-run` のため。`MatchEqns.lean` は Lean 本体のモジュールを import するので、
`Eval.lean` からたどれると起動のたびにその初期化が走る（[2026-12-23-cli-without-lean.md](2026-12-23-cli-without-lean.md)）。

登録するのは、カーネルの検査を通った定理への参照だけで、使う側の証明はこれまでどおりカーネルが確かめる。`axiom` や `native_decide` は
使っていない。

## 一緒に直した無駄

- **Lean 本体を丸ごと読み込まない。** `StrLitSimp.lean` の `import Lean` のせいで、そこから先のほぼ全部のファイルが、Lean 本体の全モジュールを
  読み込んでいた。1本につき CPU で約 0.5 秒、1,000 本ほどある。使うモジュールだけの import に変えた
- **証明のファイルを C にコンパイルしない。** `spinel-sem` が `import SpinelSem`（全部）をしていたので、`lake build` は、実行に使わない補題の
  ファイル 270 本も C にコンパイルしていた（ビルドのログの合計で約 10 分）。使うファイルだけの import に変えた

## 弱いところ

Lean の内部の形（`Match.registerMatchEqns` と、splitter の名前の付け方）に依存している。Lean の版を上げて動かなくなったら、
`MatchEqns.lean` と `EvalEqns.lean` を消し、`EvalEqns` の import を `Eval` に戻せばよい。遅くなるだけで、証明は変わらない。

## 効果

4 コアの環境で測った。import の整理（[2026-12-23-min-imports.md](2026-12-23-min-imports.md)）と一緒に入れた値で、分けては測っていない。

| | 前 | 後 |
| --- | --- | --- |
| 全体ビルドの時間 | 37 分（別のスレッドでの記録） | 33 分 |
| Lean の CPU 時間の合計 | 142 分 | 112 分 |
| 　うち `Specs/*.lean` 以外の補題（同じ 204 本） | 39 分 | 23 分 |
| 　うち `Specs/*.lean`（同じ 354 本） | 79 分 | 66 分 |
| C のコンパイル（ビルドのログの合計） | 約 10 分 | 約 3 分 |

補題のファイルでは `AseqLemmas` が 43 → 14 秒、`HeapLemmas` が 23 → 3 秒になった。代わりに、等式を作る `EvalEqns.lean` に CPU で 106 秒かかる。

ここから先は CPU の合計が効く。残りの 112 分は細かく散らばっていて、4 コアで 10 分（CPU で 40 分）には届かない。

## 見送った案

- 大きい `match` を小さい関数に分ける: 作る時間は減るが、`arraySendO` などを開いている 100 本ほどの証明を書き直すことになる
- ファイルごとに1行のコマンドを書く: 仕組みは見えやすいが、新しいファイルで書き忘れると、気づかないまま遅くなる
