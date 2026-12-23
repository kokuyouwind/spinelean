# 意味論の実行だけをする spinel-sem-run を分ける（2026-12-23）

`make check` は意味論の CLI を1万回近く起動する。1回の起動は約 60 ミリ秒の CPU 時間で、小さなプログラムではほとんどが起動の時間だった。
valgrind で命令数を見ると、8割が Lean 本体（パーサ・エラボレータ・整形）の初期化だった。`Lean` の下のモジュールを1つでも import すると、
Lean は実行ファイルの最初にそれを全部初期化する。

## 決めたこと

- `spinel-sem <cruby|spinel> [fuel]`（プログラムを動かすだけ）を、`Lean` の下のモジュールを間接にも import しない実行ファイル
  `spinel-sem-run` に分けた。中身は `spinel-sem` と同じ関数（`lean/SpinelDecode.lean` の `runMain`）。
- JSON の読み書きは `Lean.Data.Json` の代わりに `lean/SpinelJson.lean` を使う（`spinel-sem` も同じものを使う）。
- `spinel-sem` のほかの機能（`gen`・`lean-src`・`lean-steps` など）は、証明の補題や `RubyM` を import するので、分けずに残す。
- 片方だけが古いままにならないように、`spinel-sem` をビルドすると必ず `spinel-sem-run` もビルドする（lakefile の `needs`）。
- `harness/runners.rb` の `run_lean` は、`spinel-sem` の隣に `spinel-sem-run` があればそれを使い、なければ `spinel-sem` を使う
  （前の版のビルド済みの成果物を使う外のリポジトリのため）。

## 測った結果

| 40回の起動の平均（4コア） | 実時間 | CPU 時間 |
| --- | --- | --- |
| spinel-sem | 66 ミリ秒 | 58 ミリ秒 |
| spinel-sem-run | 16 ミリ秒 | 12 ミリ秒 |

`tests/programs` と、差分テストが作ったプログラムの計 2,601 本を両モードで動かし、変更前の `spinel-sem` と標準出力・標準エラー・終了ステータスが
すべて同じだった（5,202 回）。壊れた JSON 8 通りと、20万段の入れ子でも、終了ステータスは同じ 4 だった。

## 変えないこと

意味論の定義（`Eval.lean`）と定理は変えない。JSON の読み込みは前と同じく証明の外で、信頼する基盤のまま（`Lean.Data.Json` から自前のものに替わる）。
