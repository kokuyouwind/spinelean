# spinelean への貢献

[English](CONTRIBUTING.md) | 日本語

spinelean に興味を持ってくれてありがとう。このページは、作業コピーの準備、プルリクエストに要るもの、証明を信頼できるものに保つための決まりをまとめたものです。

spinelean は実験段階のツールです。対応する Ruby の範囲、Lean の定義、CLI はよく変わり、互換性のない変更も予告なく入ります。

## 貢献のしかた

- **意味論のずれを報告する。** `bin/spinelean run FILE.rb` で、Lean の意味論が CRuby や Spinel と違う結果を出したら、issue のテンプレート「Semantics mismatch」で知らせてください。
- **Spinel との差を報告する。** CRuby では動くのに Spinel では失敗する・出力が違うプログラムは、テンプレート「Spinel difference」を使ってください。Spinel のバグそのものは upstream の [matz/spinel](https://github.com/matz/spinel) に報告するもので、ここの issue は spinelean での扱いを追うためのものです。
- **テストプログラムや証明を足す。** `tests/programs/` の小さな Ruby プログラムや、`lean/SpinelSem/Specs/` の新しい仕様を歓迎します。
- **文書を直す。** `docs/` の多くは日本語だけです。トップレベルの手引きには英語版（`.en.md`）があります。

## 作業コピーの準備

必要なもの:

- [elan](https://github.com/leanprover/elan) で入れる Lean 4。版は [`lean/lean-toolchain`](lean/lean-toolchain) で固定しています。Mathlib には依存しません。
- CRuby 4.0.4（spinelean が Ruby を読むのに使う Prism が同梱されている）。
- [Spinel](https://github.com/matz/spinel) のコミット `3e1072e301`（`spinel --version` は `2026.11.29+11034`）をビルドしたもの。

```sh
export CRUBY=/path/to/ruby      # CRuby 4.0.4
export SPINEL=/path/to/spinel   # Spinel 3e1072e301
cd lean && lake build && cd ..  # 最初のビルドは時間がかかる
make check-pr                   # 最後に "make check-pr: all ok" が出ること
```

プルリクエストの前に、手元で `make check-pr` を流してください。`make check` のうち、いつも要る検査と、変えたファイルに当たる検査を流します。`make check` 全体は `main` で定期的に流します。GitHub Actions のワークフローは、フォークからのプルリクエストと `main` で、`make check` の一部を流します。

## プルリクエストの出しかた

1. `main` から分岐する。1つのプルリクエストには1つの話題。
2. `make check-pr` を流す。最後が `make check-pr: all ok` になること。その行をプルリクエストの説明に貼る。このリポジトリのブランチでは、最後のコミットのあとに代わりに `make local-ci` を流す。`make check-pr` を流して結果を記録するコミットを足すもので、マージにはこの記録が要る。
3. 変更の記録を `docs/trust-boundary/changes/` に1ファイルで書く。`docs/decisions/` に決定の記録があればそれと同じ名前、なければ日付と短い英語の名前にする。節は [`docs/trust-boundary/changes/README.md`](docs/trust-boundary/changes/README.md) を見る。
4. 意味論が扱うクラス・メソッド・文法を変えたら、`make coverage-features` で `docs/coverage/features.md` を作り直す。
5. プルリクエストのテンプレートを埋める。定理の主張を変えたかどうかを必ず書く。

識別子とコミットメッセージは英語。文書とコメントは英語でも日本語でもよい。

## 証明の決まり

例外はありません。ほとんどは `make check` が確かめます。

- `sorry`、`admit`、新しい `axiom` 宣言を入れない。
- 定理が依存してよい公理は `propext`、`Classical.choice`、`Quot.sound` だけ。
- `native_decide` を使わない（コンパイラを信頼する基盤に加えてしまうため）。
- 意味論やコード生成器の定義に `@[implemented_by]`、`@[extern]`、`unsafe` を使わない。
- 定理の主張を弱めて証明を通さない。`lean/SpinelSem/Correct.lean` の主要定理の主張は凍結しています。
  - **弱める**変更（前提を足す、結論を緩める、対象を狭める）は、プルリクエストに「定理の主張の変更」の節を作り、変更前後と理由を書いてレビューを待つ。
  - **一般化・強化**は、既存の主張を系として残し、同じ節に書く。
  - どちらか迷うときは、弱める変更として扱う。
- 詰まったら補題に分けて進み具合を報告する。主張を変えて逃げない。
- Mathlib などの依存を足さない。

## 意味論の決まり

- 評価器は実行できるように保つ。差分テストで CRuby・Spinel と一致することが、意味論が正しいことの根拠になる。
- Integer は意味論のパラメータ。CRuby モード（多倍長）と Spinel モード（64 ビット、あふれると例外）。「CRuby と Spinel で一致する」定理は値の範囲を前提条件に書く。
- AST から Ruby のソースへの文字列化は証明の外。出力は必ず Prism で読み直し、元の AST と比べる。
- Ruby を意味論の AST に読む部分（Prism・`harness/ast.rb`・`spinel-sem lean-src`）は信頼する基盤。定理の対象にする Ruby ファイルは `bin/spinelean add FILE.rb Module` で登録し、生成物 `lean/SpinelSem/FromRuby/*.lean` をコミットする。その Ruby ファイルを変えたら `make ruby-lean-update` と `bin/spinelean specs --update` を流す。
- 持ち上げは近い形に読み替えない（例: `a > b` を `b < a` に読むと評価順が変わる）。中間表現にない形は `none` にする。
- 意味論が挙動を定めないものは、近似せずに意味論の対象外として止まって知らせる。

## 差分テストの決まり

- 比べるのは stdout、終了ステータス、例外クラス（メッセージは正規化してから）。
- 不一致は縮小し、「Spinel のバグ / Spinel の README にある意図的な仕様差 / CRuby 固有の挙動 / 意味論の誤り」に分類する。
- 生成したプログラムは作業コピーの中でだけ実行する。

## ぶつかりにくくする配置の決まり

並行する変更がよくあるので、次を `make check`（`layout-check`）が確かめます。

- 変更の記録は共有のファイルの末尾に足さず、新しいファイルに書く。`docs/trust-boundary/` の閉じた記録（`lemmas.md`・`statement-history.md`・`semantics.md`・`ast-history.md`・`source-rewrite.md`）は変えない。
- 一覧（`lean/SpinelSem.lean` の import、`harness/targets.txt`、`Makefile` の検査の組、`harness/source_rewrite.rb` の `require_relative`）は末尾ではなく名前の順の位置に入れる。
- 利用者に見える変更は、`CHANGELOG.md` ではなく [`changelog.d/`](changelog.d/README.md) の新しいファイルに英語で書く。
- `docs/coverage/spinel.md` と `docs/coverage/bootstrap.md` は、ほかの変更と一緒にコミットしない。新しい件数はプルリクエストの説明に書く。2つの表は、`main` の上で、それだけのプルリクエストで数え直す。
- `Makefile` の `.PHONY` は1行に1つ、`check-diff`・`check-static`・`check-multi` の前提も1行に1つ。
- `lean/SpinelSem/*.lean` には、役割を書いた `/-! # 見出し -/` をつける。
- 読み手が開けないページ（非公開の claude.ai のページなど）へのリンクを書かない。

## 先に相談してほしい変更

次を変える前に issue を立ててください。

- 固定した Lean の版（`lean/lean-toolchain`）
- 固定した Spinel の版
- CI の設定（`.github/workflows/`）
- 新しい依存

## Spinel のバグ

spinelean は Spinel のソースを変えず、固定したリリースでテストします。
Spinel のバグは、CRuby では動き Spinel では失敗する最小のプログラムを添えて、[matz/spinel](https://github.com/matz/spinel) に各自で報告してください。
このリポジトリのツールが Spinel に issue やプルリクエストを自動で立てることはありません。
Spinel のテストを `tests/programs/` に取り込むときは、出典のファイルとコミットを書いてください（Spinel は MIT ライセンス）。

## ライセンス

貢献したものは [MIT License](LICENSE) で公開されることに同意したものとします。
