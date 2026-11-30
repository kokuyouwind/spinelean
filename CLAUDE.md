# CLAUDE.md — spinel-proof

このリポジトリは、RubyKaigi 2027 の発表に向けて「Lean 4 で証明したモデル」と「Ruby / Spinel の実装」を
正しくつなぐことに取り組む実験リポジトリです。証明そのものより「証明と実装のつながり」を最重要視します。

> クラウドのプロジェクトスレッドはリポジトリ直下の CLAUDE.md（と `.claude/rules/`）しか読みません。
> サブディレクトリに CLAUDE.md を置かず、ルールはすべてここに書いてください。
> `.claude/settings.json` の hooks や permissions もクラウドスレッドでは効かないので、
> 機械的に守らせたいルールは `make check` と CI で強制します。

## 取り組み（優先順）

1. **本命: 証明付きコード生成**
   Lean 上に Spinel サブセットの意味論を定義し、Lean の小さな DSL から Ruby の AST を生成する。
   「生成コードを意味論で評価するとモデルと一致する」定理を証明し、意味論そのものは
   CRuby・Spinel バイナリとの差分テストで検証する（3者比較）。
2. **予備案: 意味論をオラクルにした Spinel の差分テスト**
   Spinel サブセットで型が付くランダムプログラムを生成し、CRuby / Spinel / Lean 意味論で実行して比較・縮小・分類する。
3. **サイド: TLA+ のトレース検証**
   Ruby（Spinel のスレッドを含む）の並行処理の実行トレースを TLC で TLA+ 仕様と照合する gem。

## ディレクトリ構成（作っていく予定）

```
.
├── CLAUDE.md
├── Makefile                 # make check = すべての検査
├── lean/                    # Lake パッケージ（Mathlib には依存しない）
│   ├── lean-toolchain       # 固定したバージョン。勝手に上げない
│   ├── SpinelSem/Syntax.lean    # Spinel サブセットの AST
│   ├── SpinelSem/Eval.lean      # fuel 付き big-step 評価器（#eval で実行可能に保つ）
│   ├── SpinelSem/DSL.lean       # モデル記述用の小さな DSL
│   ├── SpinelSem/Codegen.lean   # DSL → Ruby AST
│   ├── SpinelSem/Correct.lean   # 生成器の正しさの定理（主張を弱める変更は承認制。下記参照）
│   └── Checks.lean          # #print axioms を流す対象の定理一覧
├── harness/                 # Ruby: Prism → JSON、CRuby/Spinel/Lean の実行と比較、ファザー、縮小器
├── corpus/                  # 手書きのテストプログラム（Spinel のテスト由来のものは出典を明記）
├── tla/                     # TLA+ 仕様とトレース検証 gem
├── reports/                 # Spinel への報告候補（下書きのみ。自動で issue を立てない）
├── docs/decisions/          # 設計判断の記録（1判断1ファイル、日付入り）
├── docs/trust-boundary.md   # 何が「証明済み / テスト済み / 信頼の前提」かの一覧
└── scripts/check-proofs.sh  # sorry・axiom などの検査
```

## ツールの場所（クラウド環境の環境変数）

- `ELAN_HOME=/opt/elan` — `lean` / `lake` は `/usr/local/bin` から使える
- `CRUBY` — 差分テストの基準にする CRuby（例: `/opt/rubies/4.0.4/bin/ruby`）。システムの `ruby` とは別物
- `SPINEL` — 固定したリリースタグでビルドした Spinel（`/opt/spinel/bin/spinel`）。ランタイムとヘッダーも `/opt/spinel` 配下にある
- `TLA2TOOLS` — `tla2tools.jar` のパス（`java -cp "$TLA2TOOLS" tlc2.TLC ...`）

ツールが見つからない・動かないときは、代わりのもので済ませずに、何が足りないかを報告して止まること。
環境のセットアップスクリプトはスレッドからは変更できないので、修正案を提示して人間に依頼する。

## 完了の定義

- `make check` が通ること。最終メッセージに結果の要約行を貼る
- 定理を足したら `lean/Checks.lean` に `#print axioms` を追加する
- 信頼の前提が増えた・減ったら `docs/trust-boundary.md` を更新する

## 証明のルール（最重要・例外なし）

- `sorry`、`admit`、新しい `axiom` 宣言を main に入れない。`scripts/check-proofs.sh` で検査する
- `#print axioms` に出てよいのは `propext`、`Classical.choice`、`Quot.sound` だけ
- `native_decide` を使わない（コンパイラを信頼の前提に加えてしまうため）
- 意味論や生成器の定義に `@[implemented_by]`、`@[extern]`、`unsafe` を使わない
- **定理の主張を弱めて証明を通さない。** `Correct.lean` の主張を**弱める**変更（前提を増やす・強める、
  結論を減らす・弱める、モデルや範囲の定義を狭める、既存の主張を消す）は、PR 説明に「定理の主張の変更」節を作り、
  変更前後と理由を書いて人間の承認を待つ
- 主張の**一般化・強化**（弱めない変更。例: 既存の主張を系として導ける、より一般の主張を足す・置き換える）は承認不要。
  PR 説明の「定理の主張の変更」節で、変更前後と、既存の主張がどう導けるかを報告する
- 迷ったら「既存の主張がすべて新しい主張から（定義を開くだけで）導けるか」で判断し、導けなければ弱める変更として扱う
- 詰まったら、補題に分けて進捗を報告する。主張を変えて逃げない
- Mathlib などの依存を追加しない（追加したいときは理由を書いて承認を待つ）

## 意味論のルール

- まずは関数型のサブセットから始める: Integer、true/false、nil、ローカル変数、if/case、メソッド定義と再帰呼び出し
- ループ、破壊的変更、例外、ブロック、Struct/Array は、判断を `docs/decisions/` に記録してから段階的に足す
- Integer は意味論のパラメータにする:
  CRuby モード（多倍長）と Spinel モード（固定長、デフォルトではオーバーフローで例外）。
  「CRuby と Spinel で一致する」は値の範囲を前提条件として定理に明示する
- 評価器は実行可能に保つ。差分テストで CRuby / Spinel と突き合わせられることが意味論の正しさの根拠になる
- AST → Ruby ソースへの文字列化は証明の外。出力を Prism で再パースし、元の AST と一致するかを必ず検査する

## 差分テストのルール

- 比較するのは stdout、終了ステータス、例外クラス（メッセージは正規化してから）
- 不一致は自動で縮小し、「Spinel のバグ / 意図的な仕様差（README 記載）/ CRuby 固有の挙動 / 意味論の誤り」に分類する
- 生成したプログラムはこのリポジトリの作業ディレクトリ内でのみ実行する

## Spinel 本体（matz/spinel）との付き合い方

- Spinel のソースは変更しない。固定したコミットを使う
- **issue や PR を自動で立てない。** 報告候補は `reports/` に、CRuby では通り Spinel では失敗する最小の再現コードとして下書きする。
  提出は人間が判断する（重複をまとめ、少しずつ出す）
- Spinel 由来のテストを `corpus/` に取り込むときは出典（ファイルとコミット）を残す（MIT ライセンス）

## Git

- main から分岐し、スレッドごとに draft PR を1つ作る
- CI 設定、`lean-toolchain`、Spinel の固定コミットを変えるときは承認を待つ
- 識別子とコミットメッセージは英語、ドキュメントとコメントは日本語でもよい
