# CLAUDE.md — spinel-proof

このリポジトリは、RubyKaigi 2027 の発表に向けて「Lean 4 で証明したモデル」と「Ruby / Spinel の実装」を
正しくつなぐことに取り組む実験リポジトリです。証明そのものより「証明と実装のつながり」を最重要視します。

> クラウドのプロジェクトスレッドはリポジトリ直下の CLAUDE.md（と `.claude/rules/`）しか読みません。
> サブディレクトリに CLAUDE.md を置かず、ルールはすべてここに書いてください。
> `.claude/settings.json` の hooks や permissions もクラウドスレッドでは効かないので、
> 機械的に守らせたいルールは `make check` と CI で強制します。

## 取り組み（優先順）

1. **本命: BalasRuby — Ruby で書いて Lean で証明する**（2026-11-30 に方向を変更。docs/decisions/2026-11-30-ruby-lift.md）
   人が書くのは **BalasRuby**（CRuby と Spinel の両方で動く Ruby のサブセット。名前は赤いスピネルの古名から）の Ruby のコード。
   Prism で読んだ AST を Lean の意味論の AST にし、内部の中間表現（今は `GenFn`）に **持ち上げ**、
   「この Ruby のコードを意味論で評価するとモデルどおり」の定理を出す。仕様の証明（例: `fibSpec`）は Lean で書く。
   持ち上げの正しさは「持ち上げた結果を生成し直すと元の AST とちょうど一致する」ことで示し、
   その先は検証済みコード生成の定理（`gen_codegen_correct` など）を再利用する。
   段階1（2026-11-30、docs/decisions/2026-11-30-rubym.md）からは、Ruby の AST を読める Lean のコード（`RubyM`、do 記法）に翻訳し、
   「評価器の結果 = その Lean のコードの結果」の一般の定理（`DenoteCorrect`）を使う。仕様はその Lean のコードについて証明する。
   意味論そのものは CRuby・Spinel バイナリとの差分テスト（CRuby・Spinel・意味論の差分テスト）で検証する。
   DSL（`GenFn` など）は人が書く言語ではなく、内部の中間表現として扱う。
2. **予備案: 意味論をオラクルにした Spinel のランダム差分テスト**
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
│   ├── SpinelSem/Correct.lean   # コード生成器と持ち上げの正しさの定理（主張は凍結。下記参照）
│   ├── SpinelSem/Lift.lean      # Ruby の AST → GenFn の持ち上げ（LiftProof.lean に正しさの証明）
│   ├── SpinelSem/FromRuby/      # tests/programs/*.rb の AST（harness/ruby_to_lean.rb の生成物。手で編集しない）
│   ├── SpinelSem/RubyExamples.lean  # 段階0: 持ち上げ経由の fib.rb、gcd.rb の定理（凍結済み）
│   ├── SpinelSem/RubyM.lean     # 段階1: Ruby の AST → 読める Lean のコード（RubyM）の翻訳 denote
│   ├── SpinelSem/DenoteProof.lean   # 評価器と翻訳の一致（denote_correct / runDenote_correct）
│   ├── SpinelSem/RubyMLemmas.lean   # 仕様を証明するための補題（while の不変条件など）
│   ├── SpinelSem/BalasExamples.lean # 段階1: Ruby で書いたプログラムの定理（fib・gcd・prime・collatz・even_odd）
│   ├── SpinelSem/SimpAttr.lean  # 仕様の証明でよく使う simp の集合 `rubym` の宣言
│   ├── SpinelSem/StringLemmas.lean  # 段階2: String を使う仕様の証明の補題
│   ├── SpinelSem/StringExamples.lean # 段階2: String を使うプログラムの定理（fizzbuzz・digits_str・palindrome）
│   ├── SpinelSem/ObjectLemmas.lean  # 段階3: 値オブジェクトを使う仕様の証明の補題
│   ├── SpinelSem/ObjectExamples.lean # 段階3: 値オブジェクトを使うプログラムの定理（分数・連結リスト）
│   ├── SpinelSem/HeapLemmas.lean    # 段階4: ヒープ・配列・ブロックを使う仕様の証明の補題
│   ├── SpinelSem/HeapExamples.lean  # 段階4: ヒープ・配列・ブロックを使うプログラムの定理（二分探索・挿入ソート・スタック）
│   ├── SpinelSem/YieldLemmas.lean   # 段階5: yield とブロックを渡すメソッドの仕様の証明の補題
│   ├── SpinelSem/YieldExamples.lean # 段階5: yield を使うプログラムの定理（自作の each・inject を持つ Bag）
│   ├── SpinelSem/FloatOps.lean      # 段階6: Float（Float.Model）の操作（Integer との正確な比較・to_i・to_s など）
│   ├── SpinelSem/FloatLemmas.lean   # 段階6: Float を使う仕様の証明の補題
│   ├── SpinelSem/FloatExamples.lean # 段階6: Float を使うプログラムの定理（ニュートン法の平方根・平均と分散）
│   ├── SpinelSem/BlockCtlLemmas.lean  # 段階7: block_given?・next・break の仕様の証明の補題
│   ├── SpinelSem/BlockCtlExamples.lean # 段階7: break で早期終了する探索・block_given? で分岐するメソッドの定理
│   ├── SpinelSem/ProcLemmas.lean    # 段階8: Proc（とらえた変数・call・&blk）の仕様の証明の補題
│   ├── SpinelSem/ProcExamples.lean  # 段階8: クロージャがカウンタを共有する例・&blk で Proc を受け取るメソッドの定理
│   ├── SpinelSem/FloatModLemmas.lean  # 段階9: Float の % と round(n) の仕様の証明の補題
│   ├── SpinelSem/FloatModExamples.lean # 段階9: % と round(n) を使うプログラムの定理（角度の正規化・n 桁表示）
│   ├── SpinelSem/LogicLemmas.lean   # 段階10: &&・||・!・case/when の仕様の証明の補題
│   ├── SpinelSem/LogicExamples.lean # 段階10: &&・||・!・case/when・+= を使うプログラムの定理（暦の計算・母音の数）
│   ├── SpinelSem/RangeLemmas.lean   # 段階11: Range・範囲のパターン・until の仕様の証明の補題
│   ├── SpinelSem/RangeExamples.lean # 段階11: Range・範囲の case・until・修飾子を使うプログラムの定理（成績・範囲の和・桁数）
│   ├── SpinelSem/ReturnLemmas.lean  # 段階12: メソッドからの return の仕様の証明の補題
│   ├── SpinelSem/ReturnExamples.lean # 段階12: return を使うプログラムの定理（符号・整数の平方根・最初の倍数）
│   ├── SpinelSem/FloorCeilLemmas.lean  # 段階13: Float の floor(n)・ceil(n) の仕様の証明の補題
│   ├── SpinelSem/FloorCeilExamples.lean # 段階13: floor(n)・ceil(n) を使うプログラムの定理（切り捨て・切り上げ・区間・金額）
│   ├── SpinelSem/BlockReturnLemmas.lean  # 段階14: ブロックの中の return・proc の break・Integer の桁数つきの丸めの補題
│   ├── SpinelSem/BlockReturnExamples.lean # 段階14: ブロックの return で戻る探索・&blk のブロックの break・100 単位の丸めの定理
│   ├── SpinelSem/DoWhileLemmas.lean  # 段階15: begin ... end while / until の仕様の証明の補題（本体の直前に置く不変条件）
│   ├── SpinelSem/DoWhileExamples.lean # 段階15: begin ... end while / until を使うプログラムの定理（桁数・popcount）
│   ├── SpinelSem/Round15Examples.lean # 段階15: 15 桁以上の Float#round(n)（CRuby の有理数の経路）の定理
│   ├── SpinelSem/ProcReturnLemmas.lean  # 段階16: proc の return の行き先（呼び出しの印）の仕様の証明の補題
│   ├── SpinelSem/ProcReturnExamples.lean # 段階16: proc の return で作ったメソッドから戻るプログラムの定理（checked_sum・first_square_at_least）
│   ├── SpinelSem/HashLemmas.lean    # 段階17: Hash（Integer・String のキー）を使う仕様の証明の補題（each の不変条件など）
│   ├── SpinelSem/HashExamples.lean  # 段階17: Hash を使うプログラムの定理（tally・total・count_of）
│   ├── SpinelSem/EnumLemmas.lean    # 段階18: map・select・reject・sum の仕様の証明の補題（状態を変えないブロック）
│   ├── SpinelSem/EnumExamples.lean  # 段階18: map・select・reject・sum を使うプログラムの定理（二乗の和・絞り込み・Hash の合計・(1..n).sum）
│   ├── SpinelSem/FoldLemmas.lean    # 段階19: count・min・max・sort・inject の仕様の証明の補題（挿入ソートの性質・inject の畳み込み）
│   ├── SpinelSem/FoldExamples.lean  # 段階19: count・min・max・sort・inject を使うプログラムの定理（数える・差・中央値・階乗・inject の最大値）
│   ├── SpinelSem/IndexLemmas.lean   # 段階20: each_with_index の仕様の証明の補題（添字つきの不変条件・途中で止まる形・添字つきの和）
│   ├── SpinelSem/IndexExamples.lean # 段階20: each_with_index・Hash の puts・Float の sum を使うプログラムの定理（偶数位置の和・重みつきの和・最初の添字）
│   ├── SpinelSem/ShowLemmas.lean    # 段階21: 配列と入れ子のコレクションの表示（to_s・inspect・puts）の仕様の証明の補題
│   ├── SpinelSem/ShowExamples.lean  # 段階21: 配列を表示するプログラムの定理（整数の配列と行の配列の to_s・puts）
│   ├── SpinelSem/SpecSupport.lean   # 段階22: bin/balas が作る全体の出力の定理の補題（program_output_of_run）
│   ├── SpinelSem/Specs/         # 段階22: bin/balas add が作る Ruby ファイルごとの定理（仕様は書き足してよい）
│   ├── SpinelSem/NoWhile.lean   # DSL から生成したプログラムは while を含まない
│   └── Checks.lean          # #print axioms を流す対象の定理一覧
├── bin/balas                # BalasRuby のコマンド（check・run・lean・add・spec。docs/decisions/2026-12-01-balas-cli.md）
├── harness/                 # Ruby: Prism → JSON、CRuby/Spinel/Lean の実行と比較、ランダム差分テスト（縮小を含む）
│   └── targets.txt          # 定理の対象にする Ruby ファイルとモジュール名（bin/balas add が足す）
├── tests/programs/          # 手書きのテストプログラム（Spinel のテスト由来のものは出典を明記）
├── tla/                     # TLA+ 仕様とトレース検証 gem
├── reports/                 # Spinel への報告候補（下書きのみ。自動で issue を立てない）
├── docs/decisions/          # 設計判断の記録（1判断1ファイル、日付入り）
├── docs/trust-boundary.md   # 何が「証明済み / テスト済み / 信頼する基盤」かの一覧
└── scripts/check-proofs.sh  # sorry・axiom などの検査
```

## 用語（2026-11-30 に黒曜さんが承認。詳細は docs/decisions/2026-11-30-terminology.md）

- **BalasRuby**: 人が書いて証明の対象にする Ruby のサブセット（2026-11-30 黒曜さんが命名。MicroSpinel / microSpinel とは呼ばない）
- **持ち上げ**: Ruby の AST から内部の中間表現（`GenFn`）を取り出すこと（`liftMethod` / `liftProgram`）
- **検証済みコード生成**: コード生成器の正しさを一度証明したもの（出力ごとに証明をつける方式ではない）
- **モデル（仕様）**: DSL で書いた Lean の関数だけを指す。Lean 上の Spinel サブセットの定義は **意味論** と呼ぶ
- **意味論の対象外**: 意味論が挙動を定めないもの（Lean の識別子 `outOfModel` はそのまま）
- **コード生成器**（Codegen: DSL → Ruby AST）と **プログラム生成器**（`harness/fuzz_gen.rb`）を区別する
- **CRuby・Spinel・意味論の差分テスト**: 比べる対象の数（3者・4者など）は書かない
- **テストプログラム集**（`tests/programs/`）、**ランダム差分テスト**（`harness/fuzz.rb`）、**テストケース縮小**（fuzz.rb の機能）
- **信頼する基盤**（TCB）と、定理の **前提条件**（`InRange` など）を区別する
- **整形式**（WF）、**分類キー**（分類名と例外クラスの組）、**保証レベル表**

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
- 信頼する基盤が増えた・減ったら `docs/trust-boundary.md` を更新する

## 証明のルール（最重要・例外なし）

- `sorry`、`admit`、新しい `axiom` 宣言を main に入れない。`scripts/check-proofs.sh` で検査する
- `#print axioms` に出てよいのは `propext`、`Classical.choice`、`Quot.sound` だけ
- `native_decide` を使わない（コンパイラを信頼する基盤に加えてしまうため）
- 意味論やコード生成器の定義に `@[implemented_by]`、`@[extern]`、`unsafe` を使わない
- **定理の主張を弱めて証明を通さない。** `Correct.lean` の主要定理の主張は凍結扱い。
  - 弱める変更（前提を足す、結論を緩める、対象を狭める）は、PR 説明に「定理の主張の変更」節を作り、
    変更前後と理由を書いて人間の承認を待つ
  - 一般化・強化（既存の主張を系として含む主張を足す、結論を強める）は、既存の主張を消さずに系として残し、
    同じ節に変更前後と「既存の主張が系として従う」ことを書いて報告する。承認を待たなくてよい
  - 弱めか強めか判断に迷うときは、弱める変更として扱う（2026-11-30 に黒曜さんが承認した運用）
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
- Ruby ソース → 意味論の AST（Prism・`harness/ast.rb`・`spinel-sem lean-src`）は証明の外で、信頼する基盤。
  定理の対象にする Ruby ファイルは `bin/balas add FILE.rb Module` で `harness/targets.txt` に足し、生成物 `lean/SpinelSem/FromRuby/*.lean` をコミットする。
  `make check`（`ruby-lean`）が生成物と Ruby ファイルの一致を検査する。Ruby ファイルを変えたら `make ruby-lean-update`
- 持ち上げは推測で近い形に直さない（例: `a > b` を `b < a` に読み替えると評価順が変わる）。中間表現にない形は `none` にする

## 差分テストのルール

- 比較するのは stdout、終了ステータス、例外クラス（メッセージは正規化してから）
- 不一致は自動で縮小し、「Spinel のバグ / 意図的な仕様差（README 記載）/ CRuby 固有の挙動 / 意味論の誤り」に分類する
- 生成したプログラムはこのリポジトリの作業ディレクトリ内でのみ実行する

## Spinel 本体（matz/spinel）との付き合い方

- Spinel のソースは変更しない。固定したコミットを使う
- **issue や PR を自動で立てない。** 報告候補は `reports/` に、CRuby では通り Spinel では失敗する最小の再現コードとして下書きする。
  提出は人間が判断する（重複をまとめ、少しずつ出す）
- Spinel 由来のテストを `tests/programs/` に取り込むときは出典（ファイルとコミット）を残す（MIT ライセンス）

## Git

- main から分岐し、スレッドごとに draft PR を1つ作る
- CI 設定、`lean-toolchain`、Spinel の固定コミットを変えるときは承認を待つ
- 識別子とコミットメッセージは英語、ドキュメントとコメントは日本語でもよい
