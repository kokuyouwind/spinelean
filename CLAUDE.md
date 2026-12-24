# CLAUDE.md — spinelean

このリポジトリは **spinelean**（Spinel の非公式ツール）です。Spinel で書ける Ruby のコードをできるかぎり拾い、そのコードについての証明を Lean 4 で書けるようにします
（2026-12-05 に名前を spinel-proof から変え、目的を広げた。docs/decisions/2026-12-05-oss-name-purpose.md）。
証明そのものより「証明と実装のつながり」を最重要視します。Lean の意味論が Ruby のコードの挙動を正しく写していることは、
CRuby・Spinel・意味論の差分テストで支えます。

> このファイルは、このリポジトリで作業する AI エージェント（Claude Code など）向けの決まりです。人向けの要約は
> [CONTRIBUTING.md](CONTRIBUTING.md)（英語）と [CONTRIBUTING.ja.md](CONTRIBUTING.ja.md) にあります。
> サブディレクトリに CLAUDE.md を置かず、ルールはすべてここに書いてください。
> 機械的に守らせたいルールは、文章を足すより `make check` と CI（`.github/workflows/check.yml`）で強制します。

## 取り組み（優先順）

1. **本命: Ruby で書いて Lean で証明する**（2026-11-30 に方向を変更。docs/decisions/2026-11-30-ruby-lift.md）
   人が書くのは **spinelean の Ruby**（CRuby と Spinel の両方で動く Ruby のサブセット。旧名 BalasRuby）の Ruby のコード。
   サブセットは決まった言語ではなく、Spinel で書ける Ruby に向けて広げていく対応範囲として扱う。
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

## ディレクトリ構成（作っていく予定）

```
.
├── CLAUDE.md
├── CONTRIBUTING.md          # 人向けの貢献の手引き（英語。日本語は CONTRIBUTING.ja.md）
├── .github/                 # CI（workflows/check.yml: Lean のビルドと速い検査、tests/programs の差分テスト（main とフォークからの PR で動く）。workflows/local-ci.yml: PR に make local-ci の記録があるか。workflows/pages.yml: GitHub Pages。workflows/release-build.yml: タグの push で Release にビルド済みの意味論を置き、そろったら gem を RubyGems に公開する）と issue・PR のテンプレート
├── Makefile                 # make check = すべての検査
├── lean/                    # Lake パッケージ（Mathlib には依存しない）
│   ├── lean-toolchain       # 固定したバージョン。勝手に上げない
│   ├── SpinelSem/Syntax.lean    # Spinel サブセットの AST
│   ├── SpinelSem/Eval.lean      # fuel 付き big-step 評価器（#eval で実行可能に保つ）
│   ├── SpinelSem/EvalEqns.lean  # 評価器の match の等式を1度だけ作って使い回す（MatchEqns.lean の仕組みを使う）。評価器を開く証明は Eval でなくこれを import する
│   ├── SpinelSem/DSL.lean       # モデル記述用の小さな DSL
│   ├── SpinelSem/Codegen.lean   # DSL → Ruby AST
│   ├── SpinelSem/Correct.lean   # コード生成器と持ち上げの正しさの定理（主張は凍結。下記参照）
│   ├── SpinelSem/Lift.lean      # Ruby の AST → GenFn の持ち上げ（LiftProof.lean に正しさの証明）
│   ├── SpinelSem/FromRuby/      # tests/programs/*.rb の AST（harness/ruby_to_lean.rb の生成物。手で編集しない）
│   ├── SpinelSem/RubyExamples.lean  # 段階0: 持ち上げ経由の fib.rb、gcd.rb の定理（凍結済み）
│   ├── SpinelSem/RubyM.lean     # 段階1: Ruby の AST → 読める Lean のコード（RubyM）の翻訳 denote
│   ├── SpinelSem/DenoteProof.lean   # 評価器と翻訳の一致（denote_correct / runDenote_correct）
│   ├── SpinelSem/RubyMLemmas.lean   # 仕様を証明するための補題（while の不変条件など）
│   ├── SpinelSem/SimpAttr.lean  # simp の集合の宣言（仕様の証明でよく使う `rubym` と、生成物の等式 `Code.«m_eq»` が翻訳を開くのに使う `denote_unfold`）
│   ├── SpinelSem/*Lemmas.lean ほか  # 段階ごとの補題と定義。役割は各ファイル先頭の `/-! # 見出し -/` に書く
│   │                            #   （一覧は `ruby scripts/layout_check.rb --modules`。ここに1ファイル1行で足さない）
│   ├── SpinelSem/YieldProtocol.lean     # 値を順にブロックに渡す呼び出しの約束ごと（述語 ChunkYields・ChunkYieldsW・PackStopsW・ChunkStopsW・例外で抜けてよい ChunkStopsE（段階113）・ChunkErrW・ChunkErrStopsW・自分では終わらない PackUntilW と、述語どうしの関係、受け渡しの段 *_fwd・*_layer。docs/decisions/2026-12-04-yield-protocol.md）
│   ├── SpinelSem/SpecSupport.lean   # 段階22: bin/spinelean が作る全体の出力の定理の補題（program_output_of_run。段階28・30 で文ごとの仕様 TopStep・TopCall・TopCallBlock、段階31 で入れ子の呼び出しの TopArgs・topStep_of_*）
│   ├── SpinelSem/Specs/         # Ruby のファイルごとの定理（harness/targets.txt の全対象。段階25 で既存の *Examples.lean を移した）
│   │                            #   見出し「メソッドの仕様」より上は bin/spinelean が作る生成部分（全体の出力の定理）、下は手で書き足す仕様
│   ├── SpinelSem/NoWhile.lean   # DSL から生成したプログラムは while を含まない
│   ├── SpinelRun.lean       # 意味論を CLI として動かす（spinel-sem。bin/spinelean と harness から呼ぶ。証明の外）
│   └── SpinelRunOnly.lean   # 実行だけの速い版（spinel-sem-run。差分テストが使う。SpinelDecode.lean・SpinelJson.lean を spinel-sem と共有する）
├── bin/spinelean                # spinelean のコマンド（check・run・lean・add・spec・specs。docs/decisions/2026-12-01-balas-cli.md）。spinelean.txt があるディレクトリでは外のリポジトリ用（init・gen・audit・verify。docs/decisions/2026-12-14-external-project.md）
├── harness/                 # Ruby: Prism → JSON、CRuby/Spinel/Lean の実行と比較、ランダム差分テスト（縮小を含む）
│   ├── int_base_check.rb    # 実証「to_s と to_i の往復」の差分テスト（CRuby・Spinel・意味論と、組み込みの to_s(base)・to_i(base)）
│   ├── int_times_check.rb   # 実証「Integer#times の裏づけ」の差分テスト（int_times と組み込みの times）
│   ├── date_jd_check.rb     # 実証「暦の往復」の差分テスト（CRuby・Spinel・意味論と、CRuby の date ライブラリ）
│   ├── float_step_check.rb  # 段階47: Float の step のランダムな差分テスト（CRuby・Spinel・意味論）
│   ├── arith_seq_check.rb   # 段階81: ブロックなしの step（ArithmeticSequence）のランダムな差分テスト（CRuby・Spinel・意味論）
│   ├── argv_check.rb        # ランダムな引数を渡して起動したときの ARGV の差分テスト（CRuby・Spinel・意味論）
│   ├── input_check.rb       # ランダムな標準入力と環境変数で起動したときの差分テスト（CRuby・Spinel・意味論。make check の input-check）
│   ├── program_input.rb     # 起動するときの入力（引数・標準入力・環境変数）と、テストの先頭の `# argv:`・`# input:` の行の読み方
│   ├── exc_cause_check.rb   # `$!`・cause・引数のない raise の読み替えのランダムな差分テスト（CRuby・Spinel・意味論）
│   ├── freeze_check.rb      # freeze・frozen? のランダムな差分テスト（CRuby・Spinel・意味論。make check の freeze-check）
│   ├── instance_exec_check.rb # instance_exec・Method の値・中身のわからない Proc を `&` で渡す形のランダムな差分テスト（CRuby・Spinel・意味論。make check の instance-exec-check）
│   ├── set_hash_check.rb    # 同一性で比べる Set・Set の freeze・Hash をキーにする Hash のランダムな差分テスト（make check の set-hash-check）
│   ├── value_key_check.rb   # hash・eql?・== を定義したクラスと Struct・Data のオブジェクトを、キーや要素にしたランダムな差分テスト（make check の value-key-check）
│   ├── byte_str_check.rb    # バイト列の String（正しくない UTF-8 のリテラル・ASCII-8BIT）のメソッドのランダムな差分テスト（make check の byte-str-check）
│   ├── project_check.rb     # 外のリポジトリで使うときの bin/spinelean（init・add・gen・verify）を、build/project-check/ の使い捨てのプロジェクトで確かめる（make check の project-check）
│   ├── upstream_check.rb    # Spinel の upstream（master）をビルドし、報告候補の下書き（SPINEL_BUG_REPORTS）と tests/programs が直ったか・壊れたかを固定版と比べる（make upstream-check。make check には入れない。固定版は変えない）
│   ├── format_check.rb      # 段階49: format・String#%・print のランダムな差分テスト（CRuby・Spinel・意味論）
│   ├── feature_coverage.rb  # 文法要素・組み込みクラスのメソッドごとに、意味論が CRuby と同じ結果を出すかを数える（make coverage-features。make check には入れない。結果は docs/coverage/features.md）
│   ├── coverage_artifact.rb # docs/coverage/ の Markdown から対応状況の JSON を build/coverage-artifact/ に作る（make coverage-artifact。メンテナー用）
│   ├── coverage_md.rb       # docs/coverage/ の Markdown を項目の並びに読み直す（coverage_artifact.rb と site.rb が使う）
│   ├── ast_class_body.rb    # ast.rb の続き。クラスの本体の途中で動くコード（フック・本体の文）と、クラスの関数の継承・extend・super の読み方（信頼する基盤。docs/decisions/2026-12-23-class-hooks.md）
│   ├── ast_instance_exec.rb / ast_block_pass.rb # ast.rb の続き。`instance_exec`・`instance_eval` と、中身のわからない Proc を組み込みのメソッドに `&` で渡す形の読み方（信頼する基盤。docs/decisions/2026-12-24-instance-exec.md）
│   ├── ast_regexp.rb        # ast.rb の続き。`Regexp.new` と式展開のある正規表現の読み方（信頼する基盤。docs/decisions/2026-12-24-module-body.md）
│   ├── source_rewrite.rb    # 意味論の AST に形がない書き方（キーワード引数など）を、読む前に、同じに動く spinelean の Ruby の文面に書き換える（信頼する基盤。ast.rb が呼ぶ。docs/decisions/2026-12-23-source-rewrite.md）
│   ├── source_rewrite_operators.rb / source_rewrite_libraries.rb # 上の続き。クラスが定義する演算子・to_s と、`require` するライブラリの書き換え（docs/decisions/2026-12-23-library-rewrite.md）
│   ├── source_rewrite_namespaces.rb / source_rewrite_modules.rb # 上の続き。入れ子のクラス・モジュール、開き直し、モジュールの include・extend・module_function などの書き換え（docs/decisions/2026-12-23-module-rewrite.md）
│   ├── source_rewrite_input.rb # 上の続き。標準入力（gets など）と ENV を、行の配列と Hash の読み書きにする書き換え（docs/decisions/2026-12-23-stdin-env.md。source_rewrite_input_prelude.rb は検査用の定義）
│   ├── source_rewrite_input_pieces.rb # 上の続き。標準入力を1文字・バイト数・区切りで読む形（getc・read(n)・gets(sep) など）の書き換え（docs/decisions/2026-12-24-stdin-pieces.md）
│   ├── library_sources/     # strscan・ostruct・json・monitor を spinelean の Ruby で書いたもの（`require` の代わりに入れる。信頼する基盤。gemspec の files にも並べる）
│   ├── source_rewrite_core.rb # 上の続き。組み込みのクラスを開いて足すメソッドと、Array・Hash・String の継承を、受け手を引数にとる関数と呼び分けにする書き換え（docs/decisions/2026-12-23-core-class-rewrite.md）
│   ├── source_rewrite_core_facts.rb / source_rewrite_core_singleton.rb # 上の続き。どの文より前に呼ばれるかの判定と、組み込みのクラスに足したクラスのメソッド（docs/decisions/2026-12-24-core-class-stages.md）
│   ├── source_rewrite_core_subclass.rb # 上の続き。Array・Hash・String を継承するクラスの initialize・インスタンス変数・クラスの関数の書き換え（docs/decisions/2026-12-24-super-inheritance.md）
│   ├── source_rewrite_super.rb # 上の続き。`super` を、ancestors の次のメソッドの直接の呼び出しにする書き換え（同上）
│   ├── super_check.rb       # 上の super の書き換えで呼ばれるメソッド・渡る引数とブロック・例外が変わらないかの、ランダムな差分テスト（書き換えの前後を CRuby で動かす。make check の super-check）
│   ├── core_class_check.rb  # 上の書き換えで呼ばれるメソッドが変わらないかの、ランダムな差分テスト（書き換えの前後を CRuby で動かす。make check の core-class-check）
│   ├── source_rewrite_splat.rb # 上の続き。呼び出しの `*xs`、`*r` を持つメソッドへのブロック、`*r` の後ろの必須の引数、`when *xs`、受け取った `&b` を渡す形の書き換え（docs/decisions/2026-12-23-splat-arguments.md）
│   ├── splat_check.rb       # 上の書き換えで渡る値・評価の順・例外が変わらないかの、ランダムな差分テスト（書き換えの前後を CRuby で動かす。make check の splat-check）
│   ├── source_rewrite_forms.rb # 上の続き。`xs[i], xs[j] = …` などの多重代入、組み込みのメソッドの呼び出しをファイルに置いた定義の呼び出しにする形、`def C.f`、ブロックを渡す `C.new` の書き換え（docs/decisions/2026-12-24-helper-methods.md）
│   ├── source_rewrite_dispatch.rb # 上の続き。`Hash.new { |h, k| … }`、`public_send`、`method(:f)` の書き換え（同上）
│   ├── source_rewrite_methods.rb # 上の続き。Method・UnboundMethod の値（`o.method(:f)`・`K.instance_method(:f)`）の書き換え（docs/decisions/2026-12-24-instance-exec.md）
│   ├── helper_check.rb      # 上の2つの書き換えで値・評価の順・例外が変わらないかの、ランダムな差分テスト（書き換えの前後を CRuby で動かす。make check の helper-check）
│   ├── source_rewrite_bodies.rb # 上の続き。モジュールの本体に書いた文、クラス・モジュールの本体のローカル変数、`private_constant` の書き換え（docs/decisions/2026-12-24-module-body.md）
│   ├── source_rewrite_values.rb # 上の続き。名前を見せる `Object.new` と、`Regexp` の関数の書き換え（同上。`Regexp.new` と式展開のある正規表現は ast_regexp.rb が読む）
│   ├── body_check.rb        # モジュールの本体の文で動く順と見えるメソッドが変わらないかの、ランダムな差分テスト（CRuby と意味論。make check の body-check）
│   ├── source_rewrite_builtin_keywords.rb # 上の続き。組み込みのメソッドに渡すキーワード引数（`round(half:)`・`lines(chomp:)`・`push(k: v)` など）と、キーワード引数を受け取らない自作のメソッドに渡すものの書き換え（docs/decisions/2026-12-24-builtin-keywords.md・2026-12-24-own-method-keywords.md）
│   ├── source_rewrite_struct_keywords.rb # 上の続き。`Struct.new(…, keyword_init: true)` と、Struct の `K.new(a: 1)` の書き換え（同上）
│   ├── builtin_keyword_check.rb # 組み込みのメソッドのキーワード引数の書き換えで値・評価の順・例外が変わらないかの、ランダムな差分テスト（書き換えの前後を CRuby で動かす。make check の builtin-keyword-check）
│   ├── source_rewrite_procs.rb # 上の続き。ブロック・proc・lambda の必須でない引数・`*r`・分解・`&b`、`&b` を受け取るメソッドの `yield`、ブロックの中だけの変数の書き換え（docs/decisions/2026-12-24-proc-parameters.md。キーワード引数は 2026-12-24-proc-keywords.md）
│   ├── source_rewrite_params.rb # 上の続き。クラスの関数と `C.new` の `&b`、`def` の後ろの必須の引数と分解する引数の書き換え（docs/decisions/2026-12-24-proc-keywords.md）
│   ├── proc_check.rb        # 上の書き換えで引数の受け取り方・評価の順・例外が変わらないかの、ランダムな差分テスト（書き換えの前後を CRuby で動かす。make check の proc-check）
│   ├── source_rewrite_generators.rb # 上の続き。`Enumerator.new { |y| … }` を、本体を `each` に持つオブジェクトの Enumerator にする書き換え（docs/decisions/2026-12-24-enumerator-new.md）
│   ├── source_rewrite_enum_for.rb # 上の続き。`to_enum(:m)`・`enum_for(:m)` を、m を呼ぶ `each` を持つオブジェクトの Enumerator にする書き換え（docs/decisions/2026-12-24-to-enum.md）
│   ├── generator_check.rb   # 上の書き換えのランダムな差分テスト（CRuby・意味論。--spinel で Spinel も。make check の generator-check）
│   ├── enum_for_program.rb  # generator_check.rb の `--kind to_enum` が使う、`to_enum`・`enum_for` のランダムなプログラム
│   ├── rewrite_output.rb    # core_class_check.rb・super_check.rb・splat_check.rb・helper_check.rb・builtin_keyword_check.rb・proc_check.rb・generator_check.rb が、プログラムを CRuby で動かす手続き
│   ├── namespace_check.rb   # モジュールの入れ子の書き換えで定数の行き先が変わらないかの、ランダムな差分テスト（書き換えの前後を CRuby で動かす。make check の namespace-check）
│   ├── source_rewrite_check.rb # 上の書き換えの前後が CRuby で同じに動くかを、tests/programs と Spinel のテストで確かめる（make check では 10 本に1本。書き換えを変えたら引数なしで全部流す）
│   ├── site.rb              # GitHub Pages の HTML（対応状況・文法・意味論）を build/site/ に作る（make site。公開は .github/workflows/pages.yml。docs/decisions/2026-12-16-github-pages.md）
│   ├── site_reference.rb    # 文法のページと構成子のリファレンスの中身（site/syntax.yml・semantics.yml と Lean のソース、ast.rb で読んだ例）。Prism のノード・構成子の抜けで止まる
│   ├── coverage.rb          # Spinel のテストと CRuby の bootstraptest のうち、spinelean で拾える（読めて意味論の出力が期待どおり）件数を数える（make coverage。make check には入れない。結果は docs/coverage/）
│   ├── spinelean_hints.rb       # bin/spinelean が spinelean の Ruby の外を知らせるときの説明と書き換えの案（段階33）
│   ├── core_methods.rb      # CRuby の組み込みのクラスが持つメソッドの名前（harness/tables_check.rb --update の生成物。手で編集しない。ast.rb がレシーバなしの呼び出しの読み方を決めるのに使う）
│   ├── tables_check.rb      # ast.rb が写している表・core_methods.rb・lean/SpinelSem/CoreMethodData.lean が、意味論・CRuby と一致するかの検査（make check の tables-check。docs/decisions/2026-12-04-receiverless-calls.md・2026-12-24-out-of-model.md）
│   ├── unicode_tables.rb    # Unicode の大文字・小文字と inspect の表 lean/SpinelSem/UnicodeData.lean を固定した CRuby から作る（--update）・照合する（make check の unicode-tables。docs/decisions/2026-12-18-utf8-case-inspect.md）
│   ├── unicode_norm_tables.rb # 正規化と書記素の表 lean/SpinelSem/UnicodeNormData.lean を固定した CRuby から作る（--update）・照合する（make check の unicode-norm-tables。docs/decisions/2026-12-22-unicode-normalize.md）
│   ├── implicit_calls_probe.rb   # Ruby が値に暗黙に問い合わせる名前（to_ary・each・size など）を CRuby で総当たりして実測する（tables-check が呼ぶ）
│   ├── implicit_calls_define.rb  # 上の補いの実験（候補の名前を全部 Object に定義して呼ばれたものを記録する。make check では流さない）
│   ├── implicit_calls_source.rb  # 上の名前の一覧の裏づけを CRuby のソースからも確かめる（ソースは環境にないので CRuby の版を上げたときに手で流す。docs/decisions/2026-12-04-top-def-names.md）
│   └── targets.txt          # 定理の対象にする Ruby ファイルとモジュール名（bin/spinelean add が足す。3列目の output-by-spec は全体の出力を手で証明する印）
├── site/                    # GitHub Pages のひな形（ERB）と CSS。英語を根に、日本語を ja/ に出す。*.en / *.ja.html.erb は言語ごと、i18n.en.tsv は対応状況の見出し・項目名の英訳。
│                            #   意味論の読み物の規則は semantics.{en,ja}.html.erb、文法は syntax.yml（BNF・説明・例。ast.rb が読む Prism のノードと構成子を必ずどこかの節に書く）、
│                            #   構成子ごとの評価規則は semantics.yml に手で書く（Lean の定義や ast.rb を変えたら合わせる。docs/decisions/2026-12-17-pages-reference.md）
├── tests/programs/          # 手書きのテストプログラム（Spinel のテスト由来のものは出典を明記）
├── tests/feature_probes/     # 文法要素の試し書き（Spinel の README の対応機能を項目に切った features.tsv。harness/feature_coverage.rb が読む）
├── tests/spinelean_survey/      # ふつうに書いた Ruby（harness/spinelean_survey.rb で spinelean の Ruby に通るかを調べる。rewritten/ は書き換えた版。段階33）
├── docs/roadmap.md           # （英語版は roadmap.en.md）今後の計画（目的は Spinel の文法要素の網羅。ライン L0〜L3 と、ラインを越えたら証明する実証の題材）
├── docs/coverage/           # harness/coverage.rb --update の生成物（拾えるプログラムの数と、拾えない理由の多い順）と、harness/feature_coverage.rb --update の features.md（文法要素・メソッドごとの対応状況）
├── docs/decisions/          # 設計判断の記録（1判断1ファイル、日付入り）
├── docs/trust-boundary.md   # （英語の要約は trust-boundary.en.md）何が「証明済み / テスト済み / 信頼する基盤」かの一覧（主要定理・テストの方法・信頼する基盤）
├── docs/trust-boundary/     # 上の長い一覧: changes/（段階116からの変更ごとの記録。1変更1ファイル）と、段階115で閉じた lemmas.md・statement-history.md・semantics.md・ast-history.md
├── docs/spinelean-getting-started.md # （英語版は .en.md）はじめての spinelean の Ruby（ふつうの Ruby からの書き換え・まだ書けないもの。段階33）
├── docs/spinelean-spec-guide.md # （英語版は .en.md）メソッドの仕様の書き方（bin/spinelean add --by-spec が作るひな形の埋め方。段階27）
├── scripts/check-proofs.sh  # sorry・axiom などの検査
├── scripts/AxiomAudit.lean  # lean/SpinelSem/ の全定数の公理・axiom・implemented_by・opaque の検査と、凍結した主張のそれぞれに定理があることの検査（check-proofs.sh が呼ぶ。docs/decisions/2026-12-04-axiom-audit.md）
├── scripts/min_imports.rb   # lean/SpinelSem/ の import を、使っているものだけにする（ビルドの順番待ちが長くなったら手で流す。docs/decisions/2026-12-23-min-imports.md）
└── scripts/statement-diff.sh  # 定理の主張と定義が基準のコミット（既定は origin/main）から変わっていないかの照合。証明の書き直しやファイルの移動のあとに手で流す（StatementDump.lean が全定数の型と値のハッシュを書き出し、statement_diff.rb が比べる。2つのビルドが要るので make check には入れていない）
```

## 用語（2026-11-30 にユーザーが承認。詳細は docs/decisions/2026-11-30-terminology.md）

- **spinelean**: このツールの名前（2026-12-05 ユーザーが決定。Spinel ＋ Lean。旧名 spinel-proof・BalasRuby・bin/balas）
- **spinelean の Ruby**: 人が書いて証明の対象にする Ruby のサブセット（旧名 BalasRuby。言語の名前としては表に出さない。MicroSpinel / microSpinel とは呼ばない）
- **持ち上げ**: Ruby の AST から内部の中間表現（`GenFn`）を取り出すこと（`liftMethod` / `liftProgram`）
- **検証済みコード生成**: コード生成器の正しさを一度証明したもの（出力ごとに証明をつける方式ではない）
- **モデル（仕様）**: DSL で書いた Lean の関数だけを指す。Lean 上の Spinel サブセットの定義は **意味論** と呼ぶ
- **意味論の対象外**: 意味論が挙動を定めないもの（Lean の識別子 `outOfModel` はそのまま）
- **コード生成器**（Codegen: DSL → Ruby AST）と **プログラム生成器**（`harness/fuzz_gen.rb`）を区別する
- **CRuby・Spinel・意味論の差分テスト**: 比べる対象の数（3者・4者など）は書かない
- **テストプログラム集**（`tests/programs/`）、**ランダム差分テスト**（`harness/fuzz.rb`）、**テストケース縮小**（fuzz.rb の機能）
- **信頼する基盤**（TCB）と、定理の **前提条件**（`InRange` など）を区別する
- **整形式**（WF）、**分類キー**（分類名と例外クラスの組）、**保証レベル表**

## ツール（環境変数）

- `lean` / `lake` — elan で入れる。版は `lean/lean-toolchain` で固定
- `CRUBY` — 差分テストの基準にする CRuby 4.0.4（Prism を同梱）。システムの `ruby` とは別物のことがある
- `SPINEL` — 固定したコミット（3e1072e301。`spinel --version` は 2026.11.29+11034）でビルドした Spinel の実行ファイル

ツールが見つからない・動かないときは、代わりのもので済ませずに、何が足りないかを報告して止まること。

## 完了の定義

- `make check` が通ること。最後のコミットのあとに `make local-ci` で流す（通ると記録のコミットを足す。push すると PR の `local-ci` が通り、
  CI の `check` を待たずにマージできる）。PR の説明に結果の要約行を貼る。docs/decisions/2026-12-23-local-ci.md
- 対応するクラス・メソッド・文法を変えたら、PR の前に `make coverage-features` で docs/coverage/features.md を作り直す
- 定理を足しても一覧に並べる作業は要らない（`make check` の `proofs` が `lean/SpinelSem/` の全定数の公理を調べる。docs/decisions/2026-12-04-remove-checks-lean.md）
- 段階や変更ごとの記録は `docs/trust-boundary/changes/<決定の記録と同じ名前>.md` に1ファイルで書く
  （節は「補題と定理」「主張の変更」「意味論の範囲」「信頼する基盤」。書き方は changes/README.md）。
  信頼する基盤の要約が変わったときだけ `docs/trust-boundary.md` を直す

## ぶつかりにくくする決まり（docs/decisions/2026-12-06-conflict-free-layout.md）

並行するスレッドや外からの PR が、関係のない変更どうしでぶつからないようにする。`make check` の `layout-check` が確かめる。

- 段階ごとの記録・説明は、共有のファイルの末尾に足さず新しいファイルに書く（`docs/trust-boundary/changes/`、新しい Lean のファイルの
  `/-! # 見出し -/`、報告候補の新しい下書き）。閉じた記録（`docs/trust-boundary/` の lemmas.md・statement-history.md・semantics.md・
  ast-history.md）は書き換えない
- 一覧のファイル（`lean/SpinelSem.lean` の import、`harness/targets.txt`）は末尾ではなく名前の順の位置に入れる
- Makefile の `.PHONY` と、`check-diff`・`check-static`・`check-multi` の前提は1行に1つ
- 報告候補の下書きは、先頭に `> 束: Tn・優先度: X` を書く。下書きの `reports/README.md` には新しい束のときだけ1行足す

## 証明のルール（最重要・例外なし）

- `sorry`、`admit`、新しい `axiom` 宣言を main に入れない。`scripts/check-proofs.sh` で検査する
- 定理が依存してよい公理（`#print axioms` に出てよいもの）は `propext`、`Classical.choice`、`Quot.sound` だけ
- `native_decide` を使わない（コンパイラを信頼する基盤に加えてしまうため）
- 意味論やコード生成器の定義に `@[implemented_by]`、`@[extern]`、`unsafe` を使わない
- **定理の主張を弱めて証明を通さない。** `Correct.lean` の主要定理の主張は凍結扱い。
  - 弱める変更（前提を足す、結論を緩める、対象を狭める）は、PR 説明に「定理の主張の変更」節を作り、
    変更前後と理由を書いて人間の承認を待つ
  - 一般化・強化（既存の主張を系として含む主張を足す、結論を強める）は、既存の主張を消さずに系として残し、
    同じ節に変更前後と「既存の主張が系として従う」ことを書いて報告する。承認を待たなくてよい
  - 弱めか強めか判断に迷うときは、弱める変更として扱う（2026-11-30 にユーザーが承認した運用）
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
  定理の対象にする Ruby ファイルは `bin/spinelean add FILE.rb Module` で `harness/targets.txt` に足し、生成物 `lean/SpinelSem/FromRuby/*.lean` をコミットする。
  `make check`（`ruby-lean` と `spinelean-smoke` の `bin/spinelean specs`）が生成物・`Specs/<Module>.lean` の生成部分と Ruby ファイルの一致を検査する。
  Ruby ファイルを変えたら `make ruby-lean-update` と `bin/spinelean specs --update`
- 持ち上げは推測で近い形に直さない（例: `a > b` を `b < a` に読み替えると評価順が変わる）。中間表現にない形は `none` にする

## 差分テストのルール

- 比較するのは stdout、終了ステータス、例外クラス（メッセージは正規化してから）
- 不一致は自動で縮小し、「Spinel のバグ / 意図的な仕様差（README 記載）/ CRuby 固有の挙動 / 意味論の誤り」に分類する
- 生成したプログラムはこのリポジトリの作業ディレクトリ内でのみ実行する

## Spinel 本体（matz/spinel）との付き合い方

- Spinel のソースは変更しない。固定したコミットを使う
- **issue や PR を自動で立てない。** 報告候補は、CRuby では通り Spinel では失敗する最小の再現コードとして下書きする。
  提出は人間が判断する（重複をまとめ、少しずつ出す）
- 下書きはこのリポジトリに置かない（`layout-check` が `reports/` を拒む。docs/decisions/2026-12-07-bug-reports-artifact.md）。
  下書きの置き場所（`reports/<名前>.md` を並べたディレクトリの親）を環境変数 `SPINEL_BUG_REPORTS` に入れると、`make check` の
  `reports-check` と `make upstream-check` が読む（未設定なら reports-check は飛ばす）。`# spinel-bug: reports/X.md` などはその中のパス
- Spinel 由来のテストを `tests/programs/` に取り込むときは出典（ファイルとコミット）を残す（MIT ライセンス）

## Git

- main から分岐し、1つの話題ごとに PR を1つ作る。PR はテンプレート（`.github/pull_request_template.md`）を埋める
- CI 設定、`lean-toolchain`、Spinel の固定コミットを変えるときは承認を待つ
- 識別子とコミットメッセージは英語、ドキュメントとコメントは日本語でもよい
- PR の説明・ドキュメント・コメントに個人名を書かない（決定の記録では「ユーザー」と書く）
