# make check = すべての検査（ローカル実行が基本。GitHub Actions には依存しない）
CRUBY ?= $(shell command -v ruby)

# 検査は全部、長くかかるものから順に、CHECK_JOBS 本（既定は CPU の数 + 1）ずつ同時に流す（harness/run_checks.rb。
# docs/decisions/2026-12-25-check-under-ten.md）。どの検査もリポジトリのファイルを書き換えない。組は種類を表すだけ。
#   check-diff … ビルド済みの spinel-sem と tests/ を読む差分テスト
#   check-static … ソースを読む検査
#   check-multi … 差分テストのうち、自分でもプログラムを並べて動かすもの
# CRuby は、ENV の文字列の encoding と p の表示を、起動したときのロケールで決める。意味論は UTF-8 のロケールを写すので、どの環境でもそろえる
export LC_ALL := C.UTF-8

# LEAN_DEP を空にするのは、子の make が lake build を二重に走らせないため
LEAN_DEP ?= lean
.PHONY: check
check: $(LEAN_DEP)
	scripts/spinel-cache.sh unpack
	@$(CRUBY) harness/run_checks.rb $$(sed -nE 's/^check-(diff|static|multi): //p' $(firstword $(MAKEFILE_LIST)))
	scripts/spinel-cache.sh publish
	@echo "make check: all ok"

# PR で流す検査: いつも流すものと、origin/main との差分に当たるもの（harness/pr_checks.rb が選ぶ）。全部の検査は main で make check が
# 1日2回流す（docs/decisions/2026-12-25-check-pr.md）
.PHONY: check-pr
check-pr: $(LEAN_DEP)
	scripts/spinel-cache.sh unpack
	@$(CRUBY) harness/pr_checks.rb
	@names=$$($(CRUBY) harness/pr_checks.rb parallel && $(CRUBY) harness/pr_checks.rb serial) && $(CRUBY) harness/run_checks.rb $$names
	scripts/spinel-cache.sh publish
	@echo "make check-pr: all ok"

# 読む側（harness/ast*.rb・source_rewrite*.rb）の変更で読み方が変わったプログラムだけを、CRuby・意味論と、書き換えの前後で比べる
.PHONY: changed-programs
changed-programs: $(LEAN_DEP)
	$(CRUBY) harness/changed_programs.rb

# いまのコミットで make check-pr を流し、通ったら記録のコミットを足す。PR の local-ci がその記録を確かめる（docs/decisions/2026-12-23-local-ci.md）
.PHONY: local-ci
local-ci:
	@$(CRUBY) harness/local_ci.rb

.PHONY: check-diff
check-diff: arg-error-check
check-diff: argv-check
check-diff: arith-seq-check
check-diff: array-block-check
check-diff: array-comb-check
check-diff: array-hash-rest-check
check-diff: array-more-check
check-diff: array-rest-check
check-diff: block-passing-check
check-diff: block-value-check
check-diff: body-check
check-diff: builtin-keyword-check
check-diff: byte-str-check
check-diff: class-call-check
check-diff: complex-more-check
check-diff: date-jd-check
check-diff: define-method-check
check-diff: enum-name-check
check-diff: env-check
check-diff: eval-body-check
check-diff: fill-check
check-diff: float-arrays-check
check-diff: float-check
check-diff: float-more-check
check-diff: float-pow-check
check-diff: float-query-check
check-diff: float-step-check
check-diff: format-check
check-diff: freeze-check
check-diff: gem-check
check-diff: gen-check
check-diff: hash-bang-check
check-diff: hash-enum-check
check-diff: hash-more-check
check-diff: helper-check
check-diff: implicit-method-check
check-diff: input-check
check-diff: instance-exec-check
check-diff: int-arrays-check
check-diff: int-base-check
check-diff: int-bits-check
check-diff: int-growth-check
check-diff: int-more-check
check-diff: int-query-check
check-diff: int-times-check
check-diff: kernel-conv-check
check-diff: keyword-call-check
check-diff: known-differences-check
check-diff: marshal-check
check-diff: math-check
check-diff: math-more-check
check-diff: misfit-call-check
check-diff: missing-method-check
check-diff: number-convert-check
check-diff: numeric-edge-check
check-diff: numeric-method-check
check-diff: object-method-check
check-diff: object-order-check
check-diff: project-check
check-diff: range-more-check
check-diff: rational-operands-check
check-diff: regexp-check
check-diff: runtime-send-check
check-diff: self-redefine-check
check-diff: set-hash-check
check-diff: sort-enum-check
check-diff: str-block-check
check-diff: str-edit-check
check-diff: str-misc-check
check-diff: str-query-check
check-diff: str-sym-check
check-diff: string-encoding-check
check-diff: stringio-check
check-diff: sync-check
check-diff: thread-check
check-diff: time-check
check-diff: unicode-norm-check
check-diff: unpack-check
check-diff: value-key-check
check-diff: value-ops-check
check-diff: warm-check
check-diff: world-check
.PHONY: check-static
check-static: arg-error-tables
check-static: ast-threads-check
check-static: layout-check
check-static: local-ci-check
check-static: merge-ready-check
check-static: pr-checks-check
check-static: proofs
check-static: reports-check
check-static: ruby-lean
check-static: site
check-static: spinel-cache-check
check-static: spinelean-specs
check-static: tables-check
check-static: unicode-ctype-tables
check-static: unicode-norm-tables
check-static: unicode-tables
.PHONY: check-multi
check-multi: anonymous-record-check
check-multi: argument-form-check
check-multi: argument-rest-check
check-multi: bare-call-check
check-multi: block-argument-check
check-multi: block-delivery-check
check-multi: block-form-check
check-multi: block-shape-check
check-multi: block-stop-check
check-multi: boundary-int-check
check-multi: builtin-block-check
check-multi: case-eq-check
check-multi: class-body-check
check-multi: class-form-check
check-multi: class-statement-check
check-multi: class-stop-check
check-multi: class-value-check
check-multi: clock-value-check
check-multi: constant-block-check
check-multi: constant-lookup-check
check-multi: convert-check
check-multi: copy-check
check-multi: core-base-check
check-multi: core-call-check
check-multi: core-class-check
check-multi: core-inheritance-check
check-multi: core-reopen-check
check-multi: core-stop-check
check-multi: definition-check
check-multi: definition-rest-check
check-multi: directory-check
check-multi: enum-block-value-check
check-multi: enum-maker-check
check-multi: error-fields-check
check-multi: exc-cause-check
check-multi: exception-range-check
check-multi: exit-check
check-multi: fiber-check
check-multi: file-check
check-multi: file-form-check
check-multi: file-stat-check
check-multi: fixed-code-check
check-multi: format-directives-check
check-multi: fuzz-smoke
check-multi: generator-check
check-multi: harness
check-multi: hook-body-check
check-multi: implicit-name-check
check-multi: implicit-table-check
check-multi: io-buffer-check
check-multi: keyword-box-check
check-multi: keyword-form-check
check-multi: last-match-check
check-multi: late-call-check
check-multi: library-check
check-multi: mark-stop-check
check-multi: marshal-object-check
check-multi: method-table-check
check-multi: method-value-check
check-multi: module-value-check
check-multi: namespace-check
check-multi: object-identity-check
check-multi: object-key-check
check-multi: own-name-check
check-multi: own-new-check
check-multi: own-operator-check
check-multi: own-protocol-check
check-multi: pack-check
check-multi: plain-form-check
check-multi: proc-check
check-multi: proc-equality-check
check-multi: random-use-check
check-multi: random-value-check
check-multi: range-value-check
check-multi: reflection-call-check
check-multi: reflection-check
check-multi: regexp-lead-check
check-multi: regexp-syntax-check
check-multi: required-files-check
check-multi: respond-check
check-multi: rewrite-mix-check
check-multi: short-form-check
check-multi: small-forms-check
check-multi: socket-check
check-multi: source-rewrite-check
check-multi: spinelean-add-check
check-multi: spinelean-smoke-ro
check-multi: splat-check
check-multi: splat-super-check
check-multi: stop-condition-check
check-multi: stored-enum-check
check-multi: stream-check
check-multi: string-form-check
check-multi: string-identity-check
check-multi: struct-base-check
check-multi: super-check
check-multi: sym-block-check
check-multi: thread-file-stop-check
check-multi: time-class-check
check-multi: time-value-check
check-multi: utf8-check
check-multi: visibility-check

.PHONY: lean
lean:
	scripts/lean-snapshot.sh unpack
	cd lean && lake build

# Lean のほとんどを作り直す変更（Eval.lean など）を、GitHub Actions の16台でビルドして受け取る。先に push して PR を作る
.PHONY: lean-remote
lean-remote:
	scripts/lean-remote.sh

# lake build の成果物のスナップショット（docs/decisions/2026-12-08-lean-snapshot.md、2026-12-11-lean-snapshot-split.md）。SNAPSHOT は置き場所のディレクトリ（既定は /opt/spinelean/lean-snapshot）
# lean-snapshot-build はクラウド環境のセットアップスクリプトが main で呼ぶ。lean は成果物が空のとき自動で展開する
.PHONY: lean-snapshot-build
lean-snapshot-build:
	scripts/lean-snapshot.sh build $(SNAPSHOT)

.PHONY: lean-snapshot-publish
lean-snapshot-publish:
	scripts/lean-snapshot.sh publish

.PHONY: lean-snapshot-pack
lean-snapshot-pack:
	scripts/lean-snapshot.sh pack $(SNAPSHOT)

# 証明のルールの検査: 禁止語、全ファイルの全定数の公理と凍結した主張の定理（scripts/AxiomAudit.lean）
.PHONY: proofs
proofs: $(LEAN_DEP)
	scripts/check-proofs.sh

# `Rational()`・`Complex()` の代わりに置く定義の、CRuby でのランダムな差分テスト（docs/decisions/2026-12-25-numeric-conversions.md）
.PHONY: number-convert-check
number-convert-check:
	$(CRUBY) harness/number_convert_check.rb --seed 1

# 手で写している表の照合: harness/core_methods.rb（CRuby の組み込みのクラスのメソッド名）と固定した CRuby、
# harness/ast.rb の「意味論と同じ並び」の表と意味論（docs/decisions/2026-12-04-receiverless-calls.md）
.PHONY: tables-check
tables-check: $(LEAN_DEP)
	$(CRUBY) harness/tables_check.rb

# 引数の数や型が合わないときの例外の表（lean/SpinelSem/ArgErrorData.lean）が固定した CRuby から作り直したものと同じか
# （docs/decisions/2026-12-25-argument-errors.md）
.PHONY: arg-error-tables
arg-error-tables:
	$(CRUBY) harness/arg_error_tables.rb

# 引数の数や型が合わない呼び出しのランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-25-argument-errors.md）
.PHONY: arg-error-check
arg-error-check: $(LEAN_DEP)
	$(CRUBY) harness/arg_error_check.rb --seed 1 --count 60

# Unicode の大文字・小文字と inspect の表（lean/SpinelSem/UnicodeData.lean）が固定した CRuby から作り直したものと同じか
# （docs/decisions/2026-12-18-utf8-case-inspect.md）
.PHONY: unicode-tables
unicode-tables:
	$(CRUBY) harness/unicode_tables.rb

# 正規表現の文字の種類の表（lean/SpinelSem/UnicodeCtypeData.lean）が固定した CRuby から作り直したものと同じか
# （docs/decisions/2026-12-25-regexp-unicode.md）
.PHONY: unicode-ctype-tables
unicode-ctype-tables:
	$(CRUBY) harness/unicode_ctype_tables.rb

# 正規化と書記素の表（lean/SpinelSem/UnicodeNormData.lean）が固定した CRuby から作り直したものと同じか
# （docs/decisions/2026-12-22-unicode-normalize.md）
.PHONY: unicode-norm-tables
unicode-norm-tables:
	$(CRUBY) harness/unicode_norm_tables.rb

# 定理の対象の Ruby ファイル（tests/programs/fib.rb など）から生成した Lean の AST が、いまの Ruby ファイルと一致するか
.PHONY: ruby-lean
ruby-lean: $(LEAN_DEP)
	$(CRUBY) harness/ruby_to_lean.rb --check

# Ruby ファイルを変えたら生成し直す（lean/SpinelSem/FromRuby/*.lean）
.PHONY: ruby-lean-update
ruby-lean-update:
	cd lean && lake build spinel-sem
	$(CRUBY) harness/ruby_to_lean.rb

.PHONY: harness
harness: $(LEAN_DEP)
	$(CRUBY) harness/compare.rb

# DSL から生成したコードの検査（Prism 再パースと、モデル / Lean / CRuby / Spinel の比較）
.PHONY: gen-check
gen-check: $(LEAN_DEP)
	$(CRUBY) harness/gen_check.rb

# Float の差分テスト（ランダムな倍精度の値と演算。固定シードの軽い版。docs/decisions/2026-11-30-float.md）
.PHONY: float-check
float-check: $(LEAN_DEP)
	$(CRUBY) harness/float_check.rb --seed 1 --lines 400 --files 3

# format・String#%・print の差分テスト（ランダムな書式と値。固定シードの軽い版。docs/decisions/2026-12-03-format-print.md）
.PHONY: format-check
format-check: $(LEAN_DEP)
	$(CRUBY) harness/format_check.rb --seed 1 --lines 300 --files 2

# 実証「to_s と to_i の往復」（tests/programs/int_base.rb）の差分テスト（固定シードの軽い版）。
# CRuby・Spinel・意味論の一致と、CRuby・Spinel で組み込みの to_s(base)・to_i(base) との一致（docs/decisions/2026-12-02-int-base-demo.md）
.PHONY: int-base-check
int-base-check: $(LEAN_DEP)
	$(CRUBY) harness/int_base_check.rb --seed 1 --count 300

# Kernel の変換関数（Integer・Float・String・Array）と nil の to_a・to_h・nil? の差分テスト（固定シードの軽い版。
# docs/decisions/2026-12-14-kernel-conversions.md）
.PHONY: kernel-conv-check
kernel-conv-check: $(LEAN_DEP)
	$(CRUBY) harness/kernel_conv_check.rb --seed 1 --count 400

# 前からある違いの一覧（harness/known_differences.tsv）に、直ったものが残っていないか（docs/decisions/2026-12-25-stopped-output.md）
.PHONY: known-differences-check
known-differences-check: $(LEAN_DEP)
	$(CRUBY) harness/known_differences_check.rb

# Math の三角関数・双曲線関数・gamma などのランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-15-math-module.md・2026-12-22-math-libm-rest.md）
.PHONY: math-more-check
math-more-check: $(LEAN_DEP)
	$(CRUBY) harness/math_more_check.rb --seed 1 --count 500

# String#unpack・unpack1 のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-15-string-unpack.md）
.PHONY: unpack-check
unpack-check: $(LEAN_DEP)
	$(CRUBY) harness/unpack_check.rb --seed 1 --count 400

# Float の配列を返すメソッドと Integer の rect・polar のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-13-float-arrays.md）
.PHONY: float-arrays-check
float-arrays-check: $(LEAN_DEP)
	$(CRUBY) harness/float_arrays_check.rb --seed 1 --count 300

# Float の残りのメソッドのランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-13-float-more.md）
.PHONY: float-more-check
float-more-check: $(LEAN_DEP)
	$(CRUBY) harness/float_more_check.rb --seed 1 --count 300

# Marshal.dump・Marshal.load のランダムな差分テスト（docs/decisions/2026-12-19-marshal.md）
.PHONY: marshal-check
marshal-check: $(LEAN_DEP)
	$(CRUBY) harness/marshal_check.rb --seed 1 --count 60

# Math の sqrt・exp・log・log2 のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-15-math-functions.md）
.PHONY: math-check
math-check: $(LEAN_DEP)
	$(CRUBY) harness/math_check.rb --seed 1 --count 300

.PHONY: time-check
time-check: $(LEAN_DEP)
	$(CRUBY) harness/time_check.rb --seed 1 --count 150

# StringIO のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-17-stringio.md。--utf8 は 2026-12-20-stringio-utf8.md）
.PHONY: stringio-check
stringio-check: $(LEAN_DEP)
	$(CRUBY) harness/stringio_check.rb --seed 1 --count 200
	$(CRUBY) harness/stringio_check.rb --seed 1 --count 200 --utf8

# Complex の abs・arg・`**`、Float を部分にする Complex、Float の to_r・rationalize のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-16-complex-polar-float-rat.md）
.PHONY: complex-more-check
complex-more-check: $(LEAN_DEP)
	$(CRUBY) harness/complex_more_check.rb --seed 1 --count 200 --spinel-count 15

# Float の累乗のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-15-float-pow.md）
.PHONY: float-pow-check
float-pow-check: $(LEAN_DEP)
	$(CRUBY) harness/float_pow_check.rb --seed 1 --count 300

# Float の問い合わせと割り算の仲間のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-11-float-queries.md）
.PHONY: float-query-check
float-query-check: $(LEAN_DEP)
	$(CRUBY) harness/float_query_check.rb --seed 1 --count 300

# Integer の配列を返すメソッドと gcd・lcm のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-13-int-arrays.md）
.PHONY: int-arrays-check
int-arrays-check: $(LEAN_DEP)
	$(CRUBY) harness/int_arrays_check.rb --seed 1 --count 200

# Integer のビット演算のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-11-int-bits.md）
.PHONY: int-bits-check
int-bits-check: $(LEAN_DEP)
	$(CRUBY) harness/int_bits_check.rb --seed 1 --count 200

# ASCII でない文字（UTF-8）を含む文字列の差分テスト（docs/decisions/2026-12-17-utf8-strings.md）
.PHONY: utf8-check
utf8-check: $(LEAN_DEP)
	$(CRUBY) harness/utf8_check.rb

# String の encoding の読み方（作り方をたどる解析）の検査: 表を CRuby と照合し、ランダムなプログラムで解析の答えと、CRuby・Spinel・意味論の結果を
# 比べる（固定シードの軽い版。docs/decisions/2026-12-23-string-encoding.md）
.PHONY: string-encoding-check
string-encoding-check: $(LEAN_DEP)
	$(CRUBY) -W0 harness/string_encoding_check.rb --table
	$(CRUBY) -W0 harness/string_encoding_check.rb --analysis --seed 1 --count 2000
	$(CRUBY) harness/string_encoding_check.rb --seed 1 --count 40

# バイト列の String（正しくない UTF-8 のリテラル・ASCII-8BIT）のメソッドのランダムな差分テスト（固定シードの軽い版。Spinel と違う形は
# --cruby-only で CRuby とだけ比べる。docs/decisions/2026-12-24-byte-literals.md）
.PHONY: byte-str-check
byte-str-check: $(LEAN_DEP)
	$(CRUBY) harness/byte_str_check.rb --seed 1 --count 300
	$(CRUBY) harness/byte_str_check.rb --seed 1 --count 300 --cruby-only

# 正規化と書記素のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-22-unicode-normalize.md）
.PHONY: unicode-norm-check
unicode-norm-check: $(LEAN_DEP)
	$(CRUBY) harness/unicode_norm_check.rb --seed 1 --count 250

# Integer の残りのメソッドのランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-13-int-more.md）
.PHONY: int-more-check
int-more-check: $(LEAN_DEP)
	$(CRUBY) harness/int_more_check.rb --seed 1 --count 200

# Integer の問い合わせと割り算の仲間のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-11-int-queries.md）
.PHONY: int-query-check
int-query-check: $(LEAN_DEP)
	$(CRUBY) harness/int_query_check.rb --seed 1 --count 200

# 配列のブロックなしのメソッドの続きのランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-12-array-methods.md）
.PHONY: array-more-check
array-more-check: $(LEAN_DEP)
	$(CRUBY) harness/array_more_check.rb --seed 1 --count 300

# 配列のブロックをとるメソッドの続きのランダムな差分テスト（固定シードの軽い版。Spinel と違う形は --cruby-only で CRuby とだけ比べる。
# docs/decisions/2026-12-12-array-block-methods.md）
.PHONY: array-block-check
array-block-check: $(LEAN_DEP)
	$(CRUBY) harness/array_block_check.rb --seed 1 --count 300
	$(CRUBY) harness/array_block_check.rb --seed 1 --count 200 --cruby-only

# freeze と frozen? のランダムな差分テスト（固定シードの軽い版。Spinel と違う形は --cruby-only で CRuby とだけ比べる。
# docs/decisions/2026-12-22-freeze.md）
.PHONY: instance-exec-check
instance-exec-check: $(LEAN_DEP)
	$(CRUBY) harness/instance_exec_check.rb --seed 1 --count 200
	$(CRUBY) harness/instance_exec_check.rb --seed 2 --count 200 --cruby-only

# `$~` を書くメソッドを、その後の `$~`・`$1` と一緒に使う形のランダムな差分テスト（docs/decisions/2026-12-24-last-match.md）
.PHONY: last-match-check
last-match-check: $(LEAN_DEP)
	$(CRUBY) harness/last_match_check.rb --seed 1 --count 150

# 暗黙に呼ばれるメソッド（to_str・to_ary・method_missing など）を定義したクラスを意味論で動かす読み方の、ランダムな差分テスト
# （CRuby・意味論。docs/decisions/2026-12-29-implicit-names.md）
.PHONY: implicit-name-check
implicit-name-check: $(LEAN_DEP)
	$(CRUBY) harness/implicit_name_check.rb --count 400

# 引数を変換する組み込みのメソッドの表（Eval.lean の implicitTable）の行を1つずつ動かす差分テスト（CRuby・意味論。同上）。
# ふだんは7通りに1通り。表か ast_implicit.rb を変えたら、--every をつけずに全部流す
.PHONY: implicit-table-check
implicit-table-check: $(LEAN_DEP)
	$(CRUBY) harness/implicit_table_check.rb --every 7

# 読めない呼び出しを後に延ばす読み方と、`__method__`・`fail`・`pp`・省いた self・値にしたクラスの allocate などの、ランダムな差分テスト
# （CRuby・意味論。docs/decisions/2026-12-28-late-calls.md）
.PHONY: late-call-check
late-call-check: $(LEAN_DEP)
	$(CRUBY) harness/late_call_check.rb --count 400

# メソッドの値（Method・UnboundMethod）のランダムな差分テスト（docs/decisions/2026-12-25-method-values.md）
.PHONY: method-value-check
method-value-check: $(LEAN_DEP)
	$(CRUBY) harness/method_value_check.rb --seed 1 --count 60

# Enumerator::Chain・Product・`to_enum`・`Enumerator.new` のランダムな差分テスト（docs/decisions/2026-12-29-blockless-enumerable.md）
.PHONY: enum-maker-check
enum-maker-check: $(LEAN_DEP)
	$(CRUBY) harness/enum_maker_check.rb

# ブロックなしのメソッドが返す Enumerator の、CRuby と意味論のランダムな差分テスト（docs/decisions/2026-12-25-stored-enumerators.md・
# 2026-12-29-blockless-enumerable.md）
.PHONY: stored-enum-check
stored-enum-check: $(LEAN_DEP)
	$(CRUBY) harness/stored_enum_check.rb

# String のメソッドの書き換えと、計算で作った文字列を後で書き換える形のランダムな差分テスト（docs/decisions/2026-12-25-string-forms.md）
.PHONY: string-form-check
string-form-check: $(LEAN_DEP)
	$(CRUBY) harness/string_form_check.rb --seed 1 --count 150

# String の同一性と凍結のランダムな差分テスト（docs/decisions/2026-12-25-string-identity.md）
.PHONY: string-identity-check
string-identity-check: $(LEAN_DEP)
	$(CRUBY) harness/string_identity_check.rb --seed 1 --count 160

# オブジェクトの表示・eql?・Hash のキー・つなぐ形のランダムな差分テスト（docs/decisions/2027-01-01-object-show-order-keys.md）
.PHONY: object-key-check
object-key-check: $(LEAN_DEP)
	$(CRUBY) harness/object_key_check.rb --seed 1 --count 200

# ものの同一性・frozen?・encoding・入れ子の == のランダムな差分テスト（docs/decisions/2026-12-27-object-identity.md）
.PHONY: object-identity-check
object-identity-check: $(LEAN_DEP)
	$(CRUBY) harness/object_identity_check.rb --seed 1 --count 40

# proc の return・break と rescue、`&` で渡す値、実行時に決まる名前の to_proc のランダムな差分テスト（docs/decisions/2026-12-25-block-passing.md）
.PHONY: block-passing-check
block-passing-check: $(LEAN_DEP)
	$(CRUBY) harness/block_passing_check.rb --seed 1 --count 200

# 組み込みのメソッドが受け取らない呼び出しのランダムな差分テスト（docs/decisions/2026-12-25-misfit-calls.md）
.PHONY: misfit-call-check
misfit-call-check: $(LEAN_DEP)
	$(CRUBY) harness/misfit_call_check.rb --seed 1 --count 200

# 自分を定義し直すクラスの関数、Proc の写し、自作の merge がある所の Hash#merge のランダムな差分テスト（docs/decisions/2026-12-25-self-redefine.md）
.PHONY: self-redefine-check
self-redefine-check: $(LEAN_DEP)
	$(CRUBY) harness/self_redefine_check.rb --seed 1 --count 120

# 中身のわからない値を `&` で渡す形のランダムな差分テスト（docs/decisions/2026-12-24-block-values.md）
.PHONY: block-value-check
block-value-check: $(LEAN_DEP)
	$(CRUBY) harness/block_value_check.rb --seed 1 --count 240

# `Fiber.new { … Fiber.yield … }` の書き換えのランダムな差分テスト（docs/decisions/2026-12-24-fiber.md）
.PHONY: fiber-check
fiber-check: $(LEAN_DEP)
	$(CRUBY) harness/fiber_check.rb --seed 1 --count 240
	$(CRUBY) harness/fiber_check.rb --seed 1 --count 100 --control

# ファイル・パイプ・ディレクトリ・パスの計算の書き換えのランダムな差分テスト（docs/decisions/2026-12-25-program-files.md）
.PHONY: file-check
file-check: $(LEAN_DEP)
	$(CRUBY) harness/file_check.rb --seed 1 --count 120

# 区切り・標準出力・開き直し・自分のソースなど、ファイルの読み方の残りのランダムな差分テスト（docs/decisions/2026-12-29-file-streams.md）
.PHONY: file-form-check
file-form-check: $(LEAN_DEP)
	$(CRUBY) harness/file_form_check.rb --seed 1 --count 120

# 権限・時刻・umask・リンクの書き換えのランダムな差分テスト（docs/decisions/2026-12-25-file-stat.md）
.PHONY: file-stat-check
file-stat-check: $(LEAN_DEP)
	$(CRUBY) harness/file_stat_check.rb --seed 1 --count 60

# ディレクトリの列挙と、Dir.glob・File.fnmatch の書き換えのランダムな差分テスト（docs/decisions/2026-12-25-directories.md）
.PHONY: directory-check
directory-check: $(LEAN_DEP)
	$(CRUBY) harness/directory_check.rb --seed 1 --count 60

# IO::Buffer の書き換えのランダムな差分テスト（docs/decisions/2026-12-25-io-buffer.md）
.PHONY: io-buffer-check
io-buffer-check: $(LEAN_DEP)
	$(CRUBY) harness/io_buffer_check.rb --seed 1 --count 50

# 同じプログラムの中でつながるソケットの書き換えのランダムな差分テスト（docs/decisions/2026-12-25-program-sockets.md）
.PHONY: socket-check
socket-check: $(LEAN_DEP)
	$(CRUBY) harness/socket_check.rb --seed 1 --count 60

# Thread の書き換えの条件（どの順に切り替わっても結果が同じ）のランダムな検査。切り替わりを乱数で差し込んで何度も動かす（docs/decisions/2026-12-24-thread.md）
.PHONY: thread-check
thread-check: $(LEAN_DEP)
	$(CRUBY) harness/thread_check.rb --seed 1 --count 90 --runs 4

# SizedQueue・ConditionVariable・Monitor と、Queue・Mutex の代わりのクラスのランダムな差分テスト（docs/decisions/2026-12-25-sync-classes.md）
.PHONY: sync-check
sync-check: $(LEAN_DEP)
	$(CRUBY) harness/sync_check.rb --seed 1 --count 40

# 名前が実行時に決まる `send` のランダムな差分テスト（docs/decisions/2026-12-24-runtime-send.md）
.PHONY: runtime-send-check
runtime-send-check: $(LEAN_DEP)
	$(CRUBY) harness/runtime_send_check.rb --seed 1 --count 240

.PHONY: freeze-check
freeze-check: $(LEAN_DEP)
	$(CRUBY) harness/freeze_check.rb --seed 1 --count 200
	$(CRUBY) harness/freeze_check.rb --seed 1 --count 200 --cruby-only

# require_relative で分かれたプログラムを1つの文面にする読み方のランダムな差分テスト（docs/decisions/2026-12-25-required-files.md）
.PHONY: required-files-check
required-files-check: $(LEAN_DEP)
	$(CRUBY) harness/required_files_check.rb --seed 1 --count 500

# 名前のない Struct・Data のランダムな差分テスト（docs/decisions/2026-12-25-anonymous-records.md）
.PHONY: anonymous-record-check
anonymous-record-check: $(LEAN_DEP)
	$(CRUBY) harness/anonymous_record_check.rb --seed 1 --count 200

# 値として使うモジュールのランダムな差分テスト（docs/decisions/2026-12-25-module-values.md）
.PHONY: module-value-check
module-value-check: $(LEAN_DEP)
	$(CRUBY) harness/module_value_check.rb --seed 1 --count 250

# 小さな書き方・トップレベルの define_method・組み込みのクラスの演算子の置き換えなどのランダムな差分テスト（docs/decisions/2026-12-25-plain-forms.md）
.PHONY: constant-block-check
constant-block-check: $(LEAN_DEP)
	$(CRUBY) harness/constant_block_check.rb --seed 1 --count 200

.PHONY: plain-form-check
plain-form-check: $(LEAN_DEP)
	$(CRUBY) harness/plain_form_check.rb --seed 1 --count 200

# 値にしたクラスの定数・どこにもない定数・each のない Enumerable などのランダムな差分テスト（docs/decisions/2026-12-27-class-bodies.md）
.PHONY: class-body-check
class-body-check: $(LEAN_DEP)
	$(CRUBY) harness/class_body_check.rb --seed 1 --count 160

# 入れ子のクラスの名前・モジュールの append_features と initialize・本体の定数の new などのランダムな差分テスト（docs/decisions/2026-12-28-class-body-forms.md）
.PHONY: class-form-check
class-form-check: $(LEAN_DEP)
	$(CRUBY) harness/class_form_check.rb --seed 1 --count 240

# クラス変数、式やループの中の class・def、binding などのランダムな差分テスト（docs/decisions/2026-12-25-class-statements.md）
.PHONY: class-statement-check
class-statement-check: $(LEAN_DEP)
	$(CRUBY) harness/class_statement_check.rb --seed 1 --count 160

# defined?・文面の決まった eval・at_exit・Proc.new(&b)・条件の a..b などのランダムな差分テスト（docs/decisions/2026-12-25-fixed-code.md・2026-12-25-exit-hooks.md）
.PHONY: fixed-code-check
fixed-code-check: $(LEAN_DEP)
	$(CRUBY) harness/fixed_code_check.rb --seed 1 --count 160

# クラスの値に、ブロック・[]・new・members を使う形のランダムな差分テスト（CRuby・Spinel・意味論。docs/decisions/2026-12-25-class-value-calls.md）
.PHONY: class-call-check
class-call-check: $(LEAN_DEP)
	$(CRUBY) harness/class_call_check.rb --seed 1 --count 100

# ないメソッドの呼び出しと respond_to? のランダムな差分テスト（CRuby・Spinel・意味論。docs/decisions/2026-12-25-missing-methods.md）
.PHONY: missing-method-check
missing-method-check: $(LEAN_DEP)
	$(CRUBY) harness/missing_method_check.rb --seed 1 --count 100

# 自作のクラスと Struct のオブジェクトに、CRuby が持つメソッドを呼ぶランダムな差分テスト（CRuby・Spinel・意味論。docs/decisions/2026-12-28-object-methods.md）
.PHONY: object-method-check
object-method-check: $(LEAN_DEP)
	$(CRUBY) harness/object_method_check.rb --seed 1 --count 100

# 数や nil に数でない値を渡す形のランダムな差分テスト（CRuby・Spinel・意味論。docs/decisions/2026-12-25-numeric-edges.md）
.PHONY: numeric-edge-check
numeric-edge-check: $(LEAN_DEP)
	$(CRUBY) harness/numeric_edge_check.rb --seed 1 --count 80

# 桁数・個数・位置に境目の値や Integer でない数を渡す形のランダムな差分テスト（CRuby・Spinel・意味論。docs/decisions/2026-12-26-numeric-methods.md）
.PHONY: numeric-method-check
numeric-method-check: $(LEAN_DEP)
	$(CRUBY) harness/numeric_method_check.rb --seed 1 --count 60

# オブジェクトの並べ替え・inspect・join・Hash のキー・dig のランダムな差分テスト（CRuby・Spinel・意味論。docs/decisions/2026-12-26-object-order.md）
.PHONY: object-order-check
object-order-check: $(LEAN_DEP)
	$(CRUBY) harness/object_order_check.rb --seed 1 --count 80

# 同一性で比べる Set・Set の freeze・Hash をキーにする Hash のランダムな差分テスト（固定シードの軽い版。
# docs/decisions/2026-12-23-set-hash-rest.md）
.PHONY: set-hash-check
set-hash-check: $(LEAN_DEP)
	$(CRUBY) harness/set_hash_check.rb --seed 1 --count 120
	$(CRUBY) harness/set_hash_check.rb --seed 1 --count 120 --cruby-only

# hash・eql?・== を定義したクラスと Struct・Data のオブジェクトを、キーや要素にしたランダムな差分テスト（固定シードの軽い版。
# docs/decisions/2026-12-24-value-object-keys.md）
.PHONY: value-key-check
value-key-check: $(LEAN_DEP)
	$(CRUBY) harness/value_key_check.rb --seed 1 --count 160

# Hash の select! などと Integer#[] の2引数・Range のランダムな差分テスト（固定シードの軽い版。Spinel と違う形は --cruby-only で
# CRuby とだけ比べる。docs/decisions/2026-12-12-hash-bang-dig.md）
.PHONY: hash-bang-check
hash-bang-check: $(LEAN_DEP)
	$(CRUBY) harness/hash_bang_check.rb --seed 1 --count 300
	$(CRUBY) harness/hash_bang_check.rb --seed 1 --count 200 --cruby-only

# Array のメソッドの続きのランダムな差分テスト（固定シードの軽い版。Spinel と違う形は --cruby-only で CRuby とだけ比べる。
# docs/decisions/2026-12-13-array-rest.md）
.PHONY: array-rest-check
array-rest-check: $(LEAN_DEP)
	$(CRUBY) harness/array_rest_check.rb --seed 1 --count 300
	$(CRUBY) harness/array_rest_check.rb --seed 1 --count 200 --cruby-only

# Array と Hash の残りの形（合わない引数・凍結・Array.new・zip・受け手を書き換える ==）のランダムな差分テスト（CRuby・Spinel・意味論。
# docs/decisions/2026-12-29-array-hash-rest.md）
.PHONY: array-hash-rest-check
array-hash-rest-check: $(LEAN_DEP)
	$(CRUBY) harness/array_hash_rest_check.rb --seed 1 --count 120

# Array の cycle・repeated_combination などのランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-15-array-cycle-combination.md）
.PHONY: array-comb-check
array-comb-check: $(LEAN_DEP)
	$(CRUBY) harness/array_comb_check.rb --seed 1 --count 300

# ランダムな引数を渡して起動したときの ARGV の差分テスト（固定シードの軽い版。docs/decisions/2026-12-23-argv-args.md）
.PHONY: argv-check
argv-check: $(LEAN_DEP)
	$(CRUBY) harness/argv_check.rb --seed 1 --count 60

# 本体のある例外クラス・to_ary を定義したクラス・組み込みの == の定義し直しのランダムな差分テスト（固定シードの軽い版。
# docs/decisions/2026-12-24-implicit-conversions.md。coerce・<=>・to_proc・モジュールの inspect は 2026-12-24-implicit-conversions-2.md）
.PHONY: implicit-method-check
implicit-method-check: $(LEAN_DEP)
	$(CRUBY) harness/implicit_method_check.rb --kind answer --seed 1 --count 120
	$(CRUBY) harness/implicit_method_check.rb --kind errors --seed 1 --count 120
	$(CRUBY) harness/implicit_method_check.rb --kind to_ary --seed 1 --count 120
	$(CRUBY) harness/implicit_method_check.rb --kind equal --seed 1 --count 120
	$(CRUBY) harness/implicit_method_check.rb --kind coerce --seed 1 --count 120
	$(CRUBY) harness/implicit_method_check.rb --kind compare --seed 1 --count 120
	$(CRUBY) harness/implicit_method_check.rb --kind to_proc --seed 1 --count 120
	$(CRUBY) harness/implicit_method_check.rb --kind inspect --seed 1 --count 120

# ランダムな標準入力と環境変数を渡して起動したときの差分テスト（固定シードの軽い版。docs/decisions/2026-12-23-stdin-env.md）
.PHONY: input-check
input-check: $(LEAN_DEP)
	$(CRUBY) harness/input_check.rb --seed 1 --count 60

# Integer の Range のメソッドの続きのランダムな差分テスト（固定シードの軽い版。Spinel と違う形は --cruby-only で CRuby とだけ比べる。
# docs/decisions/2026-12-12-range-methods.md）
.PHONY: range-more-check
range-more-check: $(LEAN_DEP)
	$(CRUBY) harness/range_more_check.rb --seed 1 --count 300
	$(CRUBY) harness/range_more_check.rb --seed 1 --count 200 --cruby-only

# Hash のブロックなしのメソッドの続きと nil・true・false の演算のランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-12-hash-methods.md）
.PHONY: hash-more-check
hash-more-check: $(LEAN_DEP)
	$(CRUBY) harness/hash_more_check.rb --seed 1 --count 300

# Hash の Enumerable のメソッドの続きと、Hash が自分で定義するブロックつきのメソッドのランダムな差分テスト（docs/decisions/2026-12-13-hash-enum-methods.md）
.PHONY: hash-enum-check
hash-enum-check: $(LEAN_DEP)
	$(CRUBY) harness/hash_enum_check.rb --seed 1 --count 300
	$(CRUBY) harness/hash_enum_check.rb --seed 1 --count 200 --cruby-only

# String と Symbol の残りのメソッドと引数の形のランダムな差分テスト（CRuby・Spinel・意味論。docs/decisions/2026-12-28-string-symbol-rest.md）
.PHONY: str-sym-check
str-sym-check: $(LEAN_DEP)
	$(CRUBY) harness/str_sym_check.rb --seed 1 --count 100

# String と Symbol の問い合わせと新しい String を返すメソッドのランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-11-string-queries.md）
.PHONY: str-query-check
str-query-check: $(LEAN_DEP)
	$(CRUBY) harness/str_query_check.rb --seed 1 --count 300

# 文字の集合・置き換え・数の読み取りの String のメソッドと書き換える ! のメソッドのランダムな差分テスト（固定シードの軽い版。docs/decisions/2026-12-12-string-edits.md）
.PHONY: str-edit-check
str-edit-check: $(LEAN_DEP)
	$(CRUBY) harness/str_edit_check.rb --seed 1 --count 300

# ブロックをとる String のメソッドのランダムな差分テスト（固定シードの軽い版。Spinel と違う形は --cruby-only で CRuby とだけ比べる。
# docs/decisions/2026-12-12-string-blocks.md）
.PHONY: str-misc-check
str-misc-check: $(LEAN_DEP)
	$(CRUBY) harness/str_misc_check.rb --seed 1 --count 300
	$(CRUBY) harness/str_misc_check.rb --seed 1 --count 200 --cruby-only

.PHONY: str-block-check
str-block-check: $(LEAN_DEP)
	$(CRUBY) harness/str_block_check.rb --seed 1 --count 300
	$(CRUBY) harness/str_block_check.rb --seed 1 --count 200 --cruby-only

# ブロックつきの sort（等しい組のあるものは Spinel と意味論だけ）と、gsub!・2引数の upto の Enumerator のランダムな差分テスト
# （固定シードの軽い版。docs/decisions/2026-12-22-sort-enumerator-rest.md）
.PHONY: sort-enum-check
sort-enum-check: $(LEAN_DEP)
	$(CRUBY) harness/sort_enum_check.rb --seed 1 --count 60

# 実証「Integer#times の裏づけ」（tests/programs/int_times.rb）の差分テスト（固定シードの軽い版）。
# int_times の CRuby・Spinel・意味論の一致と、組み込みの times との一致（docs/decisions/2026-12-02-int-times-demo.md）
.PHONY: int-times-check
int-times-check: $(LEAN_DEP)
	$(CRUBY) harness/int_times_check.rb --seed 1 --count 60

# 実証「暦の往復」（tests/programs/date_jd.rb）の差分テスト（固定シードの軽い版）。
# CRuby・Spinel・意味論の一致と、CRuby の date ライブラリとの一致（docs/decisions/2026-12-02-date-jd-demo.md）
.PHONY: date-jd-check
date-jd-check: $(LEAN_DEP)
	$(CRUBY) harness/date_jd_check.rb --seed 1 --count 200

# 名前を渡す inject と、ブロックなしの find・sort_by などの書き換えの差分テスト（docs/decisions/2026-12-24-inject-names.md）
.PHONY: enum-name-check
enum-name-check: $(LEAN_DEP)
	$(CRUBY) harness/enum_name_check.rb

# 数でない値の sum・オブジェクトを渡す format・同一性で比べる Hash などの書き換えの差分テスト（docs/decisions/2026-12-24-value-ops.md）
.PHONY: value-ops-check
value-ops-check: $(LEAN_DEP)
	$(CRUBY) harness/value_ops_check.rb

# 大きい Rational・無限大や NaN の Complex と、数でない相手との計算のランダムな差分テスト（docs/decisions/2026-12-24-rational-operands.md）
.PHONY: rational-operands-check
rational-operands-check: $(LEAN_DEP)
	$(CRUBY) harness/rational_operands_check.rb --seed 1 --count 200

# 起動を使い回しても、1本ずつ起動したときと結果が同じかの検査（docs/decisions/2026-12-25-warm-same-results.md）
.PHONY: warm-check
warm-check: $(LEAN_DEP)
	$(CRUBY) harness/warm_check.rb

# 64 ビットを超える計算（while の中で増える変数・Rational・rescue）のランダムな差分テスト（docs/decisions/2026-12-25-int-overflow.md）
.PHONY: int-growth-check
int-growth-check: $(LEAN_DEP)
	$(CRUBY) harness/int_growth_check.rb --seed 1 --count 150

# `$!`・引数のない raise・cause の読み替えのランダムな差分テスト（docs/decisions/2026-12-22-exception-cause.md）
.PHONY: exc-cause-check
exc-cause-check: $(LEAN_DEP)
	$(CRUBY) harness/exc_cause_check.rb

# exit・abort と SystemExit のランダムな差分テスト（docs/decisions/2026-12-25-exit.md）
.PHONY: exit-check
exit-check: $(LEAN_DEP)
	$(CRUBY) harness/exit_check.rb --seed 1 --count 160

# 読む前の文面の書き換えの前後が CRuby で同じに動くか（docs/decisions/2026-12-23-source-rewrite.md）。書き換わるものの
# 10 本に1本を動かす。書き換えを変えたら `$CRUBY harness/source_rewrite_check.rb` で全部を動かす
.PHONY: source-rewrite-check
source-rewrite-check:
	$(CRUBY) harness/source_rewrite_check.rb --sample 10

# モジュールの入れ子の書き換えで、定数の行き先が変わらないか（ランダムなプログラムを CRuby で動かす。docs/decisions/2026-12-23-module-rewrite.md）
.PHONY: namespace-check
namespace-check:
	$(CRUBY) harness/namespace_check.rb

# Range・Numeric・BasicObject・String・Array・Hash の継承の書き換えの前後が同じに動くかの、ランダムな差分テスト（docs/decisions/2026-12-24-core-bases.md）
.PHONY: core-base-check
core-base-check:
	$(CRUBY) harness/core_base_check.rb --seed 1 --count 600

# Struct をふつうのクラスに書き換える段の前後が同じに動くか（ランダムなプログラムと tests/programs。docs/decisions/2026-12-25-struct-classes.md）
.PHONY: struct-base-check
struct-base-check:
	$(CRUBY) harness/struct_base_check.rb --kind struct --seed 1 --count 400
	$(CRUBY) harness/struct_base_check.rb --kind data --seed 1 --count 400
	$(CRUBY) harness/source_rewrite_check.rb --structs

# 組み込みのクラスを開く形・継承する形の書き換えで、呼ばれるメソッドが変わらないか（ランダムなプログラムを CRuby で動かす。docs/decisions/2026-12-23-core-class-rewrite.md）
.PHONY: core-class-check
core-class-check:
	$(CRUBY) harness/core_class_check.rb

# 本体のある例外クラス・rescue に書いた式・Array・Hash・String を継承したクラスの書き換え（harness/source_rewrite_error_makers.rb など）で、値と例外が変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-27-core-inheritance.md）
.PHONY: core-inheritance-check
core-inheritance-check: $(LEAN_DEP)
	$(CRUBY) harness/core_inheritance_check.rb --kind makers --count 200
	$(CRUBY) harness/core_inheritance_check.rb --kind rescues --count 200
	$(CRUBY) harness/core_inheritance_check.rb --kind classes --count 200
	$(CRUBY) harness/core_inheritance_check.rb --kind shown --count 200
	$(CRUBY) harness/core_inheritance_check.rb --kind texts --count 200
	$(CRUBY) harness/core_inheritance_check.rb --kind evals --count 200

# `Range#each` の定義し直しなど、組み込みのクラスを開き直す形の書き換え（harness/source_rewrite_range_walk.rb・source_rewrite_core*.rb）で、値と例外が変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-25-range-walk.md）
.PHONY: core-reopen-check
core-reopen-check: $(LEAN_DEP)
	$(CRUBY) harness/core_reopen_check.rb --kind range --count 200
	$(CRUBY) harness/core_reopen_check.rb --kind init --count 200
	$(CRUBY) harness/core_reopen_check.rb --kind members --count 200
	$(CRUBY) harness/core_reopen_check.rb --kind errors --count 200
	$(CRUBY) harness/core_reopen_check.rb --kind shown --count 200
	$(CRUBY) harness/core_inheritance_check.rb --kind texts --count 200
	$(CRUBY) harness/core_reopen_check.rb --kind additions --count 200
	$(CRUBY) harness/core_reopen_check.rb --kind bodies --count 400
	$(CRUBY) harness/core_reopen_check.rb --kind names --count 200
	$(CRUBY) harness/core_reopen_check.rb --kind rest --count 300
	$(CRUBY) harness/core_reopen_check.rb --kind more --count 300

# 条件や式の中の定義し直し・途中の別名・組み込みと同じ名前のトップレベルの def の書き換え（harness/source_rewrite_dynamic_defs.rb など）で、値と例外が変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-24-dynamic-definitions.md）
.PHONY: definition-check
definition-check: $(LEAN_DEP)
	$(CRUBY) harness/definition_check.rb --kind dynamic --count 120
	$(CRUBY) harness/definition_check.rb --kind names --count 120
	$(CRUBY) harness/definition_check.rb --kind records --count 120
	$(CRUBY) harness/definition_check.rb --kind objects --count 120
	$(CRUBY) harness/definition_check.rb --kind forms --count 150
	$(CRUBY) harness/definition_check.rb --kind aliases --count 150

# フックの本体・条件の中の定義・モジュールの値・入れ子の名前を使う演算子（harness/source_rewrite_hook_bodies.rb・source_rewrite_dynamic_defs.rb・source_rewrite_module_values.rb など）の、ランダムな差分テスト（docs/decisions/2026-12-30-hook-and-body-stops.md）
.PHONY: hook-body-check
hook-body-check: $(LEAN_DEP)
	$(CRUBY) harness/hook_body_check.rb --count 400

# クラスの本体とメソッドの定義の残りの形（Struct・Data のクラスの別名・main や1つのオブジェクトのメソッド・可視性など。harness/source_rewrite_record_aliases.rb・source_rewrite_main_methods.rb など）の、ランダムな差分テスト（docs/decisions/2026-12-29-definition-rest.md）
.PHONY: definition-rest-check
definition-rest-check: $(LEAN_DEP)
	$(CRUBY) harness/definition_rest_check.rb --count 400

# 書き換えが置く「対象外」の印を減らした形（組み込みの値のインスタンス変数・クラスを値にした Struct と Data の new・変換のある pack など。harness/source_rewrite_value_ivars.rb・source_rewrite_record_keywords.rb など）の、ランダムな差分テスト（docs/decisions/2026-12-29-mark-stops.md）
.PHONY: mark-stop-check
mark-stop-check: $(LEAN_DEP)
	$(CRUBY) harness/mark_stop_check.rb --count 400

# クラス・モジュールの本体、可視性、自作の new、フックの書き換えをやめる条件の境目の両側（docs/decisions/2026-12-30-class-body-stops.md）の、ランダムな差分テスト
.PHONY: class-stop-check
class-stop-check: $(LEAN_DEP)
	$(CRUBY) harness/class_stop_check.rb --count 400

# 組み込みのクラスの開き直しと継承、変換・演算子の書き換えをやめる条件の境目の両側（docs/decisions/2026-12-30-core-and-conversion-stops.md）の、ランダムな差分テスト
.PHONY: core-stop-check
core-stop-check: $(LEAN_DEP)
	$(CRUBY) harness/core_stop_check.rb --count 400

# 引数の残りの形（`*xs` と `**h`・例外の new・`...`）と自作の freeze を読むのをやめる条件の境目の両側（docs/decisions/2027-01-01-argument-rest-stops.md）の、ランダムな差分テスト
.PHONY: argument-rest-check
argument-rest-check: $(LEAN_DEP)
	$(CRUBY) harness/argument_rest_check.rb --count 400

# ファイル・スレッド・Fiber・ソケット・システムコールの例外と to_enum の書き換えをやめる条件の境目の両側（docs/decisions/2026-12-30-file-thread-block-stops.md）の、ランダムな差分テスト
.PHONY: thread-file-stop-check
thread-file-stop-check: $(LEAN_DEP)
	$(CRUBY) harness/thread_file_stop_check.rb --count 400

# 引数・ブロック・列挙・ファイル・スレッドの書き換えをやめる条件の境目の両側（docs/decisions/2026-12-30-block-and-file-stops.md）の、ランダムな差分テスト
.PHONY: block-stop-check
block-stop-check: $(LEAN_DEP)
	$(CRUBY) harness/block_stop_check.rb --count 400

# 書き換えをやめる条件の境目の両側（組み込みのクラスの開き直し・String の to_ary・クラスの `[]` への `||=`・`method_defined?` の表など。harness/source_rewrite_core.rb・source_rewrite_to_ary.rb・source_rewrite_operators.rb・source_rewrite_lists.rb など）の、ランダムな差分テスト（docs/decisions/2026-12-30-reopen-and-conversion-stops.md）
.PHONY: stop-condition-check
stop-condition-check: $(LEAN_DEP)
	$(CRUBY) harness/stop_condition_check.rb --count 400

# 小さな書き方（値の変わる定数・initialize の途中の return・`$_`・`$VERBOSE`・オブジェクトの extend・後に書いた def の呼び出しなど。harness/source_rewrite_short_forms.rb・source_rewrite_interpreter_globals.rb など）の、ランダムな差分テスト（docs/decisions/2026-12-29-short-forms.md）
.PHONY: short-form-check
short-form-check: $(LEAN_DEP)
	$(CRUBY) harness/short_form_check.rb --count 400

# 呼び出し元がわからない Proc と、`class_eval`・フックの本体の書き換え（harness/source_rewrite_packed_procs.rb・source_rewrite_eval_bodies.rb・source_rewrite_hook_bodies.rb など）で、値と例外が変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-25-packed-procs.md）
.PHONY: eval-body-check
eval-body-check: $(LEAN_DEP)
	$(CRUBY) harness/eval_body_check.rb --kind procs --count 100
	$(CRUBY) harness/eval_body_check.rb --kind bodies --count 100
	$(CRUBY) harness/eval_body_check.rb --kind hooks --count 100

# `&` で渡す Symbol・Method・Hash などの書き換え（harness/source_rewrite_block_arguments.rb）で、値と例外が変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-25-block-arguments.md）
.PHONY: block-argument-check
block-argument-check: $(LEAN_DEP)
	$(CRUBY) harness/block_argument_check.rb --count 100

# 端が数でない Range（オブジェクト・Symbol・同一性のある String・nil..nil など）の書き換え（harness/source_rewrite_range_values.rb）で、値と例外が変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-25-range-values.md）
.PHONY: range-value-check
range-value-check: $(LEAN_DEP)
	$(CRUBY) harness/range_value_check.rb --count 100

# クラス自身の代入のメソッドと、`!`・`!=`・`=~`・クラスの値の演算子の書き換え（harness/source_rewrite_class_writer.rb・source_rewrite_operators.rb）で、値と例外が変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-24-own-operators.md）
.PHONY: own-operator-check
own-operator-check: $(LEAN_DEP)
	$(CRUBY) harness/own_operator_check.rb --kind writers --count 100
	$(CRUBY) harness/own_operator_check.rb --kind operators --count 100
	$(CRUBY) harness/own_operator_check.rb --kind classes --count 100

# `require` の値と、`require "date"` の Date の、ランダムな差分テスト（docs/decisions/2026-12-25-require-date.md）
.PHONY: library-check
library-check: $(LEAN_DEP)
	$(CRUBY) harness/library_check.rb --seed 1 --count 160

# `undef`・`prepend`・`method_missing`・メソッドの一覧の書き換え（harness/source_rewrite_method_table.rb など）の前後が同じに動くかの、ランダムな差分テスト（docs/decisions/2026-12-24-method-table.md）
.PHONY: method-table-check
method-table-check:
	$(CRUBY) harness/method_table_check.rb

# `private`・`protected` などの書き換え（harness/source_rewrite_visibility.rb）の前後が同じに動くかの、ランダムな差分テスト（docs/decisions/2026-12-24-visibility.md）
.PHONY: visibility-check
visibility-check:
	$(CRUBY) harness/visibility_check.rb

# クラスの表を使う読み方（harness/world_reader.rb）の、テストプログラム集とランダムなプログラムでの差分テスト（docs/decisions/2027-01-01-class-world-reader.md）
.PHONY: world-check
world-check: $(LEAN_DEP)
	$(CRUBY) harness/world_check.rb

# クラスが自分で定義する new・allocate の書き換え（harness/source_rewrite_own_new.rb）の前後が同じに動くかの、ランダムな差分テスト（docs/decisions/2026-12-24-own-new.md）
.PHONY: own-new-check
own-new-check:
	$(CRUBY) harness/own_new_check.rb

# `super` の書き換え（harness/source_rewrite_super.rb）の前後が同じに動くかの、ランダムな差分テスト（docs/decisions/2026-12-24-super-inheritance.md）
.PHONY: super-check
super-check:
	$(CRUBY) harness/super_check.rb

# 自作の `===`・Array#pack と unpack・名前を実行時に決める書き方と Hash の既定値を使うプログラムの、CRuby と意味論のランダムな差分テスト
# （docs/decisions/2026-12-24-array-pack.md）
.PHONY: case-eq-check
case-eq-check: $(LEAN_DEP)
	$(CRUBY) harness/case_eq_check.rb

# 組み込みのメソッドがブロックと lambda に値を渡すときの渡し方（harness/source_rewrite_block_delivery.rb・source_rewrite_procs.rb）のランダムな差分テスト（CRuby と意味論。固定シードの軽い版）
.PHONY: block-delivery-check
block-delivery-check: $(LEAN_DEP)
	$(CRUBY) harness/block_delivery_check.rb --count 800

# ブロックの受け渡しの残りの書き換えの、ランダムな差分テスト（CRuby・意味論。docs/decisions/2026-12-27-block-forms.md）
.PHONY: block-form-check
block-form-check: $(LEAN_DEP)
	$(CRUBY) harness/block_form_check.rb

# `M.const_get(name)`・`M.const_defined?(name)` と `o.public_send(:x=, v)` の、ランダムな差分テスト（CRuby・意味論。docs/decisions/2026-12-27-constant-lookups.md）
.PHONY: constant-lookup-check
constant-lookup-check: $(LEAN_DEP)
	$(CRUBY) harness/constant_lookup_check.rb

# 組み込みのクラスとモジュールの名前を書いて呼ぶ形・クラスの木・モジュールの値・RUBY_VERSION などの、ランダムな差分テスト（CRuby・意味論。docs/decisions/2026-12-27-core-calls.md）
.PHONY: core-call-check
core-call-check: $(LEAN_DEP)
	$(CRUBY) harness/core_call_check.rb

# curry・合わない数の引数・後で定義するクラス・`keyword_init: true` の Struct などに渡すキーワードのランダムな差分テスト（docs/decisions/2026-12-28-keyword-forms.md）
.PHONY: keyword-form-check
keyword-form-check: $(LEAN_DEP)
	$(CRUBY) harness/keyword_form_check.rb --seed 1 --count 300

# メソッドとブロックの引数の形の残りの書き換えの、ランダムな差分テスト（CRuby・意味論。docs/decisions/2026-12-27-argument-forms.md）
.PHONY: argument-form-check
argument-form-check: $(LEAN_DEP)
	$(CRUBY) harness/argument_form_check.rb

# 呼び先が文面から決まらないキーワード引数・Data の `**h`・クラスの関数の `&b` の、CRuby と意味論のランダムな差分テスト
# （docs/decisions/2026-12-24-keyword-box.md）
.PHONY: keyword-box-check
keyword-box-check: $(LEAN_DEP)
	$(CRUBY) harness/keyword_box_check.rb

# ブロックを取る組み込みの読み替え（捨てられるブロック・merge・slice_when・`kind.new(…) { … }` など）のランダムな差分テスト
# （docs/decisions/2026-12-24-builtin-blocks.md）
.PHONY: builtin-block-check
builtin-block-check: $(LEAN_DEP)
	$(CRUBY) harness/builtin_block_check.rb

# 意味論の `format` が持たない書式と値を書き換えた関数と、CRuby の format のランダムな差分テスト（docs/decisions/2026-12-25-format-directives.md）
.PHONY: format-directives-check
format-directives-check: $(LEAN_DEP)
	$(CRUBY) harness/format_directives_check.rb

# ふつうのクラス・Struct・Data のオブジェクトの Marshal のランダムな差分テスト（docs/decisions/2026-12-25-marshal-objects.md）
.PHONY: marshal-object-check
marshal-object-check: $(LEAN_DEP)
	$(CRUBY) harness/marshal_object_check.rb

.PHONY: pack-check
pack-check: $(LEAN_DEP)
	$(CRUBY) harness/pack_check.rb

# 組み込みと同じ名前のメソッドを定義したクラスと、coerce・to_ary・to_s の読み替えの、CRuby と意味論のランダムな差分テスト
# （docs/decisions/2026-12-25-own-names.md）
.PHONY: own-name-check
own-name-check: $(LEAN_DEP)
	$(CRUBY) harness/own_name_check.rb

# 組み込みのメソッドに to_int・to_str・to_hash を持つオブジェクトを渡す書き換えの表が、CRuby と一致するかの検査。make check では
# 32 個に1個だけ流す。表を変えたら --part なしで全部流す（docs/decisions/2026-12-25-argument-conversions.md）
.PHONY: convert-check
convert-check: $(LEAN_DEP)
	$(CRUBY) harness/convert_check.rb --part 1/32

# クラスが自分で決める約束ごと（クラス自身の to_hash・`freeze:` を受け取る clone・受け流す method_missing）の読み替えの、
# CRuby と意味論のランダムな差分テスト（docs/decisions/2026-12-25-own-protocols.md）
.PHONY: own-protocol-check
own-protocol-check: $(LEAN_DEP)
	$(CRUBY) harness/own_protocol_check.rb

# `dup`・`clone`・`initialize_copy` の読み替えの、CRuby と意味論のランダムな差分テスト（docs/decisions/2026-12-24-object-copies.md）
.PHONY: copy-check
copy-check: $(LEAN_DEP)
	$(CRUBY) harness/copy_check.rb

# 受け手のない呼び出しとトップレベルの `@x` の読み替えの、CRuby と意味論のランダムな差分テスト（docs/decisions/2026-12-25-bare-calls.md）
.PHONY: bare-call-check
bare-call-check: $(LEAN_DEP)
	$(CRUBY) harness/bare_call_check.rb

# 例外の `e.receiver`・`e.args`・`e.key` と、受け手が持たないメソッドの呼び出しの読み替えの、CRuby と意味論のランダムな差分テスト
# （docs/decisions/2026-12-25-error-fields.md）
.PHONY: error-fields-check
error-fields-check: $(LEAN_DEP)
	$(CRUBY) harness/error_fields_check.rb

# クラスの値への send・include?・大小の比較、initialize の呼び直し、send で呼ぶ Object のメソッドの、CRuby と意味論のランダムな差分テスト
# （docs/decisions/2026-12-31-class-value-send.md）
.PHONY: class-value-check
class-value-check: $(LEAN_DEP)
	$(CRUBY) harness/class_value_check.rb

# Symbol でない札の catch / throw、例外の name、Range の cover?・step・% の、CRuby と意味論のランダムな差分テスト
# （docs/decisions/2026-12-30-exception-range-rest.md）
.PHONY: exception-range-check
exception-range-check: $(LEAN_DEP)
	$(CRUBY) harness/exception_range_check.rb

# 同じ proc { } を2回動かして作った Proc の == と、clamp の端の比べ方の、CRuby と意味論のランダムな差分テスト
# （docs/decisions/2027-01-02-loop-proc-equality.md）
.PHONY: proc-equality-check
proc-equality-check: $(LEAN_DEP)
	$(CRUBY) harness/proc_equality_check.rb

# クラスや名前を実行時に決める呼び出しの書き換え（harness/source_rewrite_kinds.rb・source_rewrite_class_texts.rb・source_rewrite_list_values.rb など）で、値と例外が変わらないかの、ランダムな差分テスト（docs/decisions/2026-12-27-reflection-calls.md）
.PHONY: reflection-call-check
reflection-call-check: $(LEAN_DEP)
	$(CRUBY) harness/reflection_call_check.rb --kind kinds --count 100
	$(CRUBY) harness/reflection_call_check.rb --kind ivars --count 100
	$(CRUBY) harness/reflection_call_check.rb --kind defineds --count 100
	$(CRUBY) harness/reflection_call_check.rb --kind texts --count 100
	$(CRUBY) harness/reflection_call_check.rb --kind lists --count 100
	$(CRUBY) harness/reflection_call_check.rb --kind ids --count 100

.PHONY: reflection-check
reflection-check: $(LEAN_DEP)
	$(CRUBY) harness/reflection_check.rb

# `respond_to?`・`super`・クラス自身のインスタンス変数の読み替えの、CRuby と意味論のランダムな差分テスト（docs/decisions/2026-12-24-respond-to.md）
.PHONY: respond-check
respond-check: $(LEAN_DEP)
	$(CRUBY) harness/respond_check.rb

# 引数の `*xs` の書き換え（harness/source_rewrite_splat.rb）の前後が同じに動くかの、ランダムな差分テスト
.PHONY: splat-check
splat-check:
	$(CRUBY) harness/splat_check.rb

# to_a を定義したクラスがあるときの `[*x]`、組み込みと同じ名前のメソッドの中の super、条件の中で開き直した組み込みのクラスなどの、
# ランダムな差分テスト（docs/decisions/2026-12-25-splat-and-super.md）
.PHONY: splat-super-check
splat-super-check: $(LEAN_DEP)
	$(CRUBY) harness/splat_super_check.rb

# 変数に入れた Lazy・object_id・instance_variables・redo などの小さな書き方のランダムな差分テスト（docs/decisions/2026-12-25-small-forms.md）
.PHONY: small-forms-check
small-forms-check: $(LEAN_DEP)
	$(CRUBY) harness/small_forms_check.rb --seed 1 --count 160

# どの値が出ても同じ結果になる乱数の使い方のランダムな差分テスト（docs/decisions/2026-12-25-random-uses.md）
.PHONY: random-use-check
random-use-check: $(LEAN_DEP)
	$(CRUBY) harness/random_use_check.rb --seed 1 --count 30

# 乱数の値を外から渡す読み方のランダムな差分テスト。本物の CRuby の乱数の値を記録して意味論に渡す（docs/decisions/2026-12-25-random-input.md）
.PHONY: random-value-check
random-value-check: $(LEAN_DEP)
	$(CRUBY) harness/random_value_check.rb --seed 1 --count 60

# 時計の値を外から渡す読み方のランダムな差分テスト。CRuby が読んだ時計の値を記録して意味論に渡す（docs/decisions/2026-12-25-current-time-input.md）
.PHONY: clock-value-check
clock-value-check: $(LEAN_DEP)
	$(CRUBY) harness/clock_value_check.rb --seed 1 --count 40

# 標準出力・標準エラー出力を値として使う形と、`$stdout` を差し替える形のランダムな差分テスト（docs/decisions/2026-12-24-standard-streams.md）
.PHONY: stream-check
stream-check: $(LEAN_DEP)
	$(CRUBY) harness/stream_check.rb --seed 1 --count 160

# Time を継承したクラスと、値として渡す Time のランダムな差分テスト（docs/decisions/2026-12-25-time-classes.md）
.PHONY: time-class-check
time-class-check: $(LEAN_DEP)
	$(CRUBY) harness/time_class_check.rb --seed 1 --count 20

# 代わりのクラスで読む Time（strftime・時差・端数など）のランダムな差分テスト（docs/decisions/2026-12-25-time-values.md）
.PHONY: time-value-check
time-value-check: $(LEAN_DEP)
	$(CRUBY) harness/time_value_check.rb --seed 1 --count 20

# 組み込みのメソッドの呼び出し・多重代入・case などの書き換え（harness/source_rewrite_forms.rb・source_rewrite_dispatch.rb）の前後が同じに動くかの、ランダムな差分テスト
.PHONY: helper-check
helper-check:
	$(CRUBY) harness/helper_check.rb

# 書き換えがいくつも重なるプログラムの、CRuby と意味論のランダムな差分テスト（docs/decisions/2026-12-24-rewrite-mix.md）
.PHONY: rewrite-mix-check
rewrite-mix-check: $(LEAN_DEP)
	$(CRUBY) harness/rewrite_mix_check.rb

# `define_method` を `def` にする書き換え（harness/source_rewrite_define_method.rb）の前後が同じに動くかの、ランダムな差分テスト（docs/decisions/2026-12-24-define-method.md）
.PHONY: define-method-check
define-method-check:
	$(CRUBY) harness/define_method_check.rb

# 引数とブロックの残りの形のランダムな差分テスト（CRuby と意味論。docs/decisions/2026-12-29-block-shapes.md）
.PHONY: block-shape-check
block-shape-check: $(LEAN_DEP)
	$(CRUBY) harness/block_shape_check.rb --count 400

# モジュールの本体の文の書き換え（harness/source_rewrite_bodies.rb）で、動く順と見えるメソッドが変わらないかの、CRuby と意味論のランダムな差分テスト（docs/decisions/2026-12-24-module-body.md）
.PHONY: body-check
body-check: $(LEAN_DEP)
	$(CRUBY) harness/body_check.rb

# 64ビットの境界の Integer を添字・個数・長さ・ずらす幅として渡す式の差分テスト（決まった式 harness/boundary_int_cases.txt と、固定シードの
# ランダムな式。docs/decisions/2026-12-24-boundary-ints.md）
.PHONY: boundary-int-check
boundary-int-check: $(LEAN_DEP)
	$(CRUBY) harness/boundary_int_check.rb --seed 1 --count 300

# 組み込みのメソッドに渡すキーワード引数の書き換え（harness/source_rewrite_builtin_keywords.rb）の前後が同じに動くかの、ランダムな差分テスト
.PHONY: builtin-keyword-check
builtin-keyword-check:
	$(CRUBY) harness/builtin_keyword_check.rb

# 組み込みのメソッドに渡すキーワード引数の残りと、引数の数が合わない呼び出し（harness/source_rewrite_keyword_calls.rb・source_rewrite_counts.rb）の
# ランダムな差分テスト（docs/decisions/2026-12-25-keyword-calls.md）
.PHONY: keyword-call-check
keyword-call-check: $(LEAN_DEP)
	$(CRUBY) harness/keyword_call_check.rb

# ENV を代わりのオブジェクトにする書き換え（harness/source_rewrite_env.rb）のランダムな差分テスト（docs/decisions/2026-12-25-env-object.md）
.PHONY: env-check
env-check: $(LEAN_DEP)
	$(CRUBY) harness/env_check.rb

# ブロックと proc の引数の書き換え（harness/source_rewrite_procs.rb）の前後が同じに動くかの、ランダムな差分テスト
.PHONY: proc-check
proc-check:
	$(CRUBY) harness/proc_check.rb

# 変換と deconstruct_keys を補う書き換え（harness/source_rewrite_fill.rb）のランダムな差分テスト（書き換えの前後を CRuby で動かす。固定シードの軽い版）
.PHONY: fill-check
fill-check:
	$(CRUBY) harness/fill_check.rb

# `Enumerator.new { |y| … }`・`to_enum(:m)`・Enumerable のクラスの each の書き換え（harness/source_rewrite_generators.rb・source_rewrite_enum_for.rb・source_rewrite_enum_each.rb）のランダムな差分テスト（CRuby と意味論。固定シードの軽い版）
.PHONY: generator-check
generator-check: $(LEAN_DEP)
	$(CRUBY) harness/generator_check.rb --count 300
	$(CRUBY) harness/generator_check.rb --kind cursor --count 150
	$(CRUBY) harness/generator_check.rb --kind to_enum --count 300
	$(CRUBY) harness/generator_check.rb --kind each --count 300
	$(CRUBY) harness/generator_check.rb --kind mixin --count 300

# include Enumerable したクラスの each が `yield` の値を使うときの、CRuby と意味論の一致（docs/decisions/2026-12-24-enumerable-block-value.md）
.PHONY: enum-block-value-check
enum-block-value-check: $(LEAN_DEP)
	$(CRUBY) harness/enum_block_value_check.rb

# Float の step の CRuby・Spinel・意味論の一致（docs/decisions/2026-12-02-float-step.md）
.PHONY: float-step-check
float-step-check: $(LEAN_DEP)
	$(CRUBY) harness/float_step_check.rb --seed 1 --count 120

# 組み込みのメソッドに `&:sym` で渡す Symbol の読み替えの差分テスト（docs/decisions/2026-12-08-symbol-block.md）
.PHONY: sym-block-check
sym-block-check: $(LEAN_DEP)
	$(CRUBY) harness/sym_block_check.rb

# 正規表現（Regexp・MatchData・=~・$~ と、正規表現をとる String のメソッド）のランダムな差分テスト（固定シードの軽い版。
# docs/decisions/2026-12-13-regexp.md）
.PHONY: regexp-check
regexp-check: $(LEAN_DEP)
	$(CRUBY) harness/regexp_check.rb --seed 1 --count 120

# `m` のつく `.*` を含む正規表現の、探し始める位置のランダムな差分テスト（CRuby と意味論。docs/decisions/2027-01-01-object-show-order-keys.md）
.PHONY: regexp-lead-check
regexp-lead-check: $(LEAN_DEP)
	$(CRUBY) harness/regexp_lead_check.rb --seed 1 --count 1000

# 正規表現の書き方と ASCII でない文字の、文字クラスの総当たりとランダムな差分テスト（docs/decisions/2026-12-25-regexp-unicode.md）
.PHONY: regexp-syntax-check
regexp-syntax-check: $(LEAN_DEP)
	$(CRUBY) harness/regexp_syntax_check.rb --seed 1 --count 200

# ブロックなしの step が返す ArithmeticSequence の差分テスト（固定シードの軽い版。docs/decisions/2026-12-04-arith-seq.md）
.PHONY: arith-seq-check
arith-seq-check: $(LEAN_DEP)
	$(CRUBY) harness/arith_seq_check.rb --seed 1 --count 150

# 並行する変更がぶつかりにくい形を保っているか（一覧のファイルの並び順、Lean のファイルの見出し、閉じた記録が変わっていないこと。
# docs/decisions/2026-12-06-conflict-free-layout.md）
.PHONY: layout-check
layout-check:
	$(CRUBY) scripts/layout_check.rb

# Spinel への報告候補の下書きの先頭の束が一覧にあり、tests/programs・fuzz.rb が指す下書きがあるか。
# 下書きは非公開の Artifact「Spinel バグ報告の下書き」にあり、SPINEL_BUG_REPORTS にその写しの場所を入れたときだけ調べる
.PHONY: spinel-cache-check
spinel-cache-check:
	$(CRUBY) harness/spinel_cache_check.rb

# AST を読むところを複数のスレッドから同時に呼んでも、結果が変わらないか
.PHONY: ast-threads-check
ast-threads-check:
	$(CRUBY) harness/ast_threads_check.rb

# make local-ci が、make check の通った中身にだけ記録をつけるか（にせの make を使う）
.PHONY: local-ci-check
local-ci-check:
	$(CRUBY) harness/local_ci_check.rb

# マージの直前に流す harness/merge_ready.rb が、読み落としがあるときだけ止まるか（にせの gh を使う）
.PHONY: merge-ready-check
merge-ready-check:
	$(CRUBY) harness/merge_ready_check.rb

# PR で流す検査の選び方（harness/pr_checks.rb）の検査
.PHONY: pr-checks-check
pr-checks-check:
	$(CRUBY) harness/pr_checks_check.rb

.PHONY: reports-check
reports-check:
	$(CRUBY) harness/check_reports.rb

# 意味論をオラクルにした差分テスト（固定シードの軽い版）。既知でない分類が出たら失敗
.PHONY: fuzz-smoke
fuzz-smoke: $(LEAN_DEP)
	$(CRUBY) harness/fuzz.rb --smoke --no-shrink --seed 1 --count 60
	$(CRUBY) harness/fuzz.rb --smoke --no-shrink --seed 7 --count 60 --only 13

# bin/spinelean（spinelean のコマンド）が動くことと、harness/targets.txt の全対象の Specs/<Module>.lean の生成部分
# （全体の出力の定理）がいまの Ruby ファイルから作り直したものと一致することの確認（bin/spinelean specs）。
# tests/spinelean/*.rb は、check が意味論の対象外・fuel 切れを理由と止まった行つきで知らせることの確認（期待する出力は *.check）。
# spinelean の Ruby の外のところをまとめて説明と書き換えの案つきで出すことも確かめる。tests/spinelean/rewrites.rb は、その案で書いた
# プログラムが CRuby・Spinel・意味論で一致することの確認
# 止まった行はメソッドやブロックの中まで出す。harness/locate_check.rb は、場所を探すために印を入れたプログラムが
# tests/programs/*.rb で元と同じに動くことの確認。harness/spinelean_add_check.rb は、add が重すぎる証明を上限で止めて変更を元に戻し
# --by-spec を案内すること、--by-spec で主張だけを作ること、ふつうの add が定理を証明することの確認（終わったら変更を元に戻す）
.PHONY: spinelean-smoke
spinelean-smoke: spinelean-smoke-ro spinelean-specs spinelean-add-check
	@echo "spinelean-smoke: ok"

# 書き換えない部分（check-diff に入れる）
# 外のリポジトリで使うときの bin/spinelean（docs/decisions/2026-12-14-external-project.md）。build/project-check/ の下だけに書く
.PHONY: project-check
project-check: $(LEAN_DEP)
	$(CRUBY) harness/project_check.rb

# gem で入れた bin/spinelean の確認（docs/decisions/2026-12-16-gem.md）。build/gem/ の下だけに書く。
# project-check と同じ lean/ を Lake の path 依存として使うので、並べて流さない
.PHONY: gem-check
gem-check: project-check
	$(CRUBY) harness/gem_check.rb

# リリース用の gem を build/gem/ に作る（作業コピーに変更がなく、HEAD にタグ v<版> があるとき）。push は人が行う
.PHONY: gem
gem:
	$(CRUBY) harness/gem_build.rb

.PHONY: spinelean-smoke-ro
spinelean-smoke-ro: $(LEAN_DEP)
	$(CRUBY) bin/spinelean check tests/programs/sieve.rb > /dev/null
	$(CRUBY) bin/spinelean run tests/programs/sieve.rb > /dev/null
	@mkdir -p build/spinelean
	@for f in tests/spinelean/*.rb; do \
	  out=build/spinelean/$$(basename $$f .rb).check; \
	  ($(CRUBY) bin/spinelean check $$f; echo "exit=$$?") > $$out 2>&1; \
	  diff -u $${f%.rb}.check $$out || exit 1; \
	done
	$(CRUBY) bin/spinelean run tests/spinelean/cruby_out_of_model.rb > /dev/null
	$(CRUBY) bin/spinelean run tests/spinelean/rewrites.rb > /dev/null
	# いまの読み方では動かないファイルは、クラスの表を使う読み方で動かす
	$(CRUBY) bin/spinelean run tests/spinelean/enumerable.rb > build/spinelean/enumerable.run
	grep -q 'クラスの表を使う読み方で動かした' build/spinelean/enumerable.run
	$(CRUBY) harness/locate_check.rb

# Specs/ の生成部分と targets.txt を読む（check-static に入れる）
spinelean-specs: $(LEAN_DEP)
	$(CRUBY) bin/spinelean specs

# add の確認（lean/ と harness/targets.txt を書き換えて戻す。check-add に入れる）
.PHONY: spinelean-add-check
spinelean-add-check: $(LEAN_DEP)
	$(CRUBY) harness/spinelean_add_check.rb

# spinelean がよそのテストのプログラムをどれだけ拾えるか（Spinel のテストと CRuby の bootstraptest。harness/coverage.rb）。
# 数十分かかるので make check には入れない。結果を docs/coverage/ に書く。bootstraptest は CRUBY_BOOTSTRAPTEST に
# CRuby の版のタグのソースの bootstraptest/ を指定する（なければ spinel だけ）
.PHONY: coverage
coverage: $(LEAN_DEP)
	$(CRUBY) harness/coverage.rb spinel --update
	$(if $(CRUBY_BOOTSTRAPTEST),$(CRUBY) harness/coverage.rb bootstrap --update,@echo "coverage: CRUBY_BOOTSTRAPTEST がないので bootstraptest は飛ばしました")

# Spinel の文法要素・組み込みクラスのメソッドごとに、意味論が CRuby と同じ結果を出すかを数える（harness/feature_coverage.rb）。
# 試し書きを千本以上コンパイルするので make check には入れない。結果を docs/coverage/features.md に書く
.PHONY: coverage-features
coverage-features: $(LEAN_DEP)
	$(CRUBY) harness/feature_coverage.rb --update

# docs/coverage/ の Markdown から、Artifact「spinelean の対応状況一覧」が読む JSON を build/coverage-artifact/ に作る
# （harness/coverage_artifact.rb。Artifact に載せる手順はその先頭）。試し書きは動かさないので数秒で終わる
.PHONY: coverage-artifact
coverage-artifact:
	$(CRUBY) harness/coverage_artifact.rb

# GitHub Pages に置く HTML（対応状況の一覧と意味論の読み物）を build/site/ に作る（harness/site.rb。
# 公開は .github/workflows/pages.yml が main への push で行う）。docs/coverage/ と Lean のソースを読むだけなので数秒で終わる
.PHONY: site
site:
	$(CRUBY) harness/site.rb

# Spinel の upstream（matz/spinel の master）をビルドして、reports/ の下書き（SPINEL_BUG_REPORTS）と tests/programs が直ったか・壊れたかを見る。
# make check には入れない（ネットワークと Spinel のビルドが要る）。前回の結果と比べるときは PREVIOUS=path/to/result.json
.PHONY: upstream-check
upstream-check:
	$(CRUBY) harness/upstream_check.rb $(if $(PREVIOUS),--previous $(PREVIOUS))
