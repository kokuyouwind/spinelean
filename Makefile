# make check = すべての検査（ローカル実行が基本。GitHub Actions には依存しない）
CRUBY ?= $(shell command -v ruby)

.PHONY: check check-diff check-add check-static spinelean-smoke-ro spinelean-add-check upstream-check coverage arith-seq-check format-check float-step-check int-base-check int-times-check date-jd-check reports-check lean proofs tables-check ruby-lean ruby-lean-update harness gen-check float-check fuzz-smoke tla-smoke spinelean-smoke
# 全体の所要時間を ツールの時間制限（30分）に収めるため、重い検査を2組に分けて並べて流す（docs/decisions/2026-12-05-check-time.md）。
#   check-diff … ビルド済みの spinel-sem と tests/ だけを読む差分テスト（リポジトリのソースを書き換えない）
#   check-add  … bin/spinelean add の確認。lean/ と harness/targets.txt を書き換えて戻すので、ソースを読む検査（check-static）とは重ならない
# 2組は並べて流し、終わってから check-static を流す。LEAN_DEP を空にするのは、子の make が lake build を二重に走らせないため
LEAN_DEP ?= lean
check: $(LEAN_DEP)
	$(MAKE) --no-print-directory -O -j2 LEAN_DEP= check-diff check-add
	$(MAKE) --no-print-directory LEAN_DEP= check-static
	@echo "make check: all ok"

check-diff: harness gen-check float-check float-step-check arith-seq-check format-check fuzz-smoke spinelean-smoke-ro int-base-check int-times-check date-jd-check
check-add: spinelean-add-check
check-static: proofs tables-check ruby-lean spinelean-specs tla-smoke reports-check

lean:
	cd lean && lake build

# 証明のルールの検査: 禁止語、全ファイルの全定数の公理と凍結した主張の定理（scripts/AxiomAudit.lean）
proofs: $(LEAN_DEP)
	scripts/check-proofs.sh

# 手で写している表の照合: harness/core_methods.rb（CRuby の組み込みのクラスのメソッド名）と固定した CRuby、
# harness/ast.rb の「意味論と同じ並び」の表と意味論（docs/decisions/2026-12-04-receiverless-calls.md）
tables-check: $(LEAN_DEP)
	$(CRUBY) harness/tables_check.rb

# 定理の対象の Ruby ファイル（tests/programs/fib.rb など）から生成した Lean の AST が、いまの Ruby ファイルと一致するか
ruby-lean: $(LEAN_DEP)
	$(CRUBY) harness/ruby_to_lean.rb --check

# Ruby ファイルを変えたら生成し直す（lean/SpinelSem/FromRuby/*.lean）
ruby-lean-update:
	cd lean && lake build spinel-sem
	$(CRUBY) harness/ruby_to_lean.rb

harness: $(LEAN_DEP)
	$(CRUBY) harness/compare.rb

# DSL から生成したコードの検査（Prism 再パースと、モデル / Lean / CRuby / Spinel の比較）
gen-check: $(LEAN_DEP)
	$(CRUBY) harness/gen_check.rb

# Float の差分テスト（ランダムな倍精度の値と演算。固定シードの軽い版。docs/decisions/2026-11-30-float.md）
float-check: $(LEAN_DEP)
	$(CRUBY) harness/float_check.rb --seed 1 --lines 400 --files 3

# format・String#%・print の差分テスト（ランダムな書式と値。固定シードの軽い版。段階49。docs/decisions/2026-12-03-format-print.md）
format-check: $(LEAN_DEP)
	$(CRUBY) harness/format_check.rb --seed 1 --lines 300 --files 2

# 実証「to_s と to_i の往復」（tests/programs/int_base.rb）の差分テスト（固定シードの軽い版）。
# CRuby・Spinel・意味論の一致と、CRuby・Spinel で組み込みの to_s(base)・to_i(base) との一致（docs/decisions/2026-12-02-int-base-demo.md）
int-base-check: $(LEAN_DEP)
	$(CRUBY) harness/int_base_check.rb --seed 1 --count 300

# 実証「Integer#times の裏づけ」（tests/programs/int_times.rb）の差分テスト（固定シードの軽い版）。
# int_times の CRuby・Spinel・意味論の一致と、組み込みの times との一致（docs/decisions/2026-12-02-int-times-demo.md）
int-times-check: $(LEAN_DEP)
	$(CRUBY) harness/int_times_check.rb --seed 1 --count 60

# 実証「暦の往復」（tests/programs/date_jd.rb）の差分テスト（固定シードの軽い版）。
# CRuby・Spinel・意味論の一致と、CRuby の date ライブラリとの一致（docs/decisions/2026-12-02-date-jd-demo.md）
date-jd-check: $(LEAN_DEP)
	$(CRUBY) harness/date_jd_check.rb --seed 1 --count 200

# Float の step の CRuby・Spinel・意味論の一致（段階47。docs/decisions/2026-12-02-float-step.md）
float-step-check: $(LEAN_DEP)
	$(CRUBY) harness/float_step_check.rb --seed 1 --count 120

# ブロックなしの step が返す ArithmeticSequence の差分テスト（固定シードの軽い版。段階81。docs/decisions/2026-12-04-arith-seq.md）
arith-seq-check: $(LEAN_DEP)
	$(CRUBY) harness/arith_seq_check.rb --seed 1 --count 150

# reports/ の下書きが reports/README.md の一覧に1つずつ載っているか（段階37）
reports-check:
	$(CRUBY) harness/check_reports.rb

# 意味論をオラクルにした差分テスト（固定シードの軽い版）。既知でない分類が出たら失敗
fuzz-smoke: $(LEAN_DEP)
	$(CRUBY) harness/fuzz.rb --smoke --no-shrink --seed 1 --count 60

# bin/spinelean（spinelean のコマンド。段階22）が動くことと、harness/targets.txt の全対象の Specs/<Module>.lean の生成部分
# （全体の出力の定理）がいまの Ruby ファイルから作り直したものと一致することの確認（bin/spinelean specs。段階25）。
# tests/spinelean/*.rb は、check が意味論の対象外・fuel 切れを理由と止まった行つきで知らせることの確認（段階23。期待する出力は *.check）。
# 段階33 から、spinelean の Ruby の外のところをまとめて説明と書き換えの案つきで出すことも確かめる。tests/spinelean/rewrites.rb は、その案で書いた
# プログラムが CRuby・Spinel・意味論で一致することの確認
# 段階24 から止まった行はメソッドやブロックの中まで出す。harness/locate_check.rb は、場所を探すために印を入れたプログラムが
# tests/programs/*.rb で元と同じに動くことの確認。harness/spinelean_add_check.rb は、add が重すぎる証明を上限で止めて変更を元に戻し
# --by-spec を案内すること、--by-spec で主張だけを作ること、ふつうの add が定理を証明することの確認（段階26。終わったら変更を元に戻す）
spinelean-smoke: spinelean-smoke-ro spinelean-specs spinelean-add-check
	@echo "spinelean-smoke: ok"

# 書き換えない部分（check-diff に入れる）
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
	$(CRUBY) harness/locate_check.rb

# Specs/ の生成部分と targets.txt を読む（check-static に入れる）
spinelean-specs: $(LEAN_DEP)
	$(CRUBY) bin/spinelean specs

# add の確認（lean/ と harness/targets.txt を書き換えて戻す。check-add に入れる）
spinelean-add-check: $(LEAN_DEP)
	$(CRUBY) harness/spinelean_add_check.rb

# TLC が固定した jar で動くことの確認（tla/vendor/SHA256SUMS の照合と smoke 仕様）
tla-smoke:
	cd tla/vendor && sha256sum -c SHA256SUMS
	cd tla/vendor/smoke && java -cp "$(TLA2TOOLS)" tlc2.TLC -deadlock -metadir ../../../build/tlc-states -config Smoke.cfg Smoke.tla > ../../../build/tlc-smoke.log 2>&1 || (cat ../../../build/tlc-smoke.log; exit 1)
	@echo "tla-smoke: ok"

# spinelean がよそのテストのプログラムをどれだけ拾えるか（Spinel のテストと CRuby の bootstraptest。harness/coverage.rb）。
# 数十分かかるので make check には入れない。結果を docs/coverage/ に書く。bootstraptest は CRUBY_BOOTSTRAPTEST に
# CRuby の版のタグのソースの bootstraptest/ を指定する（なければ spinel だけ）
coverage: $(LEAN_DEP)
	$(CRUBY) harness/coverage.rb spinel --update
	$(if $(CRUBY_BOOTSTRAPTEST),$(CRUBY) harness/coverage.rb bootstrap --update,@echo "coverage: CRUBY_BOOTSTRAPTEST がないので bootstraptest は飛ばしました")

# Spinel の upstream（matz/spinel の master）をビルドして、reports/ の下書きと tests/programs が直ったか・壊れたかを見る。
# make check には入れない（ネットワークと Spinel のビルドが要る）。前回の結果と比べるときは PREVIOUS=path/to/result.json
upstream-check:
	$(CRUBY) harness/upstream_check.rb $(if $(PREVIOUS),--previous $(PREVIOUS))
