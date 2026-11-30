# make check = すべての検査（ローカル実行が基本。GitHub Actions には依存しない）
CRUBY ?= $(shell command -v ruby)

.PHONY: check lean proofs ruby-lean ruby-lean-update harness gen-check fuzz-smoke tla-smoke merge-scope
check: lean proofs ruby-lean harness gen-check fuzz-smoke tla-smoke
	@echo "make check: all ok"

lean:
	cd lean && lake build

proofs: lean
	scripts/check-proofs.sh

# 定理の対象の Ruby ファイル（tests/programs/fib.rb など）から生成した Lean の AST が、いまの Ruby ファイルと一致するか
ruby-lean: lean
	$(CRUBY) harness/ruby_to_lean.rb --check

# Ruby ファイルを変えたら生成し直す（lean/SpinelSem/FromRuby/*.lean）
ruby-lean-update:
	cd lean && lake build spinel-sem
	$(CRUBY) harness/ruby_to_lean.rb

harness: lean
	$(CRUBY) harness/compare.rb

# DSL から生成したコードの検査（Prism 再パースと、モデル / Lean / CRuby / Spinel の比較）
gen-check: lean
	$(CRUBY) harness/gen_check.rb

# 意味論をオラクルにした差分テスト（固定シードの軽い版）。既知でない分類が出たら失敗
fuzz-smoke: lean
	$(CRUBY) harness/fuzz.rb --smoke --no-shrink --seed 1 --count 60

# TLC が固定した jar で動くことの確認（tla/vendor/SHA256SUMS の照合と smoke 仕様）
tla-smoke:
	cd tla/vendor && sha256sum -c SHA256SUMS
	cd tla/vendor/smoke && java -cp "$(TLA2TOOLS)" tlc2.TLC -deadlock -metadir ../../../build/tlc-states -config Smoke.cfg Smoke.tla > ../../../build/tlc-smoke.log 2>&1 || (cat ../../../build/tlc-smoke.log; exit 1)
	@echo "tla-smoke: ok"

# スレッドが自分で PR をマージしてよい範囲かの判定（check には含めない。CLAUDE.md の「Git」節を参照）
merge-scope:
	git fetch -q origin main
	scripts/check-merge-scope.sh origin/main HEAD
