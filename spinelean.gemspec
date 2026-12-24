# frozen_string_literal: true

# spinelean の gem（docs/decisions/2026-12-16-gem.md）。入るのは CLI（bin/spinelean）と、それが読む harness の Ruby だけ。
# Lean の意味論は gem に入れず、使う側のプロジェクトが Lake の git 依存で同じコミット（REVISION）を固定する。
# REVISION は harness/gem_build.rb が作る（make gem）。直接 gem build しない
require_relative "lib/spinelean/version"

Gem::Specification.new do |spec|
  spec.name = "spinelean"
  spec.version = Spinelean::VERSION
  spec.authors = ["kokuyouwind"]
  spec.license = "MIT"
  spec.summary = "Write Lean 4 proofs about Ruby code that runs on CRuby and Spinel (unofficial Spinel tool)"
  spec.description = "spinelean reads a subset of Ruby with Prism, translates it to a Lean 4 semantics, " \
                     "and checks proofs about it. The semantics is cross-checked against CRuby and Spinel by differential tests."
  spec.homepage = "https://github.com/kokuyouwind/spinelean"
  spec.metadata = {
    "source_code_uri" => spec.homepage,
    "changelog_uri" => "#{spec.homepage}/blob/main/CHANGELOG.md",
    "rubygems_mfa_required" => "true"
  }
  spec.required_ruby_version = ">= 4.0"

  # bin/spinelean が require_relative でたどるファイルと、読むデータ（lean-toolchain は init、Eval.lean は予約された名前の一覧）。
  # 足りなければ make check の gem-check（gem を入れて外のプロジェクトを通す）が落ちる
  spec.files = %w[
    REVISION LICENSE THIRD_PARTY_NOTICES.md README.md README.ja.md
    bin/spinelean lib/spinelean/version.rb
    harness/ast.rb harness/ast_block_pass.rb harness/ast_class_body.rb harness/ast_instance_exec.rb harness/ast_pattern.rb harness/ast_regexp.rb harness/core_methods.rb harness/fresh_strings.rb harness/locate.rb harness/program_input.rb harness/runners.rb harness/source_rewrite.rb harness/source_rewrite_bodies.rb harness/source_rewrite_builtin_keywords.rb harness/source_rewrite_core.rb harness/source_rewrite_core_facts.rb harness/source_rewrite_core_singleton.rb harness/source_rewrite_core_subclass.rb harness/source_rewrite_dispatch.rb harness/source_rewrite_enum_for.rb harness/source_rewrite_forms.rb harness/source_rewrite_generators.rb harness/source_rewrite_input.rb harness/source_rewrite_input_pieces.rb harness/source_rewrite_libraries.rb harness/source_rewrite_lists.rb harness/source_rewrite_method_table.rb harness/source_rewrite_methods.rb harness/source_rewrite_missing.rb harness/source_rewrite_missing_flow.rb harness/source_rewrite_modules.rb harness/source_rewrite_namespaces.rb harness/source_rewrite_operators.rb harness/source_rewrite_params.rb harness/source_rewrite_procs.rb harness/source_rewrite_splat.rb harness/source_rewrite_struct_keywords.rb harness/source_rewrite_super.rb harness/source_rewrite_values.rb
    harness/library_sources/json.rb harness/library_sources/monitor.rb harness/library_sources/ostruct.rb harness/library_sources/strscan.rb
    harness/spinelean_hints.rb harness/string_encoding.rb
    lean/lean-toolchain lean/SpinelSem/Eval.lean
  ]
  spec.bindir = "bin"
  spec.executables = ["spinelean"]
  spec.require_paths = ["lib"]
end
