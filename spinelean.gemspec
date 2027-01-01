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

  # Ruby のファイルは、bin/spinelean から require_relative をたどって集める（1行に1つずつ書いた require_relative だけを見る）。
  # ほかは、読むデータ（lean-toolchain は init、Eval.lean は予約された名前の一覧、library_sources は `require` の代わりに入れる定義、
  # world_prelude はクラスの表を使う読み方がプログラムの先頭に足す定義）。
  # 足りなければ make check の gem-check（gem を入れて外のプロジェクトを通す）が落ちる
  ruby_files = ["bin/spinelean"]
  ruby_files.each do |file|
    File.read(File.join(__dir__, file), encoding: "UTF-8").scan(/^require_relative "([^"]+)"$/) do |(name)|
      found = File.expand_path("#{name}.rb", "/#{File.dirname(file)}").delete_prefix("/")
      ruby_files << found unless ruby_files.include?(found)
    end
  end
  spec.files = %w[
    REVISION
    LICENSE
    THIRD_PARTY_NOTICES.md
    README.md
    README.ja.md
    lean/lean-toolchain
    lean/SpinelSem/Eval.lean
    harness/empty_env.rb
  ] + ruby_files.sort + Dir.glob("harness/{library_sources,world_prelude}/*.rb", base: __dir__).sort
  spec.bindir = "bin"
  spec.executables = ["spinelean"]
  spec.require_paths = ["lib"]
end
