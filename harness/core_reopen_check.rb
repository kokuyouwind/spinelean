# frozen_string_literal: true

# 組み込みのクラスを開き直す形の書き換えのランダムな差分テスト（docs/decisions/2026-12-25-range-walk.md）。
#
# harness/core_reopen_program.rb が作るプログラムを、書き換えの前と後の CRuby と、意味論で動かして、出力を比べる。
#
#   $CRUBY harness/core_reopen_check.rb [--seed N] [--count N] [--kind range|members|init|errors|shown|additions|bodies|names|rest|more]

require "optparse"
require "etc"
require_relative "runners"
require_relative "rewrite_output"
require_relative "semantics_compare"
require_relative "core_reopen_program"
require_relative "core_reopen_forms_program"
require_relative "core_reopen_bodies_program"
require_relative "core_reopen_rest_program"
require_relative "core_reopen_more_program"

KINDS = { "range" => CoreReopenProgram::RangeEach, "init" => CoreReopenProgram::Initializers, "members" => CoreReopenProgram::Members,
          "errors" => CoreReopenProgram::ErrorInits, "shown" => CoreReopenProgram::Shown, "additions" => CoreReopenProgram::Additions,
          "bodies" => CoreReopenProgram::Bodies, "names" => CoreReopenProgram::Names, "rest" => CoreReopenProgram::Rest,
          "more" => CoreReopenProgram::More }.freeze
# 読めない形を多く含むので、書き換えた文面は比べず、読めたものを意味論とだけ比べる
MEANINGS = %w[bodies names rest more].freeze

opts = { seed: 1, count: 600, kind: "range" }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--kind KIND", KINDS.keys) { opts[:kind] = _1 }
end.parse!

make = ->(rng) { KINDS.fetch(opts[:kind]).new(rng).source }
if MEANINGS.include?(opts[:kind])
  SemanticsCompare.run("core-reopen-check（#{opts[:kind]}）", { **opts, jobs: Etc.nprocessors }, least: 12, &make)
else
  rng = Random.new(opts[:seed])
  sources = Array.new(opts[:count]) { make.(rng) }.select { Prism.parse(_1).success? }
  compare_rewrites("core-reopen-check（#{opts[:kind]}）", sources, "--seed #{opts[:seed]}")
end
