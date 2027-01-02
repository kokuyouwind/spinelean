#!/usr/bin/env ruby
# frozen_string_literal: true

# harness/pr_checks.rb の検査: 変えたファイルから選ぶ検査が抜けないことと、表の名前が実物と合うことを確かめる
# （docs/decisions/2026-12-25-check-pr.md）。

require_relative "pr_checks"

makefile = File.read(File.join(PrChecks::ROOT, "Makefile"), encoding: "UTF-8")
GROUPS = %w[check-diff check-static check-multi].to_h { |g| [g, makefile.scan(/^#{g}: (\S+)$/).flatten] }

def names(*files, **opts) = PrChecks.new(files, **opts).then { _1.names(:parallel) + _1.names(:serial) }

def expect(name, ok) = ok ? puts("ok   #{name}") : abort("FAIL #{name}")

def missing(got, want) = want - got

always = names
expect("いつも流すものが実在する", missing(always, GROUPS["check-static"] + PrChecks::ALWAYS).empty?)
expect("文書だけなら、いつも流すものだけ", names("README.md", "docs/roadmap.md").sort == always.sort)
expect("版を変えたら全部", missing(names("lean/lean-toolchain"), GROUPS.values.flatten).empty?)
expect("意味論を変えたら check-diff と check-multi を全部", missing(names("lean/SpinelSem/Eval.lean"), GROUPS["check-diff"] + GROUPS["check-multi"]).empty?)
expect("仕様の証明では、差分テストを足さない", names("lean/SpinelSem/Specs/Fib.lean").sort == always.sort)
expect("実行の手続きを変えたら、使う検査を全部", missing(names("harness/runners.rb"), %w[float-check int-base-check fiber-check]).empty?)
expect("検査のプログラムを変えたら、その検査", (names("harness/fiber_check.rb") - always) == %w[fiber-check])
expect("Makefile の検査の行を変えたら、その検査", (names("Makefile", makefile_diff: "+\t$(CRUBY) harness/fiber_check.rb --count 9\n") - always) == %w[fiber-check])
expect("コマンドを変えたら、コマンドの検査", missing(names("bin/spinelean"), PrChecks::CLI).empty?)

table = PrChecks::READER_CHECKS
expect("表の検査が実在する", (table.values.flatten.uniq - GROUPS.values.flatten).empty?)
expect("表は名前の順", table.keys == table.keys.sort)
gone = table.keys.reject { File.exist?(File.join(PrChecks::ROOT, "harness", _1)) }
expect("表のファイルが実在する#{gone.inspect unless gone.empty?}", gone.empty?)
unread = table.keys.reject { "harness/#{_1}".match?(PrChecks::READER) }
expect("表のファイルは読む側のファイル#{unread.inspect unless unread.empty?}", unread.empty?)
expect("入口を変えただけでは、足さない", names(*PrChecks::ENTRIES).sort == always.sort)
expect("書き換えのファイルなら、表の検査", missing(names("harness/source_rewrite_fibers.rb"), table["source_rewrite_fibers.rb"]).empty?)
expect("表にない書き換えなら、表の検査を全部", missing(names("harness/source_rewrite_not_in_table.rb"), table.values.flatten.uniq).empty?)
puts "pr-checks-check: ok"
