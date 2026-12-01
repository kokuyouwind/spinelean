#!/usr/bin/env ruby
# frozen_string_literal: true

# Ruby のファイルを、定理の対象にする Lean の定義（lean/SpinelSem/FromRuby/*.lean）にする。
#
#   ruby harness/ruby_to_lean.rb           # 生成し直して書き込む（make ruby-lean-update）
#   ruby harness/ruby_to_lean.rb --check   # 書き込まずに、コミットされたものと一致するか確かめる（make check）
#
# 経路は差分テストと同じ: Prism → harness/ast.rb（JSON）→ spinel-sem の JSON の読み込み → Lean のソース。
# 証明の対象の AST と、差分テストで CRuby / Spinel と突き合わせる AST が同じものになる。

require "open3"
require_relative "ast"

ROOT = File.expand_path("..", __dir__)
LEAN_SEM = File.join(ROOT, "lean", ".lake", "build", "bin", "spinel-sem")
abort "#{LEAN_SEM} がありません（cd lean && lake build）" unless File.executable?(LEAN_SEM)

# Ruby のファイル => Lean のモジュール名（lean/SpinelSem/FromRuby/<名前>.lean）
TARGETS = {
  "tests/programs/fib.rb" => "Fib",
  "tests/programs/gcd.rb" => "Gcd",
  "tests/programs/prime.rb" => "Prime",
  "tests/programs/collatz.rb" => "Collatz",
  "tests/programs/even_odd.rb" => "EvenOdd",
  "tests/programs/fizzbuzz.rb" => "FizzBuzz",
  "tests/programs/digits_str.rb" => "DigitsStr",
  "tests/programs/palindrome.rb" => "Palindrome",
  "tests/programs/fraction.rb" => "Frac",
  "tests/programs/linked_list.rb" => "LinkedList",
  "tests/programs/binary_search.rb" => "BinarySearch",
  "tests/programs/insertion_sort.rb" => "InsertionSort",
  "tests/programs/stack.rb" => "Stack",
  "tests/programs/bag.rb" => "Bag",
  "tests/programs/stats.rb" => "Stats",
  "tests/programs/newton_sqrt.rb" => "NewtonSqrt",
  "tests/programs/search_break.rb" => "SearchBreak",
  "tests/programs/closure_counter.rb" => "ClosureCounter",
  "tests/programs/angle.rb" => "Angle",
  "tests/programs/calendar.rb" => "Calendar",
  "tests/programs/grades.rb" => "Grades",
  "tests/programs/early_return.rb" => "EarlyReturn",
  "tests/programs/floor_ceil.rb" => "FloorCeil",
  "tests/programs/block_return_search.rb" => "BlockReturnSearch",
  "tests/programs/do_while.rb" => "DoWhile",
  "tests/programs/float_round_digits15.rb" => "FloatRound15",
  "tests/programs/proc_return_guard.rb" => "ProcReturnGuard",
  "tests/programs/tally.rb" => "Tally",
  "tests/programs/enum_stats.rb" => "EnumStats",
  "tests/programs/fold_stats.rb" => "FoldStats",
  "tests/programs/index_stats.rb" => "IndexStats",
  "tests/programs/show_table.rb" => "ShowTable",
}.freeze

check = ARGV.delete("--check")
stale = []

TARGETS.each do |rel, mod|
  json = JSON.generate(SpinelAst.program(File.read(File.join(ROOT, rel)), rel))
  src, err, st = Open3.capture3(LEAN_SEM, "lean-src", mod, rel, stdin_data: json)
  abort "ruby-to-lean: #{rel}: #{err}" unless st.success?
  out = File.join(ROOT, "lean", "SpinelSem", "FromRuby", "#{mod}.lean")
  if check
    current = File.exist?(out) ? File.read(out) : nil
    if current == src
      puts "ruby-to-lean: ok    #{rel} -> #{out.delete_prefix("#{ROOT}/")}"
    else
      puts "ruby-to-lean: STALE #{rel} -> #{out.delete_prefix("#{ROOT}/")}"
      stale << rel
    end
  else
    File.write(out, src)
    puts "ruby-to-lean: wrote #{out.delete_prefix("#{ROOT}/")}"
  end
end

unless stale.empty?
  warn "ruby-to-lean: 生成物が Ruby のファイルと一致しません。make ruby-lean-update で生成し直してください"
  exit 1
end
