#!/usr/bin/env ruby
# frozen_string_literal: true

# Ruby のファイルを、定理の対象にする Lean の定義（lean/SpinelSem/FromRuby/*.lean）にする。
#
#   ruby harness/ruby_to_lean.rb           # 生成し直して書き込む（make ruby-lean-update）
#   ruby harness/ruby_to_lean.rb --check   # 書き込まずに、コミットされたものと一致するか確かめる（make check）
#
# 経路は差分テストと同じ: Prism → harness/ast.rb（JSON）→ spinel-sem の JSON の読み込み → Lean のソース。
# 証明の対象の AST と、差分テストで CRuby / Spinel と突き合わせる AST が同じものになる。

Encoding.default_external = Encoding::UTF_8

require_relative "ast"
require_relative "sem_cache"

ROOT = File.expand_path("..", __dir__)
LEAN_SEM = File.join(ROOT, "lean", ".lake", "build", "bin", "spinel-sem")
abort "#{LEAN_SEM} がありません（cd lean && lake build）" unless File.executable?(LEAN_SEM)

# Ruby のファイル => Lean のモジュール名（lean/SpinelSem/FromRuby/<名前>.lean）。一覧は harness/targets.txt（移した）
TARGETS = File.readlines(File.join(ROOT, "harness", "targets.txt"), chomp: true, encoding: "UTF-8")
                .reject { _1.strip.empty? || _1.start_with?("#") }
                .to_h { _1.split(/\s+/).first(2) }.freeze

# `ruby harness/ruby_to_lean.rb [--check] [path ...]` でパスを渡すと、そのファイルだけを扱う（bin/spinelean add が使う）

check = ARGV.delete("--check")
stale = []
only = ARGV.map { File.expand_path(_1).delete_prefix("#{ROOT}/") }
unknown = only - TARGETS.keys
abort "ruby-to-lean: harness/targets.txt にないファイル: #{unknown.join(', ')}" unless unknown.empty?

TARGETS.each do |rel, mod|
  next unless only.empty? || only.include?(rel)

  json = JSON.generate(SpinelAst.program(RequiredFiles.read(File.join(ROOT, rel)), rel), max_nesting: 0)
  src, err, ok = SemCache.run(LEAN_SEM, "lean-src", mod, rel, json)
  abort "ruby-to-lean: #{rel}: #{err}" unless ok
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

# harness/targets.txt にない生成物が残っていないか（全部を確かめるときだけ）。残っていると、どの Ruby のファイルとも
# 照合されない AST についての定理が書けてしまう
if check && only.empty?
  orphans = Dir.children(File.join(ROOT, "lean", "SpinelSem", "FromRuby")).grep(/\.lean\z/).map { _1.delete_suffix(".lean") } - TARGETS.values
  unless orphans.empty?
    warn "ruby-to-lean: harness/targets.txt にない生成物が lean/SpinelSem/FromRuby/ にあります: #{orphans.sort.join(', ')}"
    exit 1
  end
end
