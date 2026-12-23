# frozen_string_literal: true

# lean/SpinelSem/ の import を、使っているものだけにする（docs/decisions/2026-12-23-min-imports.md）。
#
#   $CRUBY scripts/min_imports.rb            … 減らせる import のあるファイルを並べる
#   $CRUBY scripts/min_imports.rb --update   … 書き換える（このあと lake build で確かめる）
#
# 先に lake build をしておく（使っている定数は、できあがった .olean から調べる。scripts/ImportDeps.lean）。
# import の列が長いと、コアがいくつあっても、その列の順にしかビルドできない。使っていない import を外すと列が短くなる。
# FromRuby/ は生成物なので書き換えない。Specs/ では、bin/spinelean が作る import（SpecSupport と FromRuby.*）を残す。
# できあがった式に残らないもの（構文・マクロ・elab・simproc・属性をつけるだけの行）は、ソースの文字列で調べて import を残す。

require "open3"

Encoding.default_external = Encoding::UTF_8

LEAN = File.expand_path("../lean", __dir__)
Mod = Struct.new(:name, :path, :src, :imports)

mods = Dir.glob("SpinelSem/**/*.lean", base: LEAN).sort.to_h do |rel|
  src = File.read(File.join(LEAN, rel))
  name = rel.delete_suffix(".lean").tr("/", ".")
  [name, Mod.new(name, rel, src, src.scan(/^import (SpinelSem\.\S+)/).flatten)]
end

out, st = Open3.capture2("lake", "env", "lean", "--run", File.expand_path("ImportDeps.lean", __dir__), *mods.keys, chdir: LEAN)
abort "min_imports: 使っている定数を調べられない（先に lake build をする）" unless st.success?
used = Hash.new { |h, k| h[k] = {} }
rfls = {} # rfl で示した等式の名前 => 左辺の定数
out.each_line(chomp: true) do |l|
  a, b, names = l.split("\t")
  a == "rfl" ? rfls[b] = names.to_s.split : used[a][b] = names.split
end

# 式に残らない依存: ほかのファイルが使う構文の語と、属性だけをつけた名前
tokens = mods.transform_values { |m| m.src.scan(/^(?:macro|syntax|elab) "([^"]+)"/).flatten }
simprocs = mods.transform_values { |m| m.src.scan(/^(?:simproc|dsimproc)(?: \[[^\]]*\])? (\S+)/).flatten }
sets = mods.transform_values { |m| m.src.scan(/^(?:register_simp_attr|register_label_attr) (\S+)/).flatten }
tagged = mods.transform_values { |m| m.src.scan(/^attribute \[[^\]]*\] (.*(?:\n  .*)*)/).flatten.flat_map(&:split) }

full = ->(n) { ["SpinelSem.#{n}", n].find { rfls[_1] } }
# rfl で示した等式は、simp が使っても式に残らない。simp の集合に入れたものと、置いてあるファイル
simp_rfls = mods.transform_values do |m|
  names = m.src.scan(/^@\[[^\]]*\b(?:simp|rubym)\b[^\]]*\](?: *\n)? *(?:protected )?theorem (\S+)/).flatten + tagged[m.name]
  names.filter_map(&full).uniq
end
decls = mods.transform_values { |m| m.src.scan(/^(?:@\[[^\]]*\]\s*)?(?:protected )?(?:theorem|def|abbrev) (\S+)/).flatten }
own_rfls = mods.transform_values { |m| m.src.scan(/^(?:@\[[^\]]*\]\s*)?(?:protected )?theorem (\S+)/).flatten.select(&full) }

closure = Hash.new do |h, k|
  h[k] = mods[k].imports.each_with_object({}) { |d, acc| acc[d] = true; acc.merge!(h[d]) }
end
word = ->(src, w) { src.match?(/(?<![\w.])#{Regexp.escape(w)}(?![\w'])/) }
fixed = lambda do |m|
  next m.imports if m.name.start_with?("SpinelSem.FromRuby.")
  # SpecSupport は人が書く仕様の入口。クラスの仕様で使う補題も、ここから届くようにしておく（ほかのプロジェクトの証明も頼っている）
  next ["SpinelSem.ObjectLemmas"] if m.name == "SpinelSem.SpecSupport"
  next ["SpinelSem.RubyM"] if m.name == "SpinelSem.Input" # FromRuby/ は Input か RubyM のどちらか1つだけを import する
  next [] unless m.name.start_with?("SpinelSem.Specs.")

  m.imports.select { |d| d == "SpinelSem.SpecSupport" || d.start_with?("SpinelSem.FromRuby.") }
end
need = mods.transform_values do |m|
  next m.imports if m.name.start_with?("SpinelSem.FromRuby.")

  names = used[m.name].values.flatten.flat_map { |n| [n, n.delete_prefix("SpinelSem.")] }.to_h { |n| [n, true] }
  own = m.src.scan(/^(?:@\[[^\]]*\]\s*)?(?:abbrev|def|inductive|structure) (\S+)/).flatten
  seen = names.merge(own.to_h { |n| ["SpinelSem.#{n}", true] })
  words = m.src.scan(/[\p{L}_][\p{L}\p{N}_.'?!]*/).to_h { |w| [w, true] }
  # example は .olean に残らないので、書いてある名前を見る
  shown = m.src.scan(/^example\b.*?(?=\n\n|\z)/m).join.scan(/[\p{L}_][\p{L}\p{N}_.'?!]*/).to_h { |w| [w.split(".").last, true] }
  opened = m.src.scan(/^open (SpinelSem\.\S+)/).flatten # 使っていなくても、open する名前空間は要る
  # 評価器を開く証明は、match の等式を使い回すために Eval でなく EvalEqns を import する（EvalEqns.lean）
  eqns = closure[m.name]["SpinelSem.EvalEqns"] && used[m.name].key?("SpinelSem.Eval") ? ["SpinelSem.EvalEqns"] : []
  used[m.name].keys | eqns | fixed.(m) | closure[m.name].keys.select do |d|
    opened.include?(d) || simprocs[d].any? ||
      own_rfls[d].any? { |n| words[n] } ||
      simp_rfls[d].any? { |n| rfls[n].all? { |u| seen[u] } } ||
      decls[d].any? { |n| shown[n.split(".").last] } ||
      (tokens[d] + sets[d]).any? { |w| word.(m.src, w.strip) } ||
      tagged[d].any? { |n| names[n] }
  end
end

# 新しい import: ほかの import からたどれるものは書かない
reach = {}
visit = lambda do |k|
  reach[k] ||= need[k].each_with_object({}) { |d, acc| acc[d] = true; acc.merge!(visit.(d)) }
end
changed = 0
mods.each_value do |m|
  want = (need[m.name].reject { |d| need[m.name].any? { |e| e != d && visit.(e)[d] } } | fixed.(m)).sort
  next if want == m.imports.sort

  changed += 1
  puts "#{m.path}: -#{(m.imports - want).join(' ')} +#{(want - m.imports).join(' ')}"
  next unless ARGV.include?("--update")

  rest = m.src.gsub(/^import SpinelSem\.\S+\n/, "")
  File.write(File.join(LEAN, m.path), want.map { |d| "import #{d}\n" }.join + rest)
end
puts "min_imports: #{mods.size} ファイルのうち #{changed} ファイルの import を#{ARGV.include?('--update') ? '書き換えた' : '減らせる'}"
