# frozen_string_literal: true

# scripts/StatementDump.lean の出力 2 つを比べる（scripts/statement-diff.sh から呼ぶ）。
#
#   ruby scripts/statement_diff.rb base.tsv new.tsv
#
# 前からある名前の種類・型・定義の値が1つでも変わっていれば、終了ステータスは 1。
# 消えた名前・足した名前・ファイルを移した名前は知らせるだけ（消してよいかは人が判断する）。

Const = Struct.new(:kind, :type, :value, :mod)

def load(path)
  consts = {}
  File.foreach(path, chomp: true, encoding: "UTF-8") do |line|
    kind, name, type, value, mod = line.split("\t")
    raise "#{path}: 読めない行: #{line}" if mod.nil?
    raise "#{path}: 同じ名前が2回出ている: #{name}" if consts.key?(name)

    consts[name] = Const.new(kind, type, value, mod)
  end
  consts
end

def short(name) = name.sub(/\ASpinelSem\./, "")

def show(title, names, limit: 40)
  puts "  #{title}: #{names.size} 個"
  names.first(limit).each { |n| puts "    #{n}" }
  puts "    …（ほか #{names.size - limit} 個）" if names.size > limit
end

abort "使い方: ruby scripts/statement_diff.rb base.tsv new.tsv" unless ARGV.size == 2
base = load(ARGV[0])
new = load(ARGV[1])
both = base.keys.select { |n| new.key?(n) }
removed = (base.keys - new.keys).sort
added = (new.keys - base.keys).sort
kind_changed = both.select { |n| base[n].kind != new[n].kind }.sort
type_changed = both.select { |n| base[n].kind == new[n].kind && base[n].type != new[n].type }.sort
value_changed = both.select { |n| base[n].kind == new[n].kind && base[n].value != new[n].value }.sort
moved = both.select { |n| base[n].mod != new[n].mod }

puts "statement-diff: 前 #{base.size} 個・後 #{new.size} 個（両方にある名前 #{both.size} 個）"
show("種類が変わった名前", kind_changed.map { |n| "#{n}（#{base[n].kind} → #{new[n].kind}）" })
show("型（定理なら主張）が変わった名前", type_changed.map { |n| "#{n}（#{new[n].kind}）" })
show("値が変わった定義", value_changed)
show("消えた名前", removed.map { |n| "#{n}（#{base[n].kind}）" })
puts "  足した名前: #{added.size} 個"
added.group_by { |n| [new[n].mod, new[n].kind] }.sort.each do |(mod, kind), names|
  puts "    #{short(mod)} #{kind} #{names.size}: #{names.map { |n| short(n) }.join(', ')}"
end
puts "  ファイルを移した名前: #{moved.size} 個"

if kind_changed.empty? && type_changed.empty? && value_changed.empty?
  puts "statement-diff: ok（前からある名前の型と定義の値は変わっていません）"
else
  puts "statement-diff: 前からある名前の型か定義の値が変わっています"
  exit 1
end
