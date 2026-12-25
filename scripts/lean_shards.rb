# frozen_string_literal: true

# Lean の全体ビルドを何台かに分ける（docs/decisions/2026-12-25-lean-shards.md。.github/workflows/lean-shards.yml が使う）。
#
#   ruby scripts/lean_shards.rb 台数               … それぞれの台の時間の見込み
#   ruby scripts/lean_shards.rb 台数 番号(0から)   … その台がビルドするモジュールを `lake build` に渡す形（+Mod）で出す
#   ruby scripts/lean_shards.rb 台数 番号 --files  … その台がほかへ渡す成果物（lean/.lake/build からの相対パス）
#   ruby scripts/lean_shards.rb --minutes [コミット] … そのコミットのビルドがあるとき、作り直しにかかる CPU の分（コミットがなければ全部）
#   ruby scripts/lean_shards.rb --times ログ       … lake build のログから、モジュールごとの時間（scripts/lean_times.tsv）を作り直す
#
# ほかのどのモジュールからも import されないモジュールを台に配る。1台は、自分の分がたどる import を全部自分でビルドする。
# 台どうしは何も受け渡さないので、共通の補題は何度もビルドするが、待ち合わせがない。全部の台を合わせると、必ず全部のモジュールになる。
# 時間の表は配り方の目安にだけ使う。古くても、結果は変わらず、台の間の偏りが増えるだけなので、変更のたびには作り直さない。

require "open3"

ROOT = File.expand_path("..", __dir__)
LEAN = File.join(ROOT, "lean")
TIMES = File.join(__dir__, "lean_times.tsv")
USUAL_SECONDS = 4.0 # 表にないモジュール（足したばかりのもの）の時間

if ARGV[0] == "--times"
  found = File.read(ARGV[1], encoding: "UTF-8").scan(/Built (SpinelSem[\w.]*) \(([\d.]+)(ms|s)\)/)
  seconds = found.to_h { |m, n, unit| [m, unit == "ms" ? n.to_f / 1000 : n.to_f] }
  File.write(TIMES, seconds.sort.map { |m, t| "#{m}\t#{t.round(1)}\n" }.join)
  exit
end

def module_name(path) = path.delete_suffix(".lean").tr("/", ".")

IMPORTS = Dir.glob("SpinelSem/**/*.lean", base: LEAN).sort.to_h do |f|
  [module_name(f), File.read(File.join(LEAN, f), encoding: "UTF-8").scan(/^import (SpinelSem\S*)/).flatten]
end
IMPORTS.each_value { |ds| ds.select! { IMPORTS.key?(_1) } }
SECONDS = File.readlines(TIMES, chomp: true).to_h { |l| l.split("\t").then { |m, t| [m, t.to_f] } }
# モジュール → それをビルドするのに要る全モジュール（自分を含む）
CLOSURE = Hash.new { |h, m| h[m] = IMPORTS[m].reduce({ m => true }) { |s, d| s.merge(h[d]) } }

def cost(modules) = modules.sum { SECONDS.fetch(_1, USUAL_SECONDS) }

# そのコミットから変わったファイルと、それを import でたどるモジュール。差を調べられないときは全部
def stale_since(commit)
  out, status = Open3.capture2e("git", "-C", ROOT, "diff", "--name-only", "--no-renames", "#{commit}..HEAD", "--", "lean")
  return IMPORTS.keys unless status.success?

  files = out.lines(chomp: true).map { _1.delete_prefix("lean/") }
  return IMPORTS.keys if files.any? { %w[lean-toolchain lakefile.toml lake-manifest.json].include?(_1) }

  changed = files.map { module_name(_1) }
  IMPORTS.keys.select { |m| changed.any? { CLOSURE[m].key?(_1) } }
end

if ARGV[0] == "--minutes"
  commit = ARGV[1].to_s
  puts (cost(commit.empty? ? IMPORTS.keys : stale_since(commit)) / 60).ceil
  exit
end

Shard = Struct.new(:modules, :leaves)
shards = Array.new(Integer(ARGV[0])) { Shard.new({}, []) }
imported = IMPORTS.values.flatten.to_h { [_1, true] }
IMPORTS.keys.reject { imported[_1] }.sort_by { [-cost(CLOSURE[_1].keys), _1] }.each do |leaf|
  shard = shards.min_by { cost(_1.modules.merge(CLOSURE[leaf]).keys) }
  shard.modules = shard.modules.merge(CLOSURE[leaf])
  shard.leaves << leaf
end

if ARGV[1].nil?
  shards.each_with_index do |s, i|
    puts "#{i}: #{s.leaves.size} 個を指定、#{s.modules.size} 個をビルド、CPU #{(cost(s.modules.keys) / 60).round(1)} 分"
  end
elsif ARGV[2] == "--files"
  # 同じモジュールを何台もビルドするので、番号のいちばん小さい台だけが渡す
  index = Integer(ARGV[1])
  (shards[index].modules.keys - shards.first(index).flat_map { _1.modules.keys }).each do |m|
    path = m.tr(".", "/")
    puts Dir.glob(["lib/lean/#{path}.{olean,ilean,trace}*", "ir/#{path}.{c,setup}*"], base: File.join(LEAN, ".lake/build"))
  end
else
  puts shards[Integer(ARGV[1])].leaves.map { "+#{_1}" }
end
