# input: {}
# input: {"args": [".bak"], "random": [0, 0]}
# input: {"args": [".bak"], "random": [2, 1]}
# ディレクトリの中身がどの順で並んでいても、いちばん新しい控えが選ばれる（docs/decisions/2026-12-25-directories.md）
# 仕様の証明: lean/SpinelSem/Specs/NewestBackup.lean
require "tmpdir"

def newest(dir, suffix)
  best = nil
  Dir.each_child(dir) do |name|
    next unless name.end_with?(suffix)
    best = name if best.nil? || name > best
  end
  best
end

if ARGV.empty?
  puts "usage: newest_backup SUFFIX"
else
  Dir.mktmpdir do |dir|
    ["day1.bak", "day2.bak", "day3.txt"].each { |name| File.write(File.join(dir, name), "") }
    puts newest(dir, ARGV[0])
  end
end
