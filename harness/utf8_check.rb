# frozen_string_literal: true

# ASCII でない文字（UTF-8）を含む文字列の差分テスト（docs/decisions/2026-12-17-utf8-strings.md）。
#
# tests/utf8_probes/*.txt の1行を1つのプログラムにし、CRuby・Spinel・意味論（CRuby モードと Spinel モード）で動かす。
# 意味論が対象外（LeanOutOfModel）にしたものは数えるだけ。意味論が結果を出して CRuby と違うものがあれば失敗にする
# （意味論が ASCII だけを前提にしたまま残っている所の見つけ方）。Spinel が CRuby と違うものは一覧に出すが、失敗にはしない。
# CRuby の `inspect` はロケールで変わるので、C.UTF-8 で動かす。
#
#   harness/utf8_check.rb [--verbose] [--only N] [--file NAME]（NAME は tests/utf8_probes/NAME.txt だけを読む）

ENV["LC_ALL"] = "C.UTF-8"
require_relative "runners"

verbose = ARGV.delete("--verbose")
only = (i = ARGV.index("--only")) ? Integer(ARGV[i + 1]) : nil
file = (i = ARGV.index("--file")) ? ARGV[i + 1] : "*"

PRELUDE = "s = \"héllo日本\"\nt = \"日\"\na = \"abc\"\n"
probes = Dir[File.join(ROOT, "tests", "utf8_probes", "#{file}.txt")].sort
             .flat_map { |f| File.readlines(f, chomp: true, encoding: "UTF-8") }
             .reject { |l| l.empty? || l.start_with?("#") }
build = File.join(ROOT, "build", "utf8_check")
FileUtils.mkdir_p(build)

counts = Hash.new(0)
wrong = []
spinel_diffs = []
probes.each_with_index do |line, i|
  next if only && only != i
  src = PRELUDE + line + "\n"
  path = File.join(build, "p#{i}.rb")
  File.write(path, src)
  c = run_cruby(path, timeout: 30)
  begin
    json = JSON.generate(SpinelAst.program(src, path))
  rescue SpinelAst::Unsupported => e
    counts[:unread] += 1
    puts "読めない  #{line}  (#{e.message})" if verbose
    next
  end
  sp = run_spinel(path, build, timeout: 60)
  spinel_diffs << [line, c, sp] unless sp.to_h == c.to_h
  %w[cruby spinel].each do |mode|
    l = run_lean(json, mode, timeout: 60)
    expected = mode == "cruby" ? c : sp
    if l.exc == "LeanOutOfModel"
      counts[:"oom_#{mode}"] += 1
      puts "対象外(#{mode})  #{line}" if verbose
    elsif l.to_h == expected.to_h
      counts[:"ok_#{mode}"] += 1
    elsif mode == "spinel" && sp.to_h != c.to_h && l.to_h == c.to_h
      counts[:"spinel_bug"] += 1
    else
      wrong << [mode, line, expected, l]
    end
  end
end

spinel_diffs.each { |line, c, sp| puts "Spinel が CRuby と違う: #{line}\n  CRuby:  #{c.show[0, 200]}\n  Spinel: #{sp.show[0, 200]}" }
wrong.each do |mode, line, e, l|
  puts "utf8-check: 意味論(#{mode}) が違う: #{line}\n  期待: #{e.show[0, 200]}\n  実際: #{l.show[0, 200]}"
end
puts "utf8-check: #{probes.size} 個の式。読めない #{counts[:unread]}、" \
     "一致 cruby #{counts[:ok_cruby]}・spinel #{counts[:ok_spinel]}、" \
     "対象外 cruby #{counts[:oom_cruby]}・spinel #{counts[:oom_spinel]}、" \
     "Spinel だけ違う（意味論は CRuby と一致） #{counts[:spinel_bug]}、意味論が違う #{wrong.size}"
abort "utf8-check: 失敗" unless wrong.empty?
