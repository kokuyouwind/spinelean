# frozen_string_literal: true

# 起動を使い回す流し方（harness/warm.rb）が、1本ずつ起動したときと同じ結果を出すかの検査（make check の warm-check）。
# 前のプログラムや起動の仕方が残りやすい形を、同じ CRuby に続けて渡す。見つけた違いはここに足す

require "tmpdir"
require_relative "runners"

PROGRAMS = {
  "exit_status" => "exit 3",
  "folder" => "puts Dir.pwd, File.exist?(\"here\")",
  "child_status" => "p $?",
  "redefine" => "class Integer; def +(o) = 7; end\n$x = 1\np 1 + 1",
  "redefined" => "p 1 + 1, $x",
  "seed" => "srand(5)\np rand(100)",
  "locale" => "p [\"120円\"], Encoding.default_external",
  "exit_152" => "puts 1\nexit! 152",
  "loop" => "puts 1\nSTDOUT.flush\nloop { }",
  "quiet_loop" => "loop { }",
  "sleep" => "sleep",
  "killed" => "Process.kill(:KILL, $$)",
  "raise" => "raise ArgumentError, \"x\"",
  "backtrace" => "def f = raise(\"x\")\nbegin\n  f\nrescue => e\n  puts e.backtrace\nend",
  "constants" => "class C; SO_FAR = 1; A = 2; end\np C.constants, C.new.methods.size",
  "switches" => "#!/usr/bin/env ruby -l\nputs 1"
}.freeze
TIMEOUTS = %w[loop quiet_loop sleep].freeze

def results(files, warm)
  ENV["WARM"] = warm
  # 作業フォルダを移ってから呼ぶ検査がある（待たせている CRuby は、起動したときのフォルダにいる）
  got = files.to_h { |name, file| [name, Dir.chdir(name == "folder" ? File.dirname(file) : ROOT) { run_cruby(file, timeout: TIMEOUTS.include?(name) ? 1 : 20) }.to_h] }
  # CPU 時間と経過時間のどちらの上限に先に当たるかは混み具合で変わり、終了ステータスだけが違う（time_limit.rb）
  got.transform_values { |r| r[:exc] == "Timeout" ? r.except(:status) : r }
end

Dir.mktmpdir do |dir|
  files = PROGRAMS.to_h { |name, src| [name, File.join(dir, "#{name}.rb").tap { File.write(_1, src) }] }
  # 親のロケールが違っても、結果は変わらない
  ENV["LC_ALL"] = "C"
  want = results(files, "0")
  got = results(files, nil)
  wrong = files.keys.reject { want[_1] == got[_1] }
  wrong.each { puts "warm-check: #{_1}: 1本ずつ #{want[_1]}、使い回し #{got[_1]}" }
  late = TIMEOUTS.reject { want[_1][:exc] == "Timeout" }
  abort "warm-check: 違うもの #{wrong.size} 本、時間切れにならないもの #{late}" unless wrong.empty? && late.empty?
  puts "warm-check: #{files.size} 本、全部同じ"
end
