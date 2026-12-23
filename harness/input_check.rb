# frozen_string_literal: true

# ランダムな標準入力と環境変数を渡して起動したプログラム（docs/decisions/2026-12-23-stdin-env.md）の差分テスト。
#
# 下のプログラムを、同じ入力で CRuby・Spinel・意味論（入力は SpinelAst.with_input で渡す）を動かして比べる。
#   lines    行ごとに読む形: gets・readline・each_line・eof?・readlines・read を混ぜて読み進める
#   files    ARGF と、終わりまで読む形
#   edit     読んだ行を書き換える・凍結を調べる
#   env      ENV を読む形: []・fetch・key?・values_at・slice・keys・to_h・map
#   env_set  ENV を書き換える形: []=・store・delete・||=・FrozenError
#
#   harness/input_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/input_check.rb [--seed N] [--count N]"
  end
end

LINES = <<~'RUBY'
  class Reader
    def first = gets
    def rest
      $stdin.each_line do |l|
        next if l == "\n"
        p l
        break if l.size > 4
      end
    end
  end
  r = Reader.new
  p r.first
  p $stdin.eof?
  begin
    p readline, $stdin.readline(chomp: true)
  rescue EOFError => e
    puts e.message
  end
  r.rest
  while (line = gets)
    puts line.chomp.reverse
    break if line.start_with?("a")
  end
  p STDIN.gets(chomp: true)&.size
  p readlines(chomp: true)
  p gets, $stdin.read, STDIN.eof?
RUBY
FILES = <<~'RUBY'
  p ARGF.gets(chomp: true)
  $stdin.each_line(chomp: true) do |l|
    p l
    break if l.empty?
  end
  s = $stdin.read
  p s, s.lines.size
  p $stdin.read, ARGF.readlines
RUBY
EDIT = <<~'RUBY'
  while (line = gets)
    p line.frozen?
    line.chomp!
    line << "!"
    puts line
    break if line.size > 3
  end
  rest = $stdin.readlines
  rest.each { |l| l << "?" }
  p rest
RUBY
ENVS = <<~'RUBY'
  %w[A B NAME].each { |k| p ENV[k], ENV.key?(k), ENV.fetch(k, "none") }
  p ENV["A"], ENV.fetch("B") { 1 + 2 }, ENV.include?("C")
  p ENV.values_at("A", "NAME"), ENV.slice("B", "C")
  p ENV.keys, ENV.values, ENV.size, ENV.empty?, ENV.to_h
  p ENV.map { |k, v| k + v }, ENV.select { |k, v| v.empty? }, ENV.any? { |k, v| k == v }
  begin
    ENV.fetch("NAME")
  rescue KeyError => e
    puts e.message
  end
  puts "#{ENV["A"]}#{$stdin.gets}"
RUBY
ENV_SET = <<~'RUBY'
  s = "x".dup
  p(ENV["A"] = s)
  s << "y"
  p ENV["A"], ENV["A"].frozen?
  ENV["B"] ||= "default"
  ENV.store("NAME", ENV["C"])
  p ENV.delete("C"), ENV.delete("C"), ENV["NAME"]
  begin
    ENV["B"] << "z"
  rescue FrozenError => e
    puts e.message
  end
  h = ENV.to_h
  h["A"] = "other"
  p ENV["A"], ENV.keys
RUBY

rng = Random.new(seed)
CHARS = ["a", "b", " ", "\t", "\r", "あ", "é", "😀", "#", "\"", "\\", "0", "\#{1}", "\0"].freeze
ENDS = ["\n", "\n", "\n", "\r\n", "\n\n", ""].freeze
VALUES = ["", "1", "a b", "あ", "a=b", "x\ny", "\"q\"", "\\", "$A"].freeze
stdin = -> { Array.new(rng.rand(0..8)) { Array.new(rng.rand(0..5)) { CHARS.sample(random: rng) }.join + ENDS.sample(random: rng) }.join }
env = -> { %w[A B C NAME a].sample(rng.rand(0..5), random: rng).to_h { [_1, VALUES.sample(random: rng)] } }

build = File.join(ROOT, "build", "input_check")
FileUtils.mkdir_p(build)
bad = 0
runs = 0
{ "lines" => [LINES, false], "files" => [FILES, false], "edit" => [EDIT, false], "env" => [ENVS, true], "env_set" => [ENV_SET, true] }.each do |name, (src, uses_env)|
  path = File.join(build, "#{name}.rb")
  File.write(path, src)
  prog = SpinelAst.program(src, path)
  base = uses_env ? ProgramInput.new(env: {}) : ProgramInput.new
  inputs = [base, *Array.new(count / 5 - 1) { uses_env ? ProgramInput.new(stdin: stdin.call, env: env.call) : ProgramInput.new(stdin: stdin.call) }].uniq
  inputs.each do |input|
    json = JSON.generate(SpinelAst.with_input(prog, input))
    cruby = run_cruby(path, input:, timeout: 60)
    spinel = run_spinel(path, build, input:, timeout: 60)
    runs += 1
    [["意味論(cruby) と CRuby", cruby, run_lean(json, "cruby", timeout: 60)],
     ["意味論(spinel) と Spinel", spinel, run_lean(json, "spinel", timeout: 60)]].each do |label, expected, actual|
      next if actual.to_h == expected.to_h

      bad += 1
      puts "input-check: #{name} #{input.label}: #{label} が違う:\n  期待: #{expected.show[0, 700]}\n  実際: #{actual.show[0, 700]}"
    end
  end
end
puts "input-check: #{bad.zero? ? 'ok' : "#{bad} 件の不一致"}（#{runs} 通りの入力, seed #{seed}）"
exit(bad.zero? ? 0 : 1)
