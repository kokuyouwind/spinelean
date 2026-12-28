# frozen_string_literal: true

# ランダムな標準入力と環境変数を渡して起動したプログラム（docs/decisions/2026-12-23-stdin-env.md）の差分テスト。
#
# 下のプログラムを、同じ入力で CRuby・Spinel・意味論（入力は SpinelAst.with_input で渡す）を動かして比べる。
#   lines    行ごとに読む形: gets・readline・each_line・eof?・readlines・read を混ぜて読み進める
#   files    ARGF と、終わりまで読む形
#   edit     読んだ行を書き換える・凍結を調べる
#   chars    1文字・区切り・段落・上限のバイト数で読む形: getc・readchar・each_char・gets(sep)・gets("")・gets(n)
#   bytes    バイトで読む形: read(n)・getbyte・readbyte・each_byte（文字の途中で止まるものを含む）
#   pieces   上の2つの読み方をランダムに選んで並べたもの（seed で決まる PIECE_PROGRAMS 本）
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
CHARS_READ = <<~'RUBY'
  p $stdin.getc, $stdin.gets(" "), STDIN.gets("b", chomp: true)
  $stdin.each_char do |c|
    p c
    break if c == "\n"
  end
  p $stdin.gets(""), $stdin.eof?, $stdin.gets(4), STDIN.gets(3, chomp: true)
  begin
    p $stdin.readchar, $stdin.readline("a"), $stdin.readline("", chomp: true)
  rescue EOFError => e
    puts e.message
  end
  def upto(x) = $stdin.gets(x)
  p upto("\n\n"), upto(0), upto(2), upto(-1), upto("あ")
  $stdin.each_line("\n", chomp: true) { |l| p l; break if l.size > 2 }
  p $stdin.gets, $stdin.readlines("#", chomp: true), $stdin.gets(nil), $stdin.getc
RUBY
BYTES_READ = <<~'RUBY'
  p $stdin.read(3), $stdin.getc
  def part(n) = $stdin.read(n)
  p part(0), part(1), $stdin.getbyte, STDIN.eof?
  p $stdin.gets, STDIN.read(2)
  $stdin.each_byte do |b|
    print b, " "
    break if b < 64
  end
  begin
    p $stdin.readbyte, STDIN.readchar
    p part(-1)
  rescue EOFError, ArgumentError => e
    puts e.message
  end
  while (s = $stdin.read(4))
    p s, s.size, s.encoding
    break if s.bytesize < 4 || s.getbyte(0) == 10
  end
  p $stdin.read(5), part(nil), part(nil), $stdin.read(1)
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

# 1つの読み方。Spinel が断る STDIN.getbyte と、意味論の対象外の、文字の途中からの区切りの読み（バイトで読むものの後）は書かない
CHAR_PIECES = ["$stdin.getc", "STDIN.getc", "$stdin.gets(' ')", "STDIN.gets('b')", "$stdin.gets('a', chomp: true)", "$stdin.gets(\"\\n\", chomp: true)",
               "$stdin.gets('あ')", "$stdin.gets(\"\\na\")", "$stdin.gets('')", "$stdin.gets('', chomp: true)", "$stdin.gets(1)", "$stdin.gets(3)",
               "$stdin.gets(5, chomp: true)", "$stdin.gets", "$stdin.eof?"].freeze
BYTE_PIECES = ["$stdin.read(1)", "$stdin.read(2)", "STDIN.read(3)", "$stdin.read(7)", "$stdin.getbyte", "$stdin.getc", "$stdin.gets", "$stdin.eof?", "$stdin.read(0)"].freeze
LAST_PIECES = ["$stdin.read", "$stdin.gets(nil)", "$stdin.readlines"].freeze
PIECE_PROGRAMS = 6
pieces = Array.new(PIECE_PROGRAMS) do |i|
  calls = Array.new(12) { (i.even? ? CHAR_PIECES : BYTE_PIECES).sample(random: rng) } + [LAST_PIECES.sample(random: rng)]
  ["pieces#{i}", [calls.map { "p #{_1}\n" }.join, false]]
end.to_h

# 読む長さの終わりが、入力の最後の文字の途中にある形（docs/decisions/2026-12-29-stdin-limit-env-replace.md）
LIMIT_END = [["p $stdin.gets(1)\np $stdin.gets(1)\np $stdin.eof?\np $stdin.gets(5, chomp: true)\np $stdin.read\n", false], "\"é"].freeze

build = File.join(ROOT, "build", "input_check", seed.to_s)
FileUtils.mkdir_p(build)
bad = 0
runs = 0
{ "lines" => [LINES, false], "files" => [FILES, false], "edit" => [EDIT, false], "chars" => [CHARS_READ, false], "bytes" => [BYTES_READ, false], **pieces, "limit_end" => LIMIT_END[0], "env" => [ENVS, true], "env_set" => [ENV_SET, true] }.each do |name, (src, uses_env)|
  path = File.join(build, "#{name}.rb")
  File.write(path, src)
  prog = SpinelAst.program(src, path)
  base = uses_env ? ProgramInput.new(env: {}) : ProgramInput.new
  inputs = [base, *Array.new(count / 5 - 1) { uses_env ? ProgramInput.new(stdin: stdin.call, env: env.call) : ProgramInput.new(stdin: stdin.call) }].uniq
  inputs << ProgramInput.new(stdin: LIMIT_END[1]) if name == "limit_end"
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
