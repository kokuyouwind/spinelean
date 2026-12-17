# frozen_string_literal: true

# StringIO（docs/decisions/2026-12-17-stringio.md）のランダムな差分テスト。
#
# ASCII の短い中身の StringIO に、読む・書く・位置を動かす操作をランダムに並べ、値と最後の中身を出すプログラムを作り、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。Spinel と CRuby で違うと分かっている操作
# （閉じた後の読み書き・`truncate` で長くする・256 以上の `putc`・空の文字列の書き込み・引数なしの `StringIO.new`）は作らない。
#
#   harness/stringio_check.rb [--seed N] [--count N]

require_relative "runners"

seed = 1
count = 60
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/stringio_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
word = ->(max, min = 0) { Array.new(rng.rand(min..max)) { ["a", "b", "c", "\n"].sample(random: rng) }.join }
lit = ->(s) { s.inspect }
sep = -> { ["\"\\n\"", "\"b\"", "\"ab\"", "nil"].sample(random: rng) }
op = lambda do
  case rng.rand(22)
  when 0 then "x.gets"
  when 1 then "x.gets(#{sep.call})"
  when 2 then "x.read"
  when 3 then "x.read(#{rng.rand(0..4)})"
  when 4 then "x.getc"
  when 5 then "x.getbyte"
  when 6 then "x.readlines(#{sep.call})"
  when 7 then %w[x.pos x.tell x.lineno x.eof? x.size x.string].sample(random: rng)
  when 8 then "x.rewind"
  when 9 then "x.seek(#{rng.rand(0..9)})"
  when 10 then "(x.pos = #{rng.rand(0..9)})"
  when 11 then "x.write(#{lit.call(word.call(4, 1))})"
  when 12 then "x.write(#{lit.call(word.call(2, 1))}, #{rng.rand(0..99)})"
  when 13 then "x.print(#{lit.call(word.call(3, 1))}, :s)"
  when 14 then "x.puts(#{[lit.call(word.call(3)), '[1, [2, nil]]', ''].sample(random: rng)})"
  when 15 then "(x << #{lit.call(word.call(3, 1))}).pos"
  when 16 then "x.putc(#{[lit.call(word.call(2)), rng.rand(65..90).to_s].sample(random: rng)})"
  when 17 then "x.map { |l| l.size }"
  when 18 then "x.each_line(#{sep.call}) { |l| p l }.lineno"
  when 19 then "begin; x.readline; rescue EOFError => e; e.message; end"
  when 20 then "begin; x.readchar; rescue EOFError => e; e.is_a?(IOError); end"
  else "(x.lineno = #{rng.rand(0..3)})"
  end
end

cases = Array.new(count) do
  ops = Array.new(rng.rand(2..7)) { op.call }
  ops.reject! { |o| o.include?("lineno =") } # Spinel に `lineno=` がない（NoMethodError）
  "s = +#{lit.call(word.call(8))}\nx = StringIO.new(s)\n" + ops.map { |o| "p(#{o})\n" }.join + "p(s)\n"
end
prog = "require \"stringio\"\n" + cases.each_with_index.map { |c, i| "puts \"@#{i}\"\n#{c}" }.join

build = File.join(ROOT, "build", "stringio_check")
FileUtils.mkdir_p(build)
path = File.join(build, "prog.rb")
File.write(path, prog)
json = JSON.generate(SpinelAst.program(prog, path))

ok = true
%w[cruby spinel].each do |mode|
  expected =
    if mode == "cruby"
      c = run_cruby(path, timeout: 60)
      abort "stringio-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
      c
    else
      run_spinel(path, build, timeout: 600)
    end
  actual = run_lean(json, mode, timeout: 600)
  next if actual.to_h == expected.to_h

  ok = false
  puts "stringio-check: 意味論(#{mode}) と #{mode == 'cruby' ? 'CRuby' : 'Spinel'} が違う:\n  期待: #{expected.show[0, 400]}\n  実際: #{actual.show[0, 400]}"
  e = expected.stdout.lines
  a = actual.stdout.lines
  i = e.zip(a).index { |x, y| x != y }
  next unless i

  at = e[0..i].grep(/^@\d+$/).last.to_s.delete("@").to_i
  puts "  最初の違い（#{i + 1} 行目、@#{at}）: 期待 #{e[i]&.strip} 実際 #{a[i]&.strip}\n#{cases[at]}"
end
abort "stringio-check: 失敗" unless ok
puts "stringio-check: ok（#{count} 個のプログラムで CRuby・Spinel と一致）"
