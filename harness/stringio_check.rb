# frozen_string_literal: true

# StringIO（docs/decisions/2026-12-17-stringio.md）のランダムな差分テスト。
#
# ASCII の短い中身の StringIO に、読む・書く・位置を動かす操作をランダムに並べ、値と最後の中身を出すプログラムを作り、
# CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。Spinel と CRuby で違うと分かっている操作
# （`truncate` で長くする・256 以上の `putc`・空の文字列の書き込み・引数なしの `StringIO.new`）は作らない。片側だけ閉じた StringIO への
# 操作と、`gets` などの上限（docs/decisions/2026-12-22-stringio-close-sides.md）も混ぜ、IOError はメッセージを出して続ける。
#
# `--utf8` は中身と書くものに ASCII でない文字（UTF-8）を混ぜ、文字の途中の位置も作る（docs/decisions/2026-12-20-stringio-utf8.md）。
# 書き込みは、前と後ろが文字の境目で切れるときだけ（ほかは中身が壊れた UTF-8 になり意味論の対象外なので、`ok_at` で飛ばす）。
#
#   harness/stringio_check.rb [--seed N] [--count N] [--utf8]

require_relative "runners"

seed = 1
count = 60
utf8 = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--utf8" then utf8 = true
  else abort "usage: harness/stringio_check.rb [--seed N] [--count N] [--utf8]"
  end
end

# ASCII でない文字の inspect は CRuby ではロケールで変わる。意味論は UTF-8 のロケールを写す（harness/utf8_check.rb と同じ）
if utf8
  ENV["LC_ALL"] = "C.UTF-8"
  Encoding.default_external = Encoding::UTF_8
end

rng = Random.new(seed)
letters = utf8 ? ["a", "b", "\n", "\u3042", "\u00e9", "\u{1F600}"] : ["a", "b", "c", "\n"]
word = ->(max, min = 0) { Array.new(rng.rand(min..max)) { letters.sample(random: rng) }.join }
lit = ->(s) { s.inspect }
sep = -> { ["\"\\n\"", "\"b\"", "\"ab\"", "nil", *(utf8 ? [lit.call("\u3042")] : [])].sample(random: rng) }
# 書き込み（`ws` は順に書く String の式の並び）を、--utf8 では文字の境目で切れるときだけにする
guard = ->(ws, call) { utf8 ? "(ok_at(x, #{ws.map { "(#{_1}).to_s.bytesize" }.join(", ")}) ? #{call} : :skip)" : call }
# 文字で読む操作（--utf8 では、位置が文字の途中なら意味論の対象外なので `at_char` で飛ばす）
READS = [0, 1, 2, 4, 6, 17, 18, 19, 20, 22, 24, 25, 26, 30, 31, 32, 34, 35, 36].freeze
# 引数 `(limit)`・`(sep, limit)`
lim = -> { [rng.rand(1..5).to_s, "#{sep.call}, #{[*1..5, -1, "nil"].sample(random: rng)}"].sample(random: rng) }
# 押し戻し（`n` は押し戻すバイト数の式）を、--utf8 では押し戻した前と後ろが文字の境目のときだけにする
unget = ->(n, call) { utf8 ? "(ok_unget(x, #{n}) ? #{call} : :skip)" : call }
op = lambda do
  # 27 から後ろは ungetc・ungetbyte とブロックなしの each_*（docs/decisions/2026-12-21-stringio-unget-enumerator.md）
  # 33 から後ろは docs/decisions/2026-12-22-stringio-close-sides.md
  k = case rng.rand(8)
    when 0, 1 then rng.rand(27..32)
    when 2, 3 then rng.rand(33..37)
    else rng.rand(utf8 ? 27 : 22)
  end
  r = case k
    when 0 then "x.gets"
    when 1 then "x.gets(#{sep.call})"
    when 2 then "x.read"
    # Spinel の `read(n)` は ASCII-8BIT でなく UTF-8 の String を返すので、--utf8 ではバイトを出す
    when 3 then "x.read(#{rng.rand(0..4)})#{utf8 ? "&.bytes" : ""}"
    when 4 then "x.getc"
    when 5 then "x.getbyte"
    when 6 then "x.readlines(#{sep.call})"
    when 7 then %w[x.pos x.tell x.lineno x.eof? x.size x.string].sample(random: rng)
    when 8 then "x.rewind"
    when 9 then "x.seek(#{rng.rand(0..9)})"
    when 10 then "(x.pos = #{rng.rand(0..9)})"
    when 11 then (w = lit.call(word.call(4, 1)); guard.call([w], "x.write(#{w})"))
    when 12 then (w = lit.call(word.call(2, 1)); n = rng.rand(0..99); guard.call([w, n.to_s.inspect], "x.write(#{w}, #{n})"))
    when 13 then (w = lit.call(word.call(3, 1)); guard.call([w, "\"s\""], "x.print(#{w}, :s)"))
    when 14 then (w = [lit.call(word.call(3)), '[1, [2, nil]]', ''].sample(random: rng)
                guard.call([w == "" ? "\"\\n\"" : w == "[1, [2, nil]]" ? "\"1\\n2\\n\\n\"" : "#{w}.end_with?(\"\\n\") ? #{w} : #{w} + \"\\n\""], "x.puts(#{w})"))
    when 15 then (w = lit.call(word.call(3, 1)); guard.call([w], "(x << #{w}).pos"))
    when 16 then (w = [lit.call(word.call(2)), rng.rand(65..90).to_s].sample(random: rng)
                guard.call([w.start_with?("\"") ? "#{w}[0, 1]" : "#{w}.chr"], "x.putc(#{w})"))
    when 17 then "x.map { |l| l.size }"
    when 18 then "x.each_line(#{sep.call}) { |l| p l }.lineno"
    when 19 then "begin; x.readline; rescue EOFError => e; e.message; end"
    when 20 then "begin; x.readchar; rescue EOFError => e; e.is_a?(IOError); end"
    when 21 then "(x.lineno = #{rng.rand(0..3)})"
    when 22 then "x.each_char { |c| p c }.pos"
    when 23 then (wh = rng.rand(0..2); "x.seek(#{wh.zero? ? rng.rand(0..9) : rng.rand(0..3)}, #{wh})")
  # 意味論の正規表現は ASCII でない文字を含む String に当てられないので、--utf8 では String（`==`）で選ぶ
    when 24 then "x.grep(#{[*(utf8 ? [] : ['/a/']), '"b\n"', lit.call("\u3042\n")].sample(random: rng)})"
    when 25 then "x.lazy.map { |l| l.bytesize }.first(#{rng.rand(0..2)})"
    when 26 then "x.grep_v(#{utf8 ? '"b\n"' : '/b/'}) { |l| l.size }"
    when 27 then (w = lit.call(word.call(3, 1)); unget.call("#{w}.bytesize", "x.ungetc(#{w})"))
    when 28 then (n = [rng.rand(65..90), rng.rand(0..127)].sample(random: rng); unget.call("1", "x.ungetc(#{n})"))
    when 29 then (w = [lit.call(word.call(2, 1)), rng.rand(0..127).to_s].sample(random: rng)
                unget.call(w.start_with?("\"") ? "#{w}.bytesize" : "1", "x.ungetbyte(#{w})"))
    when 30 then ["x.each_char.map { |c| c.bytesize }", "x.each_char.with_index.to_a"].sample(random: rng)
    when 31 then "x.each_line(#{sep.call}).to_a"
    when 32 then ["x.each_codepoint.to_a", "x.each_byte.to_a"].sample(random: rng)
    when 33 then %w[x.close_read x.close_write x.closed? x.closed_read? x.closed_write?].sample(random: rng)
    when 34 then "x.#{%w[gets readlines].sample(random: rng)}(#{lim.call})"
    when 35 then (a = [sep.call, lim.call].sample(random: rng)
                ["x.to_a(#{a})", "x.each_entry(#{a}).to_a", "x.each_with_index(#{a}).to_a", "x.reverse_each(#{a}).to_a",
                 "x.each_line(#{a}) { |l| p l }.pos", "x.each_with_index(#{a}) { |l, i| p l; p i }.pos",
                 "x.reverse_each(#{a}) { |l| p l }.pos", "x.to_h(#{a}) { |l| [l, l.bytesize] }"].sample(random: rng))
    when 36 then "x.each_char { |c| x.close_read if c == \"b\" }.pos"
    else (n = utf8 ? [0xe9, 0x3042, 0x1F600, 0x80, 0x7ff, 0x800, 0xffff, 0x10000].sample(random: rng) : rng.rand(97..99)
          unget.call(n.chr(Encoding::UTF_8).bytesize.to_s, "x.ungetc(#{n})"))
  end
  utf8 && READS.include?(k) ? "(at_char(x) ? #{r} : :mid)" : r
end

cases = Array.new(count) do
  ops = Array.new(rng.rand(2..7)) { op.call }
  ops.reject! { |o| o.include?("lineno =") } # Spinel に `lineno=` がない（NoMethodError）
  # binmode のあとは書き込みが意味論の対象外なので、最後の操作にだけ置く（ASCII でない中身を読むのも対象外なので --utf8 では置かない）
  # 書く側だけ閉じた後の binmode も意味論の対象外なので、`close_write` があれば置かない
  ops << "x.binmode.read" if !utf8 && rng.rand(5).zero? && !ops.include?("x.close_write")
  "s = +#{lit.call(word.call(8))}\nx = StringIO.new(s)\n" + 
    ops.map { |o| "begin\n  p(#{o})\nrescue EOFError => e\n  puts \"EOFError: \" + e.message\nrescue IOError => e\n  puts \"IOError: \" + e.message\nend\n" }.join + "p(s)\n"
end
# 書く位置と、順に書いたそれぞれの後ろが、中身の終わりの後か文字の境目か（--utf8 の書き込みの前に呼ぶ）
OK_AT = <<~RUBY
  def ok_at(x, *ns)
    s = x.string
    q = x.pos
    ok = q >= s.bytesize || s.byteslice(0, q).valid_encoding?
    ns.each do |n|
      q += n
      ok = false unless q >= s.bytesize || s.byteslice(0, q).valid_encoding?
    end
    ok
  end
  def at_char(x)
    x.pos >= x.string.bytesize || x.string.byteslice(0, x.pos).valid_encoding?
  end
  def at_byte(s, i)
    i >= s.bytesize || s.byteslice(0, i).valid_encoding?
  end
  def ok_unget(x, n)
    at_byte(x.string, x.pos) && (n > x.pos || at_byte(x.string, x.pos - n))
  end
RUBY
prog = "require \"stringio\"\n" + (utf8 ? OK_AT : "") + cases.each_with_index.map { |c, i| "puts \"@#{i}\"\n#{c}" }.join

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
