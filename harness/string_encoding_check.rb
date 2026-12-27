# frozen_string_literal: true

# `x.encoding` の読み方（harness/string_encoding.rb、docs/decisions/2026-12-23-string-encoding.md）の検査。
#
#   --table     解析が持つメソッドの表（KEEPS・TAKES_ASCII・KEEPS_ASCII・PLAIN）を、CRuby で受け手と引数を総当たりして確かめる
#   --analysis  ランダムなプログラムで、解析が言い切った encoding が CRuby の実行結果と同じかを確かめる
#               （CRuby だけなので数を多くできる）。抜け道を手で書いた tests/string_encoding/cases.rb も通す
#   （なし）     ランダムなプログラムで、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる
#
#   harness/string_encoding_check.rb [--table | --analysis] [--seed N] [--count N]

ENV["LC_ALL"] = "C.UTF-8"
Encoding.default_external = Encoding::UTF_8
require "set"
require "stringio"
require "timeout"
require_relative "string_encoding"

mode = :compare
seed = 1
count = 40
args = ARGV.dup
until args.empty?
  case args.shift
  when "--table" then mode = :table
  when "--analysis" then mode = :analysis
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/string_encoding_check.rb [--table | --analysis] [--seed N] [--count N]"
  end
end

# 値の中（要素・StringIO の中身・Enumerator が渡す値も）にある String を全部渡す
def each_string(v, seen = {}.compare_by_identity, &b)
  return if seen[v]
  seen[v] = true
  case v
  when String then b.call(v)
  when Array, Set then v.each { each_string(_1, seen, &b) }
  when Hash then v.each { |k, x| [k, x].each { |y| each_string(y, seen, &b) } }
  when Struct, MatchData then v.to_a.each { each_string(_1, seen, &b) }
  when StringIO then each_string(v.string, seen, &b) unless v.frozen?
  when Enumerator
    begin
      v.first(5).each { each_string(_1, seen, &b) }
    rescue StandardError
      nil
    end
  end
end

# make（受け手を作る）に、argsets の引数とブロックの組で m を呼び、値・受け手・ブロックに渡した値の中の String を渡す
def try_calls(make, m, argsets, blocks)
  ran = false
  argsets.each do |as|
    blocks.each do |blk|
      recv = make.call
      given = as.map(&:call)
      yielded = []
      begin
        v = catch(:stop) do
          Timeout.timeout(1) do
            next recv.public_send(m, *given) unless blk
            recv.public_send(m, *given) { |*x| yielded << x; throw(:stop) if yielded.size > 20; blk.call(*x) }
          end
        end
      rescue StandardError, NotImplementedError, NoMemoryError
        next
      end
      ran = true
      [v, recv, yielded].each { |o| each_string(o) { |s| yield s, given, recv } }
    end
  end
  ran
end

def check_tables
  utf8 = {
    String => ["", "a", "abc", "éb a", "1.5", " a b\n", "a,b"], Array => [[], %w[a é], [1, 2], [["a", 1]], [nil, "x"]],
    Hash => [{}, { "a" => "b" }, { a: "é" }, { 1 => "x" }], Integer => [0, 1, 65, 233, -3], Float => [1.5, 2.0],
    NilClass => [nil], TrueClass => [true], Range => [1..3, "a".."c"], Set => [Set["a", "b"], Set[]], Rational => [1r / 2],
    MatchData => [/(?<x>a)(b)?/.match("cab")], Enumerator => [%w[a b].each, "ab".each_char], StringIO => ["ab\ncé\n", ""]
  }
  copy = lambda do |c, v|
    next -> { StringIO.new(+v) } if c == StringIO
    v.is_a?(String) ? -> { +v.dup } : -> { v.is_a?(Array) || v.is_a?(Hash) || v.is_a?(Set) ? Marshal.load(Marshal.dump(v)) : v.dup }
  end
  clean_args = [-> { +"a" }, -> { +"é" }, -> { +"" }, -> { 1 }, -> { 2 }, -> { 0 }, -> { ["b", "é"] }, -> { /a/ }, -> { { "a" => "z" } }, -> { 1..2 }, -> { nil }]
  sets = ->(xs) { [[]] + xs.map { [_1] } + xs.product(xs) }
  bad = []
  # 受け手と引数が UTF-8 なら、値も UTF-8。`[]`・`slice`・`*` は、解析が受け手の種類で分ける場合を除く
  StringEncoding::KEEPS.each do |m|
    utf8.each do |c, rs|
      next if !c.method_defined?(m) || (m == "*" && c == Array) || (m == "cycle")
      rs.each do |r|
        try_calls(copy.(c, r), m, sets.(clean_args), [nil, ->(*x) { x.first }, ->(*) { +"q" }, ->(*) { true }]) do |s, given, recv|
          bad << "KEEPS: #{recv.inspect}.#{m}(#{given.inspect[1..-2]}) -> #{s.inspect} #{s.encoding}" unless s.encoding == Encoding::UTF_8
        end
      end
    end
  end
  ascii = [-> { 1.to_s }, -> { 12.to_s }]
  mixed = ascii.map { [_1] } + (ascii.product(clean_args) + clean_args.product(ascii))
  (StringEncoding::TAKES_ASCII + StringEncoding::TAKES_ASCII_STR).each do |m|
    ["", "a", "1b1", "é1"].each do |r|
      try_calls(-> { +r.dup }, m, mixed, [nil]) do |s, given, recv|
        next if given.any? { _1.equal?(s) }
        bad << "TAKES_ASCII: #{recv.inspect}.#{m}(#{given.inspect[1..-2]}) -> #{s.inspect} #{s.encoding}" unless s.encoding == Encoding::UTF_8
      end
    end
  end
  ascii_args = ascii + [-> { +"a" }, -> { +"1" }, -> { +"" }, -> { 1 }, -> { 3 }, -> { 0 }]
  StringEncoding::KEEPS_ASCII.each do |m|
    as = %w[[] slice].include?(m) ? [-> { 1 }, -> { 0 }, -> { 0..1 }] : ascii_args + [-> { /1/ }]
    [-> { 1.to_s }, -> { 121.to_s }, -> { nil.to_s }].each do |r|
      try_calls(r, m, sets.(as), [nil]) do |s, given, recv|
        next if given.any? { _1.equal?(s) }
        bad << "KEEPS_ASCII: #{recv.inspect}.#{m}(#{given.inspect[1..-2]}) -> #{s.inspect} #{s.encoding}" unless s.encoding == Encoding::US_ASCII
      end
    end
  end
  # 値に String を含まない（each_byte・each_line などがブロックに渡す値と受け手は、受け手の種類として別に扱う）
  StringEncoding::PLAIN.each do |m|
    ["a", "é1"].each do |r|
      next unless String.method_defined?(m)
      ([[]] + (clean_args + ascii).map { [_1] }).each do |as|
        v = begin
          r.dup.public_send(m, *as.map(&:call))
        rescue StandardError
          next
        end
        bad << "PLAIN: #{r.inspect}.#{m} -> #{v.inspect}" if v.is_a?(String)
      end
    end
  end
  bad.uniq!
  puts bad.first(40)
  puts "string-encoding-table: #{StringEncoding::KEEPS.size} 個のメソッドで、CRuby と合わないもの #{bad.size} 件"
  bad.empty?
end

# ランダムなプログラム。String を作る・渡す・しまう・書き換える文を並べ、ところどころで encoding を出す
class ProgramGen
  LITS = ['"abc"', '"1"', '""', '"éa"', '"x,y"'].freeze

  def initialize(rng) = @rng = rng
  def pick(*xs) = xs.sample(random: @rng)

  def program
    # 半分のプログラムは、UTF-8 とは限らない値をほかへ渡さない（仮定が成り立つ側）
    @wild = @rng.rand(2).zero?
    @vars = {}
    @n = 0
    head = ["def echo(s) = s", "def tag(s)\n  s + \"!\"\nend", "def enc(s)\n  puts s.encoding.name\nend",
            "class Box\n  def initialize(v)\n    @v = v\n  end\n  def v = @v\n  def show\n    puts @v.encoding.name\n  end\nend"]
    (head + Array.new(@rng.rand(5..11)) { stmt }).join("\n") + "\n"
  end

  def num = pick("3", "12", "(2 + 5)", "#{pick(*LITS)}.length")

  def var(kind) = @vars.select { |_, k| k == kind }.keys.sample(random: @rng)

  def ascii(d = 2)
    return var(:ascii) if var(:ascii) && @rng.rand(3).zero?
    base = pick("#{num}.to_s", "nil.to_s", ":ab.to_s", "true.to_s", "1.5.to_s", "#{num}.inspect")
    return base if d.zero?
    # 空の String の `[0]` は nil。nil を `<<` に渡すと、Spinel は TypeError にしない（報告候補 2026-12-26-append-nilable-string）ので、String に直す
    pick(base, "#{ascii(d - 1)}.#{pick('reverse', 'upcase', 'strip', 'succ', 'dup', 'ljust(4)', 'rjust(4, "0")', 'sub("1", "a")', 'gsub(/1/, "b")', 'slice(0).to_s', 'to_s')}", "#{ascii(d - 1)}[0].to_s",
         "(#{ascii(d - 1)} + #{pick('"a"', ascii(d - 1))})", "\"\#{#{num}}\#{#{num}}\"")
  end

  def utf8(d = 2)
    return var(:utf8) if var(:utf8) && @rng.rand(3).zero?
    return pick(*LITS) if d.zero?
    pick(pick(*LITS), "(#{utf8(d - 1)} + #{any(d - 1)})", "\"a\#{#{any(d - 1)}}\"", "\"\#{#{any(d - 1)}}\"",
         "#{utf8(d - 1)}.#{pick('upcase', 'reverse', 'strip', 'chop', 'dup', 'ljust(5)', 'sub("a", "é")', 'tr("a", "b")', 'slice(0, 2)', 'to_s')}", "#{utf8(d - 1)}[0, 2]",
         "echo(#{utf8(d - 1)})", "tag(#{utf8(d - 1)})", "Box.new(#{utf8(d - 1)}).v", "[#{utf8(d - 1)}, #{utf8(d - 1)}].#{pick('first', 'last', 'max')}",
         "({ \"k\" => #{utf8(d - 1)} })[\"k\"]", "format(\"%s-\", #{any(d - 1)})")
  end

  # 要素がどれも String の配列
  def strs
    base = pick("#{utf8(0)}.split(#{pick('""', '","')})", "#{utf8(0)}.chars", "[#{utf8(1)}, #{utf8(0)}]", "[#{ascii(0)}, #{utf8(0)}]")
    pick(base, "#{base}.map { |e| e.#{pick('upcase', 'strip', 'dup', 'to_s')} }", "#{base}.#{pick('reverse', 'sort', 'uniq', 'take(1)', 'drop(2)')}",
         "#{base}.reject { |e| e == #{any(0)} }", "#{base}.map { |e| #{any(0)} }", "#{base}.map(&:upcase)")
  end

  def any(d = 1) = pick(utf8(d), ascii(d))

  def fresh(prefix) = "#{prefix}#{@n += 1}"

  def stmt
    case @rng.rand(@wild ? 20 : 16)
    when 0, 1 then assign(:utf8, utf8)
    when 2 then assign(:ascii, ascii)
    when 3 then assign(:utf8, "+#{pick(*LITS)}")
    when 4 then (v = var(:utf8)) ? "#{v} += #{any}" : assign(:utf8, utf8)
    when 5
      o = fresh("o")
      "#{o} = []\n[1, 2].each { |i| #{o} << i.to_s }\nputs #{o}.join(\",\")\nputs #{o}.map { |s| s.length }.sum"
    when 6 then "puts [#{num}, #{num}].map { |i| i.to_s }.join(\"-\")"
    when 7 then "[#{utf8}, #{utf8}].each { |e| puts e.encoding.name }"
    when 8 then "b#{@n += 1} = +\"\"\nb#{@n} << #{any}\nputs b#{@n}.encoding.name"
    when 9 then "enc(#{utf8})"
    when 10 then "Box.new(#{utf8}).show"
    when 11, 12 then "puts #{any(3)}.encoding.name"
    when 13 then "puts #{strs}.join#{pick('', '("-")', "(#{any(0)})")}.encoding.name"
    when 14 then "puts [#{pick(any(1), num)}, #{pick(any(1), num)}].join#{pick('', '("-")', "(#{any(0)})")}.encoding.name"
    when 15
      "puts #{pick('65.chr', '200.chr', '65.chr("UTF-8")', '0x3042.chr(Encoding::UTF_8)', '65.chr(Encoding::US_ASCII)', "#{any}.inspect", "[#{num}].inspect",
                   "#{num}.inspect")}.encoding.name"
    # 仮定を破る文
    when 16 then "enc(#{ascii})"
    when 17 then "Box.new(#{ascii}).show"
    when 18 then assign(:other, pick("echo(#{ascii})", "[#{any}, #{any}].join", "[#{num}, #{utf8}].map(&:to_s).last", "\"\#{#{any}}\#{#{any}}\""))
    when 19
      (v = @vars.keys.sample(random: @rng)) ? "#{v} = +#{v}\n#{v} << #{any}\nputs #{v}.encoding.name" : assign(:other, "+#{ascii}")
    end
  end

  def assign(kind, expr)
    v = @rng.rand(3).zero? && !@vars.empty? ? @vars.keys.sample(random: @rng) : fresh("v")
    # 前と違う種類を入れた変数は、どちらとも言えない
    @vars[v] = @vars.key?(v) && @vars[v] != kind ? :other : kind
    "#{v} = #{expr}\nputs #{v}.encoding.name"
  end
end

def encoding_calls(node, acc = [])
  acc << node if node.is_a?(Prism::CallNode) && node.name == :encoding && node.receiver
  node.compact_child_nodes.each { encoding_calls(_1, acc) }
  acc
end

# 解析が言い切れない `puts x.encoding.name` を `puts x.length` に置き換えたプログラム
def answered(src)
  loop do
    root = Prism.parse(src).value
    info = StringEncoding.new(root)
    calls = encoding_calls(root)
    c = calls.find { info.of(_1.receiver).nil? } or return src
    src = src.byteslice(0, c.location.start_offset) + "#{c.receiver.slice}.length" +
          src.byteslice(c.location.end_offset..).delete_prefix(".name")
  end
end

NAMES = { u: %w[UTF-8], a: %w[US-ASCII], b: %w[ASCII-8BIT], to_s: %w[UTF-8 US-ASCII], join: %w[UTF-8 US-ASCII],
          chr: %w[US-ASCII ASCII-8BIT] }.freeze

# src を CRuby で動かし、`x.encoding` の結果を1つずつ解析の答えと比べる。[比べた数, 違うものの説明の並び]
def run_analysis(src)
  root = Prism.parse(src).value
  info = StringEncoding.new(root)
  calls = encoding_calls(root)
  out = src.dup.b
  # `.encoding` の後ろに、呼び出しの番号と結果を集める `.then` を差し込む（後ろから。位置がずれないように）
  calls.each_with_index.sort_by { |c, _| -c.location.end_offset }.each do |c, i|
    out.insert(c.location.end_offset, ".then { |e| $enc_log << [#{i}, e.name]; e }")
  end
  $enc_log = []
  old = $stdout
  $stdout = StringIO.new
  begin
    TOPLEVEL_BINDING.dup.eval(out.force_encoding("UTF-8"))
  rescue StandardError
    nil
  ensure
    $stdout = old
  end
  known = $enc_log.map { |i, got| [calls[i].receiver, info.of(calls[i].receiver), got] }.select { |_, l, _| l }
  bad = known.reject { |_, l, got| NAMES.fetch(l).include?(got) }
  [known.size, bad.map { |r, l, got| "#{r.slice}（#{r.location.start_line} 行目）は #{got}、解析は #{NAMES[l].join('・')}" }]
end

def check_analysis(seed, count)
  rng = Random.new(seed)
  cases = File.read(File.join(__dir__, "..", "tests", "string_encoding", "cases.rb")).split(/^# ---\n/).drop(1)
  total = 0
  wrong = 0
  (cases + Array.new(count) { answered(ProgramGen.new(rng).program) }).each do |src|
    n, bad = run_analysis(src)
    total += n
    next if bad.empty?
    wrong += 1
    puts "解析と CRuby が違う: #{bad.join(' / ')}\n#{src}" if wrong <= 3
  end
  puts "string-encoding-analysis: seed=#{seed} 手で書いた例 #{cases.size} 個とプログラム #{count} 本の encoding #{total} 個。CRuby と違うプログラム #{wrong} 本"
  wrong.zero? && total > count
end

def check_compare(seed, count)
  require_relative "runners"
  require "etc"
  build = File.join(ROOT, "build", "string_encoding_check")
  FileUtils.mkdir_p(build)
  rng = Random.new(seed)
  progs = Array.new(count) { answered(ProgramGen.new(rng).program) }
  lock = Mutex.new
  counts = Hash.new(0)
  wrong = []
  queue = progs.each_with_index.to_a
  Array.new([Etc.nprocessors, 4].min) do
    Thread.new do
      while (job = lock.synchronize { queue.shift })
        src, i = job
        path = File.join(build, "e#{seed}_#{i}.rb")
        File.write(path, src)
        json = lock.synchronize { JSON.generate(SpinelAst.program(src, path)) }
        { "cruby" => run_cruby(path, timeout: 30), "spinel" => run_spinel(path, build, timeout: 60) }.each do |m, want|
          got = run_lean(json, m, timeout: 60)
          lock.synchronize do
            if got.stopped? && got.agrees?(want) then counts[:"oom_#{m}"] += 1
            elsif got.agrees?(want) then counts[:"ok_#{m}"] += 1
            else wrong << [m, src, want, got]
            end
          end
        end
      end
    end
  end.each(&:join)
  wrong.first(3).each { |m, src, want, got| puts "違う (#{m})\n#{src}\n  #{m}: #{want.show}\n  意味論: #{got.show}" }
  puts "string-encoding-check: seed=#{seed} プログラム #{count} 本 #{counts.sort.to_h} 違うもの #{wrong.size} 件"
  wrong.empty? && counts[:ok_cruby] * 2 > count
end

ok = case mode
  when :table then check_tables
  when :analysis then check_analysis(seed, count)
  else check_compare(seed, count)
end
exit(ok ? 0 : 1)
