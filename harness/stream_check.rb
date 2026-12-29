# frozen_string_literal: true

# 標準出力・標準エラー出力を値として使う形と、`$stdout` を差し替える形の読み方のランダムな差分テスト
# （docs/decisions/2026-12-24-standard-streams.md）。
#
#   $CRUBY harness/stream_check.rb [--seed N] [--count N]
#
# `$stdout`・`STDERR`・StringIO・`write` などを自分で定義したクラスのオブジェクトに、`puts`・`print`・`write`・`<<`・`putc` などを呼ぶ。
# 半分のプログラムは、途中で `$stdout` か `$stderr` を差し替え、レシーバなしの `puts`・`p`・`warn` などがどこに何を渡すかも見る。

require_relative "random_compare"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/stream_check.rb [--seed N] [--count N]"
  end
end

class StreamProgram
  VALUES = ['"a"', '"b\n"', '""', "1", "nil", ":c", "2.5", "[1, [2, nil]]", "[]", '["x\n", "y"]', "true", "Name.new(3)", "[Name.new(4), 5]", '"é"'].freeze
  # `write` の引数の数と、`puts` などを自分で持つかの組み合わせ
  SINKS = {
    "Many" => "def write(*xs) = (@got << xs.map(&:class) << xs.map { |x| x.to_s }; xs.size)",
    "One" => "def write(x) = (@got << x.class << x.to_s; 1)",
    "Own" => "def write(*xs) = (@got << xs.size; 0)\n  def puts(*xs) = (@got << [2, xs.size]; :own)\n  def print(*xs) = (@got << [3, xs.size]; :own)\n  def display(io = nil) = (@got << 1; :own)"
  }.freeze

  def initialize(rng)
    @rng = rng
    @swap = rng.rand < 0.5
    @stringio = rng.rand < 0.6
    @sinks = SINKS.keys.select { rng.rand < 0.4 }
    @named = @sinks.any? || rng.rand < 0.5
  end

  def source
    @ports = ["$stdout", "STDOUT", "$stderr", "STDERR", *(["StringIO.new"] if @stringio), *@sinks.map { "#{_1}.new" }]
    classes = @sinks.map { |k| "class #{k}\n  def initialize = @got = []\n  def got = @got\n  #{SINKS[k]}\nend\n" }.join
    # m0 は `puts` などを持つものに、m1 は `write` だけのものにも使う
    body = Array.new(2) { |i| "def m#{i}(io, v)\n#{Array.new(3 + @rng.rand(3)) { "  #{on("io", i == 0)}\n" }.join}end\n" }.join
    calls = Array.new(4) { @swap && @rng.rand < 0.7 ? swapped : "#{call}\n#{bare}\n" }.join
    "#{"require \"stringio\"\n" if @stringio}class Name\n  def initialize(x) = @x = x\n  def to_s = \"N\#{@x}\"\n  def inspect = \"#N\"\nend\n#{classes}#{body}#{calls}"
  end

  private

  def value
    v = pick(VALUES)
    v.include?("Name") && !@named ? "7" : v
  end

  def values = Array.new(@rng.rand(4)) { value }.join(", ")

  def call
    i = @rng.rand(2)
    "m#{i}(#{pick(i == 0 ? @ports - ["Many.new", "One.new"] : @ports)}, #{value})"
  end

  def on(io, full = true)
    case full ? @rng.rand(14) : pick([3, 7, 8, 9, 13])
    when 0, 1 then "r = #{io}.puts(#{values})\n  p r"
    when 2 then "p #{io}.print(#{value}, v)"
    when 3 then "p #{io}.write(#{value}#{", v" if full})"
    when 4 then "#{io} << v << #{value} unless #{io}.class.to_s == \"Own\""
    when 5 then "p #{io}.putc(#{pick(["65", '"xy"', "321"])}) unless #{io}.class.to_s == \"Own\""
    when 6 then "#{io}.printf(\"%s-%d\\n\", \"a\", 3) unless #{io}.class.to_s == \"Own\""
    when 7 then "p #{io}.is_a?(IO), #{io}.class"
    when 8 then "p v.display(#{io})"
    when 9 then "p #{io} == $stdout, #{io} == STDERR if #{io}.is_a?(IO)"
    when 10 then "#{io}.puts(v)"
    when 11 then "#{io}.puts [v, #{value}]"
    else bare
    end
  end

  def bare
    pick(["puts #{value}, #{value}", "puts", "p #{value}", "p #{value}, #{value}", "print #{value}, \"\\n\"", "warn #{value}", "warn #{value}, #{value}", "putc #{pick(["65", '"é"'])}", "#{value}.display",
          "printf(\"%s|\", 5)", "$stdout.puts #{value}", "$stderr.print #{value}, \"\\n\"", "STDOUT.puts #{value}", "STDOUT.sync = true", "STDOUT.flush"])
  end

  # `$stdout`（`$stderr`）を差し替えて、書いたものを後で出す
  def swapped
    # 複数代入の途中で止まったとき、どこまで代入したか
    if @rng.rand(6).zero?
      left = ["to", pick(["$stdout", "$stderr"])].shuffle(random: @rng).join(", ")
      return "keep, two, bad, to = $stdout, #{pick(["$stdout", "$stderr", "STDOUT"])}, #{pick(["nil", "3", "$stderr"])}, 1\nbegin\n  #{left} = #{pick(["two, bad", "bad, two"])}\nrescue TypeError => e\n  keep.puts e.message\nend\n$stdout, $stderr = keep, STDERR\np to.class\n"
    end
    name, back = pick([["$stdout", "STDOUT"], ["$stdout", "STDOUT"], ["$stderr", "STDERR"]])
    to = pick([*(["StringIO.new"] * 2 if @stringio), *@sinks.map { "#{_1}.new" }, name == "$stderr" ? "$stdout" : "$stderr", "3"])
    show = { "StringIO.new" => "p io.string", "$stdout" => "p io == STDOUT", "$stderr" => "p io.class", "3" => "p io" }.fetch(to, "p io.got")
    "io = #{to}\nbegin\n  #{name} = io\n#{Array.new(2 + @rng.rand(3)) { "  #{@rng.rand < 0.3 ? on(name).gsub(/\bv\b/, "io.class") : bare}\n" }.join}" \
      "ensure\n  #{name} = #{back}\nend rescue p($!.message)\n#{show}\n"
  end

  def pick(xs) = xs[@rng.rand(xs.size)]
end

# printf を持たないものに呼んだときの例外（docs/decisions/2026-12-29-stdin-limit-env-replace.md）
FOUND = [<<~'RUBY'].freeze
  require "stringio"
  class One
    def write(x) = 1
  end
  s = StringIO.new
  [$stdout, s, One.new].each do |o|
    p o.printf("%s\n", "a")
  rescue NoMethodError => e
    p e.message
  end
  p s.string
RUBY

rng = Random.new(seed)
RandomCompare.compare("stream-check", seed, FOUND + Array.new(count) { StreamProgram.new(rng).source })
