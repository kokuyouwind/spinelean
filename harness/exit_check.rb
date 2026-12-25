# frozen_string_literal: true

# `exit`・`abort` と SystemExit（docs/decisions/2026-12-25-exit.md）のランダムな差分テスト。
#
#   $CRUBY harness/exit_check.rb [--seed N] [--count N]
#
# 終わる場所（トップレベル・メソッド・くり返し・ブロック・終わるときのブロック）、状態（書かない・真偽値・数・数にならない値）、
# 受け取り方（SystemExit・Exception・素の rescue・ensure・rescue の後置）、定義の文を挟む形を混ぜる。

require_relative "random_compare"

seed = 1
count = 200
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/exit_check.rb [--seed N] [--count N]"
  end
end

class ExitProgram
  # 値を見る受け取り方（見ると、書き換えは状態を例外に持たせる）
  LOOKS = ["p e.status, e.success?", "p e.class, e.message", "p e.inspect", "p e.is_a?(SystemExit)", "puts e.status.to_s", "raise", "raise e", "p e.status == 0"].freeze

  def initialize(rng) = @rng = rng

  def source
    @looks = @rng.rand(3) > 0
    @hooks = @rng.rand(3).zero?
    # `$!` と、ブロックやメソッドの中の rescue は一緒に読めない
    @errinfo = @hooks && @rng.rand(2).zero?
    @names = 0
    parts = Array.new(@rng.rand(2..4)) { statement(2) }
    parts.insert(@rng.rand(parts.size), definition) if @rng.rand(2).zero?
    parts.unshift(shown) if @looks && @rng.rand(2).zero?
    parts.unshift(hook) if @hooks
    parts.insert(@rng.rand(parts.size), hook) if @hooks && @rng.rand(2).zero?
    [@looks ? classes : nil, methods, *parts, "puts \"end\"", @rng.rand(4).zero? ? "def after = 1\np after" : nil].compact.join("\n")
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def int = @rng.rand(4)

  def classes = "class Stop < SystemExit; end\nclass Halt < SystemExit\n  attr_reader :why\n  def initialize(code)\n    super(code, \"halted\")\n    @why = [code]\n  end\nend"

  def methods
    ["def quit(v)\n  puts \"quit\"\n  exit(v)\nend", "def maybe(v)\n  exit if v > 1\n  v\nend", "def last(v) = v || abort(\"none\")",
     @errinfo ? nil : "def guarded(v)\n  quit(v)\nrescue StandardError => e\n  puts e.message\n  :rescued\nensure\n  puts \"ensure\"\nend"].compact.join("\n")
  end

  def definition = pick(["def mid(x) = x + 1", "class Mid\n  K = 2\n  def f = exit\nend", "module Mo\n  def self.g = 1\nend", "Pair = Struct.new(:a)", "Kx = 3\np Kx"])

  def status = pick(["", "", "(true)", "(false)", "(0)", "(1)", "(#{@rng.rand(2..5)})", "(256)", "(257)", "(1.5)", "(0.2)", "(nil)", "(\"1\")", "(:a)", "([1])", "(-1)", "(#{int} > 1)"])

  def leaving
    forms = ["exit#{status}", "exit#{status}", "exit #{int.zero? ? 1 : 0}", "abort", "abort(\"stop\")", "Kernel.exit#{status}", "quit(#{pick(%w[true false 0 1 2 nil])})", "maybe(#{int})", "last(#{pick(%w[nil 1])})",
             "puts(exit)", "[1, 2].each { |x| exit if x == #{int} }", "3.times { |i| maybe(i) }", "x = #{int} > 1 ? 5 : exit\np x", "loop { exit }", "#{int} > 1 or abort \"small\"", "raise \"boom\"", "p [3, 1].map { |x| x > #{int} ? x : exit(false) }"]
    forms << "p guarded(#{pick(%w[true 1 nil 3])})" unless @errinfo
    if @looks
      forms.push("raise SystemExit", "raise SystemExit, \"text\"", "raise SystemExit.new(#{pick(["", "0", "1, \"m\"", "false", "true, \"t\"", "3", "\"only\"", "nil", "1.5", "nil, \"b\"", "1, \"a\", \"b\"", "\"a\", \"b\""])})", "raise Stop", "raise Stop.new(#{int})",
                 "raise Halt.new(#{int})", "raise Stop, #{int}", "raise SystemExit, #{int}")
    end
    pick(forms)
  end

  # 値をいくつか作って、中身を全部見る
  def shown
    made = ["", "true", "false", "#{int}", "1.5", "nil", "\"m\"", ":s", "false, \"m\"", "true, nil", "300, \"m\"", "nil, \"b\"", "1, \"a\", \"b\"", "\"a\", \"b\""]
    list = Array.new(3) { "#{pick(["SystemExit", "Stop"])}.new(#{pick(made)})" }
    "begin\n  [#{list.join(", ")}].each { |e| p e.class, e.status, e.success?, e.message }\nrescue ArgumentError => e\n  puts e.message\nend"
  end

  def statement(depth)
    return pick(["puts \"line #{int}\"", leaving]) if depth.zero? || @rng.rand(4).zero?

    body = statement(depth - 1).gsub(/^/, "  ")
    case @rng.rand(6)
    when 0 then "begin\n#{body}\nensure\n  puts \"after\"\nend"
    when 1 then "begin\n#{body}\nrescue => e\n  puts e.message\nend"
    when 2, 3
      next_line = @looks ? pick(LOOKS) : pick(["puts \"caught\"", "puts e.message", "raise"])
      "begin\n#{body}\n  puts \"went on\"\nrescue #{@looks ? pick(["SystemExit", "Exception", "SystemExit, ArgumentError"]) : "Exception"} => e\n  #{next_line}\nend"
    when 4 then "if #{int} > 0\n#{body}\nelse\n  puts \"other\"\nend"
    else "begin\n#{body}\n  puts \"ok\"\nensure\n  #{pick(["exit", "exit(1)", "puts \"e\"", "maybe(1)"])}\nend"
    end
  end

  def hook
    body = [("p $!.class" if @errinfo), pick(["puts \"bye #{int}\"", "exit", "exit(1)", "raise \"in a hook\"", "maybe(#{int})", "abort \"hook\"", "puts 1"])].compact.join("; ")
    pick(["at_exit { #{body} }", "END { #{body} }"])
  end
end

rng = Random.new(seed)
RandomCompare.compare("exit-check", seed, Array.new(count) { ExitProgram.new(rng).source })
