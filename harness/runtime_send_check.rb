# frozen_string_literal: true

# 名前が実行時に決まる `o.send(m, …)`・`__send__`・`public_send` と、値としての `Symbol#to_proc` のランダムな差分テスト
# （docs/decisions/2026-12-24-runtime-send.md）。
#
#   $CRUBY harness/runtime_send_check.rb [--seed N] [--count N] [--spinel]
#
# 受け手（組み込みの値、クラスとその子、トップレベルの関数）、名前の作り方（リテラルの表・式展開・`+`）、引数とブロックの渡し方を
# 組み合わせたプログラムを作り、CRuby と意味論（CRuby モード）の出力を比べる。--spinel で、Spinel と意味論（Spinel モード）も比べる。

require "etc"
require_relative "runners"

seed = 1
count = 240
spinel = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--spinel" then spinel = true
  else abort "usage: harness/runtime_send_check.rb [--seed N] [--count N] [--spinel]"
  end
end

class RuntimeSendProgram
  HEAD = <<~RUBY
    class A
      attr_accessor :v
      attr_reader :log
      def initialize(v)
        @v = v
        @log = []
      end
      def add(x, y = 1) = @v + x + y
      def on_a(x) = [:a, x]
      def on_b(*xs) = [:b, xs]
      def each_v = yield(@v)
      def held(x = 0, &b) = b ? b.call(x) : :none
      def size = -1
      def level=(x)
        @log << x
        @v = x
        :set
      end
      def ==(other) = other == @v
      def run(m, *a) = send(m, *a)
      def pub(m, *a) = public_send(m, *a)
      private
      def secret(x = 0) = x + 100
    end
    class B < A
      def add(x, y = 2) = super(x, y) * 10
      def on_c = :c
    end
    def twice(x) = x * 2
    def note(x)
      print "<", x, ">"
      x
    end
  RUBY
  # 名前 => 渡す引数。受け手が持たない名前も混ぜる
  CALLS = {
    "A" => { "add" => ["note(1)", "note(1), note(2)", ""], "v" => [""], "v=" => ["note(7)"], "level=" => ["note(8)"], "==" => ["3", "note(4)"], "on_a" => ["1", ""], "on_b" => ["", "1", "note(1), 2"], "size" => [""], "secret" => ["", "1"], "twice" => ["3"],
             "each_v" => [""], "held" => ["", "4"], "upcase" => [""], "puts" => ["1", "\"z\", 2"], "is_a?" => ["A"], "nil?" => [""], "class" => [""] },
    "[]" => { "size" => ["", "1"], "map" => [""], "first" => ["", "2"], "push" => ["note(9)"], "sort" => [""], "include?" => ["2"], "select" => [""], "at" => ["0"], "sum" => [""], "upcase" => [""], "fetch" => ["0", "9"],
              "twice" => ["1"], "join" => ["\"-\""], "reverse" => [""], "nil?" => [""] },
    "{}" => { "size" => [""], "fetch" => [":a", ":z"], "key?" => [":a"], "map" => [""], "keys" => [""], "select" => [""], "to_a" => [""] },
    "s" => { "size" => [""], "upcase" => ["", "1"], "include?" => ["\"b\""], "center" => ["6", "6, \"*\""], "sub" => ["\"a\", \"q\""], "map" => [""], "nil?" => [""], "to_sym" => [""] },
    "1" => { "+" => ["2", "note(1)", "1, 2"], "==" => ["5"], "<" => ["note(3)"], "abs" => [""], "succ" => [""], "pow" => ["2"], "times" => [""], "twice" => ["4"], "upcase" => [""], "clamp" => ["2, 5"], "zero?" => [""] },
  }.freeze
  OBJECTS = { "A" => ["A.new(3)", "B.new(4)"], "[]" => ["[3, 1, 2]", "[]"], "{}" => ["{ a: 1, b: 2 }", "{}"], "s" => ["\"abc\"", "\"\""], "1" => ["5", "-2", "0"] }.freeze
  BLOCKS = [" { |x| p x }", " { |x| x }", " { |x| break 8 if x == 1; x.to_s }", " { |x| [x, o] }"].freeze
  YIELDS = %w[map select each_v held times fetch].freeze
  SENDS = %w[send __send__ public_send].freeze
  ERRORS = "ArgumentError, TypeError, NoMethodError, KeyError, IndexError, FrozenError, LocalJumpError"

  def initialize(rng) = @rng = rng

  def source = "#{@rng.rand < 0.3 ? HEAD : HEAD.sub("  private\n", "")}#{body}"

  private

  def body
    kind = pick(CALLS.keys)
    names = Array.new(2) { pick(CALLS[kind].keys) }
    args = pick(CALLS[kind][names[0]])
    s = pick(SENDS)
    blk = YIELDS.include?(names[0]) && @rng.rand < 0.7 ? pick([*BLOCKS, :pass, :pass]) : nil
    # `[3, 1].sum { |x| break 8 if x == 1; x.to_s }` は、CRuby では 1 つ目で TypeError、意味論では 8 になる（send と関係のない意味論の誤り）
    blk = nil if names.include?("sum") && blk.is_a?(String) && blk.include?("break")
    # 出力するブロックを渡した sort は、比べる順が CRuby と違うので、意味論は並べ終えてから対象外で止める（先に出した行は CRuby と違う）
    blk = nil if names.include?("sort") && blk == BLOCKS[0]
    listed = [args, *("&k" if blk == :pass)].reject(&:empty?)
    made = names.map { |n| name(n) }.join(", ")
    call = case @rng.rand(8)
           when 0 then "v.#{s}(m, *[#{args}]#{", &k" if blk == :pass})#{blk if blk.is_a?(String)}"
           when 1 then "v.#{s}(*[m, #{args}]#{", &k" if blk == :pass})#{blk if blk.is_a?(String)}"
           when 2 then kind == "A" ? "v.#{pick(%w[run pub])}(#{["m", *(args unless args.empty?)].join(", ")})" : "m.to_sym.to_proc.call(#{["v", *(args unless args.empty?)].join(", ")})"
           when 3 then "m.to_sym.to_proc.call(#{["v", *(args unless args.empty?)].join(", ")})"
           else "v.#{s}(#{["m", *listed].join(", ")})#{blk if blk.is_a?(String)}"
           end
    <<~RUBY
      def run_case(v, m, k, o)
        r = #{call}
        p(r.is_a?(Enumerator) ? :enum : r.is_a?(A) ? r.class : r)
        p v.v if v.is_a?(A)
      rescue #{ERRORS} => e
        p e.class
      end
      [#{made}].each { |m| [#{OBJECTS[kind].join(", ")}].each { |v| run_case(v, m, #{pick(["nil", "proc { |x| [x] }", "lambda { |x| x }", ":to_s"])}, 1) } }
    RUBY
  end

  # 名前 n になる式
  def name(n)
    a, b = n[0, 3], n[3..].to_s
    return ":#{n}" if @rng.rand < 0.5 || b.empty?

    pick(["#{n.dump}", "#{a.dump} + #{b.dump}", "\"\#{#{a.dump}}#{b}\""])
  end

  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
sources = Array.new(count) { RuntimeSendProgram.new(rng).source }
build = File.join(ROOT, "build", "runtime_send_check")
FileUtils.mkdir_p(build)
jobs = [Etc.nprocessors, 4].min
pipes = Array.new(jobs) do |j|
  r, w = IO.pipe
  pid = fork do
    r.close
    out = sources.each_with_index.filter_map do |s, i|
      next unless i % jobs == j

      path = File.join(build, "#{seed}_#{i}.rb")
      File.write(path, s)
      begin
        json = JSON.generate(SpinelAst.program(s, path), max_nesting: 0)
      rescue SpinelAst::Unsupported => e
        next [i, :unread, e.message]
      end
      runs = [[run_cruby(path, timeout: 30), run_lean(json, "cruby", timeout: 60)]]
      runs << [run_spinel(path, build, timeout: 60), run_lean(json, "spinel", timeout: 60)] if spinel
      bad = runs.find do |want, got|
        got.exc == "LeanOutOfModel" ? !want.stdout.start_with?(got.stdout) : want.to_h != got.to_h
      end
      next [i, :bad, "期待: #{bad[0].show}\n実際: #{bad[1].show}"] if bad

      [i, runs[0][1].exc == "LeanOutOfModel" ? :cut : :same]
    end
    w.write(Marshal.dump(out))
    w.close
    exit!(0)
  end
  w.close
  [pid, r]
end
results = pipes.flat_map { |pid, r| Marshal.load(r.read).tap { Process.wait(pid) } }.sort_by(&:first)
if (i, _, why = results.find { _1[1] == :bad })
  puts sources[i].delete_prefix(RuntimeSendProgram::HEAD), why
  abort "runtime-send-check: #{i} 本目で違う出力になりました（--seed #{seed}）"
end
n = results.map { _1[1] }.tally
abort "runtime-send-check: 最後まで比べられたものがありません" unless n[:same]
puts "runtime-send-check: ok（#{count} 本のうち、最後まで一致 #{n[:same]} 本、途中で対象外 #{n[:cut] || 0} 本（そこまでは一致）、読めない #{n[:unread] || 0} 本）"
