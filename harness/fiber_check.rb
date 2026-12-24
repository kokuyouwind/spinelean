# frozen_string_literal: true

# `Fiber.new { … Fiber.yield … }` の書き換えのランダムな差分テスト（docs/decisions/2026-12-24-fiber.md）。
#
#   $CRUBY harness/fiber_check.rb [--seed N] [--count N] [--control]
#
# 本体の文（くり返し・分岐・begin・代入・式の中の Fiber.yield）を入れ子に組み合わせたプログラムを作り、resume を、終わるまで（多くても 40 回）呼ぶ。
# `--control` は、transfer・Fiber#raise・kill・storage と、メソッドの中の Fiber.yield を混ぜたプログラム（docs/decisions/2026-12-25-fiber-control.md）。
# CRuby と意味論（CRuby モード）の出力を比べる。Spinel はこの形の多くをコンパイルしないので、
# Spinel との比べは tests/programs/fiber*.rb で行う。

require "etc"
require_relative "runners"

seed = 1
count = 240
control = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--control" then control = true
  else abort "usage: harness/fiber_check.rb [--seed N] [--count N] [--control]"
  end
end

class FiberProgram
  HEAD = <<~RUBY
    def note(x)
      print "<", x.inspect, ">"
      x
    end
    class Box
      def initialize(xs)
        @xs = xs
        @sum = 0
      end
      def add(x) = @sum += x.to_s.size
      def fiber
        Fiber.new { |k| @xs.each { |x| add(x); @sum += Fiber.yield([x, k, @sum]).to_s.size }; add(:done); @sum }
      end
    end
  RUBY

  def initialize(rng)
    @rng = rng
    @n = 0
  end

  def source
    two = @rng.rand < 0.3
    <<~RUBY
      #{HEAD}
      out = 5
      procs = []
      f = Fiber.new do |#{pick(["a", "a, b", "a, *b", "*a"])}|
        t = 0
        r = nil
      #{statements(3, [])}
        [r, t, out]
      end
      #{two ? "g = Box.new([3, :a, \"b\"]).fiber" : ""}
      vs = [#{Array.new(4) { pick(["1", "nil", ":s", "[1, 2]", "\"q\"", "2, 3"]) }.map { |v| "[#{v}]" }.join(", ")}]
      40.times do |i|
        break unless f.alive?#{" || g.alive?" if two}
        begin
          p f.resume(*vs[i % 4])#{" if f.alive?" if two}
        rescue ArgumentError, TypeError, NoMethodError, KeyError, RuntimeError => e
          p e.class, e.message.lines.first.to_s[0, 12]
        end
        #{two ? "p g.resume(i) if g.alive?" : ""}
      end
      p out, f.alive?, procs.map(&:call)
      begin
        f.resume unless f.alive?
      rescue FiberError => e
        p e.message
      end
    RUBY
  end

  private

  # ctx は、外側のくり返し（:while・:block）と :rescue
  def statements(depth, ctx) = Array.new(1 + @rng.rand(3)) { statement(depth, ctx) }.join("\n")

  def statement(depth, ctx)
    return simple(ctx) if depth.zero? || @rng.rand < 0.35

    @n += 1
    i = "i#{@n}"
    inner = ->(*add) { statements(depth - 1, ctx + add) }
    r = pick(["r = ", ""])
    case @rng.rand(12)
    when 0 then "#{r}if #{expr}\n#{inner[]}\nelse\n#{inner[]}\nend"
    when 1 then "#{i} = 0\nwhile #{i} < #{1 + @rng.rand(2)}\n#{i} += 1\n#{inner[:while]}\nend"
    when 2 then "#{r}#{1 + @rng.rand(2)}.times do |#{i}|\nz = z.inspect\n#{inner[:block]}\nr = [z, #{i}]\nend"
    when 3 then "#{r}#{pick(["[7, [8, 9]]", "[]", "[:u]", "(1..2)", "(2...4)", "{ k: 1 }"])}.each do |#{pick([i, "#{i}, y"])}|\nt += 1\n#{inner[:block]}\nr = #{i}\nend"
    when 4 then "#{i} = 0\n#{r}loop do\n#{i} += 1\nbreak#{pick(["", " #{i}"])} if #{i} > #{1 + @rng.rand(2)}\n#{inner[:block]}\nend"
    when 5 then "#{r}begin\n#{inner[]}\n#{failing}\n#{inner[]}\nrescue #{pick(["ArgumentError => e", "KeyError, TypeError => e", "StandardError => e", "=> e"])}\nnote(e.message.lines.first.to_s[0, 12])\n#{inner[:rescue]}\n#{pick(["", "raise if t > 6", "else\n#{inner[]}"])}\nend"
    when 6 then "#{r}begin\n#{statements(depth - 1, [])}\n#{pick([failing, ""])}\nensure\nt += 1\n#{statements(depth - 1, [])}\nend"
    when 7 then "#{i} = 0\n#{r}begin\n#{i} += 1\n#{inner[]}\nraise ArgumentError, \"again\" if #{i} < 3\n#{i}\nrescue ArgumentError\nretry if #{i} < 3\n#{simple(ctx)}\nend"
    when 8 then "#{r}case #{expr}\nwhen Integer, nil\n#{inner[]}\nwhen :s then #{expr}\n#{pick(["", "else\n#{inner[]}"])}\nend"
    when 9 then "#{r}#{pick(["1.upto(2)", "2.downto(1)", "[5, 6].each_with_index"])} do |#{i}|\n#{inner[:block]}\nt += 1\nend"
    when 10 then "unless #{expr}\n#{inner[]}\nend"
    else "#{r}(#{expr}; #{expr})"
    end
  end

  def simple(ctx)
    jumps = ctx & %i[while block]
    return "#{pick(%w[break next])}#{pick(["", " #{expr}"])} if #{pick(["t > 2", "r.nil?", expr])}" if jumps.any? && @rng.rand < 0.25

    case @rng.rand(9)
    when 0 then "r = #{expr}"
    when 1 then "t += #{expr}.to_s.size"
    when 2 then "x, (y, *r) = #{pick([expr, "#{expr}, #{expr}"])}\np [x, y]"
    when 3 then "p #{expr}"
    when 4 then "out += 1"
    when 5 then "procs << -> { t }"
    when 6 then "note(#{expr})"
    when 7 then "[3, 4].each { |q| r = q; next if q == 3; t += q }"
    else expr
    end
  end

  def failing = pick(["raise ArgumentError, \"bad\"", "raise KeyError, \"k\" if t > 1", "Integer(r)", "note(1) + #{expr}", "nil + 1", ""])

  def expr
    case @rng.rand(11)
    when 0, 1, 2 then "Fiber.yield(#{pick(["", "t", "note(t), r", "a", "[t]"])})"
    when 3 then "[note(t), Fiber.yield(:in), t]"
    when 4 then "(Fiber.yield(:l) || note(:right))"
    when 5 then "(r && Fiber.yield(:and))"
    when 6 then "note(Fiber.yield(note(:n))).inspect"
    when 7 then "(t == Fiber.yield(:eq))"
    when 8 then "a"
    when 9 then "r"
    else "note(t)"
    end
  end

  def pick(xs) = xs[@rng.rand(xs.size)]
end

# いくつかの Fiber が、互いに移り合ったり、外から例外を起こされたりするプログラム
class ControlProgram
  HEAD = <<~RUBY
    class Tag < StandardError; end
    def note(x)
      print "<", x.inspect, ">"
      x
    end
    def relay(x)
      y = Fiber.yield([:relay, x])
      z = y if x == 1
      note([y, z])
    end
    def pass(x)
      Fiber.yield(x)
      y = x if x.is_a?(Integer)
      y
    end
    def twice(a, b)
      relay(a)
      relay(b).inspect
    end
  RUBY

  def initialize(rng)
    @rng = rng
    @n = 0
  end

  def source
    <<~RUBY
      #{HEAD}
      $root = Fiber.current
      #{pick(["", "Fiber[:a] = 2"])}
      #{Array.new(3) { |i| "$f#{i} = Fiber.new#{pick(["", "", "(storage: { a: 7 })", "(storage: nil)", "(blocking: true)"])} do |a, *b|\nnote([:in, #{i}, a, b])\n#{statements(2)}\n[:end, #{i}, Fiber.current.equal?($f#{i})]\nend" }.join("\n")}
      #{Array.new(8 + @rng.rand(8)) { "begin\np(#{drive})\nrescue FiberError, Tag, IOError, TypeError, RuntimeError => e\np e.class, e.message\nend" }.join("\n")}
      p [$f0, $f1, $f2].map(&:alive?), Fiber[:a], Fiber[:b], Fiber.current.equal?($root), Fiber.current.alive?
    RUBY
  end

  private

  def fiber = pick(%w[$f0 $f1 $f2])
  def error = pick(["Tag", "Tag, \"t\"", "IOError", "\"plain\"", "ArgumentError.new(\"arg\")", "", "3"])
  def values = pick(["", "1", ":v", "1, 2", "[3, 4]", "*[5, 6]", "nil"])

  def drive
    case @rng.rand(14)
    when 0..5 then "#{fiber}.resume(#{values})"
    when 6..8 then "#{fiber}.transfer(#{values})"
    when 9, 10 then "#{fiber}.raise(#{error})"
    when 11 then "#{pick(["", "$x = "])}#{fiber}.kill.class"
    when 12 then pick(["Fiber[:a] = #{@rng.rand(9)}", "Fiber[:b] ||= 4", "Fiber.current.storage", "Fiber.yield(1)", "$root.resume", "$root.transfer(8)", "$root.raise(Tag)"])
    else "[#{fiber}.alive?, #{fiber}.blocking?, Fiber.blocking?]"
    end
  end

  def statements(depth) = Array.new(1 + @rng.rand(3)) { statement(depth) }.join("\n")

  def statement(depth)
    return simple if depth.zero? || @rng.rand < 0.45

    i = "i#{@n += 1}"
    inner = -> { statements(depth - 1) }
    case @rng.rand(5)
    when 0 then "begin\n#{inner[]}\nrescue #{pick(["Tag", "FiberError, IOError", "StandardError", "Exception"])} => e\nnote([e.class, e.message])\n#{inner[]}\n#{pick(["", "raise"])}\nend"
    when 1 then "begin\n#{inner[]}\nensure\nnote(:ensure#{@n})\nend"
    when 2 then "2.times do |#{i}|\n#{inner[]}\nnote(#{i})\n#{pick(["", "next if #{i} == 0", "break if #{i} == 0"])}\nend"
    when 3 then "if #{pick(["a", "a.nil?", "b.empty?"])}\n#{inner[]}\nend"
    else "note(Fiber.new { note(Fiber[:a]); Fiber[:b] = 9; #{pick(["", "note($f0.resume)", "note($f1.transfer)"])}; Fiber.yield(:deep); 5 }.resume)"
    end
  end

  def simple
    case @rng.rand(15)
    when 13, 14 then "note(#{fiber}.resume(#{values}))"
    when 0..2 then "note(Fiber.yield(#{values}))"
    when 3, 4 then "note($root.transfer(#{values}))"
    when 5, 6 then "note(#{fiber}.transfer(#{values}))"
    when 7 then "note(#{fiber}.resume(#{values}))"
    when 8 then pick(["relay(#{@rng.rand(3)})", "note(pass(pass(#{@rng.rand(3)})))"])
    when 9 then "note(twice(1, #{@rng.rand(3)}))"
    when 10 then "Fiber[:#{pick(%w[a b])}] = #{pick(["a", "nil", "[1]"])}"
    when 11 then "note([Fiber[:a], Fiber[:b], Fiber.blocking?, Fiber.current.storage])"
    else pick(["raise Tag, \"own\"", "#{fiber}.raise(#{error})", "note(#{fiber}.alive?)"])
    end
  end

  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
kind = control ? ControlProgram : FiberProgram
sources = Array.new(count) { kind.new(rng).source }
build = File.join(ROOT, "build", "fiber_check")
FileUtils.mkdir_p(build)
jobs = [Etc.nprocessors, 4].min
pipes = Array.new(jobs) do |j|
  r, w = IO.pipe
  pid = fork do
    r.close
    out = sources.each_with_index.filter_map do |s, i|
      next unless i % jobs == j

      path = File.join(build, "#{"control_" if control}#{seed}_#{i}.rb")
      File.write(path, s)
      begin
        json = JSON.generate(SpinelAst.program(s, path), max_nesting: 0)
      rescue SpinelAst::Unsupported => e
        next [i, :unread, e.message]
      end
      want = run_cruby(path, timeout: 30)
      got = run_lean(json, "cruby", timeout: 60)
      bad = got.exc == "LeanOutOfModel" ? !want.stdout.start_with?(got.stdout) : want.to_h != got.to_h
      next [i, :bad, "期待: #{want.show}\n実際: #{got.show}"] if bad

      [i, got.exc == "LeanOutOfModel" ? :cut : :same]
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
  puts sources[i].delete_prefix(kind::HEAD), why
  abort "fiber-check: #{i} 本目で違う出力になりました（--seed #{seed}#{" --control" if control}）"
end
n = results.map { _1[1] }.tally
abort "fiber-check: 最後まで比べられたものがありません" unless n[:same]
puts "fiber-check: ok（#{count} 本のうち、出力が全部一致 #{n[:same]} 本、途中で対象外 #{n[:cut] || 0} 本（そこまでは一致）、読めない #{n[:unread] || 0} 本）"
