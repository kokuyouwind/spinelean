# frozen_string_literal: true

# モジュールの本体に書いた文の書き換え（harness/source_rewrite_bodies.rb）で、動く順と見えるメソッドが変わらないかのランダムな差分テスト
# （docs/decisions/2026-12-24-module-body.md）。
#
#   $CRUBY harness/body_check.rb [--seed N] [--count N]
#
# 本体の文は、harness/ast.rb がモジュールの定義の後にまとめて動かす。だから書き換えの前後の文面を CRuby で比べるだけでは足りず、
# CRuby と意味論（CRuby モード）を比べる。文と def・定数・attr・別名・`class << self`・開き直しをランダムな順に並べ、文からは、まだ定義して
# いない関数や、後で定義し直す関数も呼ぶ。書き換えが断って読めないものは飛ばし、飛ばしすぎたら失敗にする。

require "etc"
require "optparse"
require_relative "runners"

opts = { seed: 11, count: 600 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class BodyProgram
  NAMES = %w[f g h size name].freeze

  def initialize(rng)
    @rng = rng
    @n = 0
    @consts = []
  end

  def source
    parts = ["$log = []", "class Pt; attr_reader :x; def initialize(x) = @x = x; def to_s = \"pt\#{@x}\"; end", mod("M", 4 + @rng.rand(5))]
    parts << "class C; include M; end" if chance(0.2)
    parts << (chance(0.3) ? mod("M", 1 + @rng.rand(3)) : mod("N", 2 + @rng.rand(3))) if chance(0.5)
    parts << "p $log, M.state"
    parts.join("\n") + "\n"
  end

  private

  def pick(xs) = xs[@rng.rand(xs.size)]

  def chance(x) = @rng.rand < x

  def id = @n += 1

  def mod(name, size)
    @defined = []
    items = Array.new(size) { send(pick(%i[run run run run function function method const other])) }
    "module #{name}\n#{["def self.state = [@a, @b, @t]", *items].join("\n").gsub(/^/, "  ")}\nend"
  end

  # 本体の文。x は本体のローカル変数
  def run
    case @rng.rand(14)
    when 0 then "@a = #{id}"
    when 1 then "@t = { k: @a, n: #{id} }"
    when 2 then "puts \"b#{id} \#{@a.inspect}\""
    when 3 then "[1, 2].each { |i| @b = [@b, i, #{id}] }"
    when 4 then "$log << #{id}"
    when 5 then "x = #{id}\np x\nx += 1\n@b = x"
    when 6 then "p Pt.new(#{id}).x, \"\#{Pt.new(1)}\""
    when 7 then "if @a\n  puts #{id}\nelse\n  @a = [#{id}]\nend"
    when 8 then "@b = ->(v) { #{call("v")} }"
    when 9 then "begin; p #{call(id)}; rescue NoMethodError => e; puts \"no \#{e.message}\"; end"
    else "p #{call(id)}"
    end
  end

  # たいていは定義した後の関数を、ときどき、まだ定義していない関数を呼ぶ
  def call(arg)
    f = @defined.empty? || chance(0.15) ? pick(NAMES) : pick(@defined)
    "#{pick(["", "", "", "", "self."])}#{f}(#{arg})"
  end

  def function
    names = chance(0.1) ? NAMES : NAMES - @defined
    return run if names.empty?

    f = pick(names)
    body = pick(["[v, #{id}, @a]", "(@b = v; #{id})", "[#{call("v")}, #{id}]", "\"\#{v}-#{id}\""])
    @defined |= [f]
    "def self.#{f}(v = 0) = #{body}"
  end

  def method = "def #{pick(NAMES - ["name"])}(v = 0) = [:im, v, #{id}]"

  def const
    k = id
    line = pick(["K#{k} = #{k}", "K#{k} = @a", "K#{k} = [#{k}].freeze", "K#{k} = #{call(k)}", *(["p(#{pick(@consts)})"] unless @consts.empty?)])
    @consts << "K#{k}" if line.start_with?("K")
    line
  end

  def other
    pick(["attr_accessor :w", "attr_reader :a", "class << self; def #{pick(NAMES)}(v = 0) = :meta; end", "class << self; attr_reader :a; end", "module_function", "private",
          "class In; def z = 1; end", *(["private_constant :#{pick(@consts)}"] unless @consts.empty?)])
  end
end

dir = File.join(ROOT, "build", "body-check")
FileUtils.mkdir_p(dir)
rng = Random.new(opts[:seed])
queue = Queue.new
opts[:count].times { |i| queue << [i, BodyProgram.new(rng).source] }
same = Queue.new
bad = Queue.new
Array.new([Etc.nprocessors, 4].min) do
  Thread.new do
    until queue.empty?
      i, source = queue.pop(true) rescue break
      src = File.join(dir, "case#{i}.rb")
      File.write(src, source)
      json = begin
        JSON.generate(SpinelAst.program(source, src))
      rescue SpinelAst::Unsupported
        next
      end
      lean = run_lean(json, "cruby", timeout: 20)
      next if %w[LeanOutOfModel LeanOutOfFuel].include?(lean.exc)

      cruby = run_cruby(src, timeout: 20)
      cruby.stdout == lean.stdout && cruby.status == lean.status && cruby.exc == lean.exc ? same << i : bad << "#{src}\n  CRuby  #{cruby.show}\n  意味論 #{lean.show}"
    end
  end
end.each(&:join)

abort [*Array.new(bad.size) { bad.pop }, "body-check: 違う結果になりました（--seed #{opts[:seed]}）"].join("\n") unless bad.empty?
abort "body-check: 比べられたものが少なすぎます（#{same.size} / #{opts[:count]} 本）" if same.size < opts[:count] / 8
puts "body-check: #{opts[:count]} 本を作り、読めて意味論で定まる #{same.size} 本は CRuby と全部同じ"
