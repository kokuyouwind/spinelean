# frozen_string_literal: true

# instance_exec・instance_eval、Method の値、中身のわからない Proc を `&` で渡す形の、ランダムな差分テスト
# （docs/decisions/2026-12-24-instance-exec.md）。
#
# 受け手（ユーザーのクラスのオブジェクト・組み込みの値）、ブロックの本体、呼び方をランダムに組み合わせたプログラムを作り、値・書き換えた後の
# 中身・例外のクラスを、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）で比べる。Spinel が CRuby と違う形は
# --cruby-only だけで作る。
#
#   harness/instance_exec_check.rb [--seed N] [--count N] [--cruby-only]

require_relative "runners"

seed = 1
count = 200
cruby_only = false
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  when "--cruby-only" then cruby_only = true
  else abort "usage: harness/instance_exec_check.rb [--seed N] [--count N] [--cruby-only]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
int = -> { rng.rand(-3..6).to_s }

HEAD = <<~RUBY
  class C
    attr_accessor :v
    def initialize(v); @v = v; end
    def up(n = 1); @v += n; end
    def twice = @v * 2
    def add(a, b) = a + b + @v
    def run(&b) = instance_exec(@v, &b)
    def all(*xs, &b) = xs.map { |x| instance_exec(x, &b) }
    def each_of(*xs) = xs.map { |x| yield(x, @v) }
  end
  class D < C
    def twice = @v * 20
    def add(a, b) = super(a, b) * 2
  end
  class T; def self.neg(x) = -x; end
  def dbl(x) = x * 2
  def sum2(x, y) = x + y
RUBY

# self（C か D のオブジェクト）を使う式。x はブロックの引数、o は外の変数
inner = lambda do |depth|
  forms = ["@v", "v", "twice", "x", "o", int.(), "add(x, #{int.()})", "up(x)", "self.v", "(@v += x)", "(self.v = x)", "(x > 1 ? twice : @v)", "dbl(x)",
           "[1, 2].map { |y| y + @v }.sum", "[@v, x].max"]
  return pick.(forms) if depth.zero?

  pick.([-> { "#{inner.(depth - 1)} + #{inner.(depth - 1)}" }, -> { "C.new(#{int.()}).instance_exec(#{int.()}) { |x| #{inner.(depth - 1)} } + @v" },
         -> { "(o += 1; #{inner.(depth - 1)})" }]).call
end
object = -> { "#{pick.(%w[C D])}.new(#{int.()})" }
exec = lambda do
  body = inner.(rng.rand(0..2))
  body = "(next #{int.()} if x > 2; #{body})" if rng.rand(6).zero?
  body = "(raise ArgumentError if x > 3; #{body})" if rng.rand(6).zero?
  # Spinel は、instance_exec に渡したブロックの break を LocalJumpError にすることがある
  return "c.instance_exec(#{int.()}) { |x| (break #{int.()} if x > 1); #{body} }" if cruby_only && rng.rand(5).zero?

  pick.([-> { "c.instance_exec(#{int.()}) { |x| #{body} }" }, -> { "c.run { |x| #{body} }" }, -> { "c.all(#{int.()}, #{int.()}) { |x| #{body} }" },
         -> { "(x = #{int.()}; c.instance_eval { #{body.gsub(/\bnext #{int.()} if/, 'next 0 if')} })" }, -> { "(f = proc { |x| #{body} }; c.instance_exec(#{int.()}, &f))" },
         -> { "c.each_of(#{Array.new(rng.rand(0..3)) { int.() }.join(', ')}) { |a, b| a * 10 + b + o }" }]).call
end
value = lambda do
  pick.(["#{int.()}.instance_exec(#{int.()}) { |x| self + x }", "\"ab\".instance_eval { size + upcase.size }", "[3, 1, 2].instance_eval { sort + [size] }",
         "[#{int.()}, 2].instance_exec(2) { |x| map { |y| y * x } }"])
end
meth = lambda do
  m = pick.(%w[c.method(:add) c.method(:twice) c.method(:up) T.method(:neg) method(:dbl) method(:sum2) c.method(:v)])
  own = m.start_with?("c.") && !m.include?(":v")
  forms = [-> { "m.call" }, -> { "m.call(#{int.()})" }, -> { "m.call(#{int.()}, #{int.()})" }, -> { "m.arity" }, -> { "m.name" },
           # attr_accessor が作ったメソッドの Method を渡すと、CRuby は ArgumentError、Spinel は値を返す
           -> { cruby_only || m.match?(/dbl|neg|:up/) ? "[#{int.()}, 2].map(&m)" : "m.arity" }]
  forms += [-> { "m.owner" }, -> { "m.unbind.bind(D.new(7)).call(#{int.()}, 1)" }, -> { "m.parameters" }, -> { "m.super_method ? m.super_method.call(1, 2) : 0" },
            -> { "C.instance_method(:add).bind(c).call(#{int.()}, 2)" }, -> { "m.receiver.v" }] if own
  "(m = #{m}; #{pick.(forms).call})"
end
handed = lambda do
  fs = ["proc { |y| y * 2 + o }", "lambda { |y| y - 1 }", "proc { |y, z| [y, z] }", "proc { |y| y > 1 }"]
  call = pick.(["[#{int.()}, 2, 3].map(&g)", "[1, 2].flat_map(&g)", "(1..3).map(&g)", "[3, 1].each(&g)", "[4, 0].select(&g)", "[4, 0].count(&g)",
                "3.times.map(&g)", "[4, 0].partition(&g)", "{ a: 1, b: 2 }.each_value(&g)", "{ a: 1 }.transform_values(&g)"])
  return "(g = [proc { |y, z| [z, y] }, 1][0]; #{pick.(["[[1, 2], [3]].map(&g)", "{ a: 1, b: 2 }.map(&g)"])})" if rng.rand(8).zero?

  "(g = [#{pick.(fs)}, #{pick.(fs)}][#{rng.rand(0..1)}]; #{call})"
end

build = File.join(ROOT, "build", "instance_exec_check")
FileUtils.mkdir_p(build)
ok = true
compare = lambda do |label, expected, actual|
  next if actual.to_h == expected.to_h
  ok = false
  want = expected.stdout.lines
  got = actual.stdout.lines
  i = want.zip(got).index { |a, b| a != b } || want.size
  puts "instance-exec-check: #{label} が違う（#{i + 1} 行目から。#{expected.exc} / #{actual.exc}）:\n期待: #{want[i, 4]&.join}\n実際: #{got[i, 4]&.join}"
end

{ exec: exec, value: value, method: meth, handed: handed }.each do |name, make|
  n = name == :value ? count / 10 : count / 3
  prog = HEAD + Array.new(n) do |i|
    "def case#{i}\n  o = #{int.()}\n  c = #{object.call}\n  p(#{make.call})\n  p o, c.v\nrescue ArgumentError, TypeError, NoMethodError => e\n  puts e.class\nend\ncase#{i}\n"
  end.join
  path = File.join(build, "#{name}_#{seed}#{'_cruby_only' if cruby_only}.rb")
  File.write(path, prog)
  json = JSON.generate(SpinelAst.program(prog, path), max_nesting: 0)
  c = run_cruby(path, timeout: 60)
  abort "instance-exec-check: CRuby の実行が失敗した: #{c.show[0, 300]}" unless c.status.zero?
  compare.call("#{name}: 意味論(cruby) と CRuby", c, run_lean(json, "cruby", timeout: 300))
  compare.call("#{name}: 意味論(spinel) と Spinel", run_spinel(path, build, timeout: 300), run_lean(json, "spinel", timeout: 300)) unless cruby_only
end

abort "instance-exec-check: 失敗" unless ok
puts "instance-exec-check: ok（#{count} 個ほどの呼び出しで CRuby と意味論(cruby)#{cruby_only ? '' : '、Spinel と意味論(spinel)'} が一致）"
