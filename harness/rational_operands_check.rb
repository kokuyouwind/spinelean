# frozen_string_literal: true

# 大きい分子・分母の Rational、Float の相手、数でない相手、無限大や NaN の部分を持つ Complex、数でない値を渡す Rational()・Complex()
# （docs/decisions/2026-12-24-rational-operands.md）のランダムな差分テスト。
#
#   $CRUBY harness/rational_operands_check.rb [--seed N] [--count N]
#
# 1行に1つの式を持つプログラムを作り、意味論の対象外になる行を外してから、CRuby と意味論（CRuby モード）、Spinel と意味論（Spinel モード）を比べる。

require "open3"
require_relative "runners"

seed = 1
count = 300
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/rational_operands_check.rb [--seed N] [--count N]"
  end
end

rng = Random.new(seed)
pick = ->(xs) { xs.sample(random: rng) }
int = -> { (rng.rand(2**pick.([4, 20, 33, 45, 62])) + 1) * pick.([1, -1]) }
rat = -> { "Rational(#{int.()}, #{int.().abs})" }
small = -> { "Rational(#{rng.rand(-20..20)}, #{rng.rand(1..9)})" }
float = -> { pick.(["0.0", "-0.0", "2.5", "-2.5", "0.75", "1.0e20", "Float::INFINITY", "-Float::INFINITY", "Float::NAN"]) }
other = -> { pick.(["nil", "true", "false", ":s", '"x"', '"3"', "[1]", "{ a: 1 }", "(1..2)"]) }
part = -> { pick.([float, float, -> { rng.rand(-9..9).to_s }]).() }
cpx = -> { "Complex(#{part.()}, #{part.()})" }

exprs = Array.new(count) do
  case rng.rand(12)
  when 0..2 then "#{rat.()} #{pick.(%w[+ - * / <=> == < >=])} #{pick.([rat, rat, -> { int.().to_s }]).()}"
  when 3 then rng.rand(3).zero? ? "#{rng.rand(-50..50)}.fdiv(#{small.()})" : "#{int.()} #{pick.(%w[+ - * / <=> == %])} #{rat.()}"
  when 4 then "#{rat.()}.#{pick.(%w[floor ceil round truncate to_i to_f abs abs2 inspect round(2) floor(-2) numerator])}"
  when 5 then "#{pick.([rat, small]).()}.#{pick.(%w[quo div divmod modulo remainder fdiv])}(#{pick.([rat, small, small, -> { rng.rand(1..50).to_s }]).()})"
  when 6, 7 then "#{small.()}.#{pick.(%w[div divmod modulo remainder fdiv quo])}(#{float.()})"
  when 8
    x = pick.([small, -> { "Complex(1, 2)" }]).()
    pick.([-> { "#{x} #{pick.(%w[+ - * / ** <=> == ===])} #{other.()}" }, -> { "#{x}.#{pick.(%w[quo fdiv coerce])}(#{other.()})" },
           -> { "#{small.()}.#{pick.(%w[div divmod modulo remainder])}(#{other.()})" }]).()
  when 9
    x = cpx.()
    pick.([-> { x }, -> { "#{x}.#{pick.(%w[to_s abs finite? infinite? conj -@ real])}" }, -> { "#{x} #{pick.(%w[+ - * /])} #{pick.([cpx, part]).()}" }]).()
  when 10
    f = pick.(%w[Rational Complex])
    v = -> { pick.([other, other, -> { rng.rand(-5..5).to_s }, -> { "2.5" }]).() }
    "#{f}(#{[v.(), (v.() if rng.rand(2) == 1), ("exception: false" if rng.rand(3) == 0)].compact.join(", ")})"
  else
    x = small.()
    pick.([-> { "Math.#{pick.(%w[sqrt exp cos atan])}(#{x})" }, -> { "(case #{pick.([x, "1", "0.5"])} when #{x} then 1 else 2 end)" }, -> { "\"#{int.()}/#{int.().abs}\".to_r" }]).()
  end
end

HEAD = "def t\n  p yield\nrescue => e\n  puts \"\#{e.class}: \#{e.message}\"\nend\n"
program = ->(es) { HEAD + es.map { |i, e| "puts \"@#{i}\"\nt { #{e} }\n" }.join }
build = File.join(ROOT, "build", "rational_operands_check", seed.to_s)
FileUtils.mkdir_p(build)

# mode の意味論で動かし、対象外で止まった行を外して続ける。残った行と、その出力を返す
lean = lambda do |mode|
  rest = exprs.each_with_index.map { |e, i| [i, e] }
  kept = []
  out = +""
  until rest.empty?
    path = File.join(build, "#{mode}.rb")
    File.write(path, program.(rest))
    r = run_lean(JSON.generate(SpinelAst.program(File.read(path), path)), mode, timeout: 300)
    abort "rational-operands-check: 意味論(#{mode}) が動かなかった: #{r.show[0, 300]}" unless r.exc == "LeanOutOfModel" || (r.exc.nil? && r.status.zero?)
    stuck = r.exc && r.stdout.scan(/^@(\d+)$/).flatten.last.to_i
    out << (stuck ? r.stdout[/\A.*?(?=^@#{stuck}$)/m] : r.stdout)
    done = rest.take_while { |i, _| i != stuck }
    kept.concat(done)
    rest = rest.drop(done.size + 1)
  end
  [kept, out]
end

# Spinel のバグ: 数でない値を渡した Rational#coerce が、TypeError でなく、メソッドがないという例外になる（数を渡せば CRuby と同じ値）
NO_COERCE = "NoMethodError: undefined method 'coerce' for an instance of Rational\n"
split = ->(out) { out.split(/^@(\d+)\n/).drop(1).each_slice(2).to_h { |i, s| [i.to_i, s] } }
bad = 0
counts = { "cruby" => ->(path) { run_cruby(path, timeout: 120) }, "spinel" => ->(path) { run_spinel(path, build, timeout: 300) } }.map do |mode, run|
  kept, out = lean.(mode)
  path = File.join(build, "#{mode}-all.rb")
  # Spinel がコンパイルを断る行（`Rational(1, 2) ** {}` など）を外す
  loop do
    File.write(path, program.(kept))
    break unless mode == "spinel"

    said, st = Open3.capture2e("timeout", "-k", "2", "120", ENV.fetch("SPINEL"), path, "-o", File.join(build, "refused.bin"))
    abort "rational-operands-check: Spinel のコンパイルが時間切れになった" if [124, 137].include?(st.exitstatus)
    unless (at = said[/^spinel: .*?\.rb:(\d+): /, 1])
      # `exception: false` のある形を断るときは、Spinel が行を言わない。String を渡す Complex() をまとめて外す
      break unless said.include?("a Complex component given a String") && kept.reject! { |_, e| e.match?(/\AComplex\(.*".*exception: false\)\z/) }

      next
    end
    index = (at.to_i - HEAD.lines.size - 1) / 2
    abort "rational-operands-check: Spinel が式でない所を断った: #{said[0, 300]}" unless index.between?(0, kept.size - 1)
    kept.delete_at(index)
  end
  r = run.(path)
  abort "rational-operands-check: #{mode} の実行が失敗した: #{r.show[0, 300]}" unless r.status == 0
  want = split.(r.stdout)
  got = split.(out)
  kept.each do |i, e|
    next if want[i] == got[i] || (mode == "spinel" && want[i] == NO_COERCE && got[i].start_with?("TypeError: "))

    bad += 1
    puts "rational-operands-check: #{mode} と意味論(#{mode}) が違う: #{e}\n  #{mode}: #{want[i].inspect}\n  意味論: #{got[i].inspect}"
  end
  kept.size
end
abort "rational-operands-check: 失敗（#{bad} 個）" unless bad.zero?
puts "rational-operands-check: ok（#{count} 個の式のうち、CRuby と意味論(cruby) は #{counts[0]} 個、Spinel と意味論(spinel) は #{counts[1]} 個が一致。残りは意味論の対象外）"
