# frozen_string_literal: true

# `m` のつく `.*` を含む正規表現の、探し始める位置のランダムな差分テスト（docs/decisions/2027-01-01-object-show-order-keys.md）。
#
# CRuby は、先頭が `m` のつく `.*` の正規表現を、探し始めの位置（前へ探すときは、始めの文字が1バイトならその次の位置も）でしか試さない。
# ランダムな正規表現と文字列で `rindex`・`index`・`scan` などを呼び、CRuby（このプロセス）と意味論（CRuby モード）の答えを比べる。Spinel は
# ふつうに探すので比べない。意味論の対象外になった呼び出しは数だけを示す。
#
#   harness/regexp_lead_check.rb [--seed N] [--count N]

require_relative "runners"
require "optparse"

seed = 1
count = 1000
OptionParser.new do |o|
  o.on("--seed N", Integer) { |v| seed = v }
  o.on("--count N", Integer) { |v| count = v }
end.parse!

$VERBOSE = nil
Encoding.default_external = Encoding::UTF_8
RNG = Random.new(seed)
def pick(xs) = xs.sample(random: RNG)

def atom(depth)
  case RNG.rand(depth.positive? ? 15 : 7)
  when 0, 1, 2 then pick(%w[.* .* .* .+ .*? .? .{2} .{0,2}])
  when 3 then pick(%w[a b x é])
  when 4 then pick(%w[\\b \\B ^ $ \\A \\z \\Z (?=b) (?!x) (?<=a) (?<!x) (?=.*b) \\K])
  when 5 then pick(%w[a? b* [ab] x{0}])
  when 6 then ""
  when 7, 8 then "(?:#{sequence(depth - 1)})#{pick(["", "", "?", "*", "+", "{1,2}"])}"
  when 9, 10 then "(#{sequence(depth - 1)})#{pick(["", "", "?", "+"])}"
  when 11 then "(?:#{sequence(depth - 1)}|#{sequence(depth - 1)})"
  when 12 then "(?>#{sequence(depth - 1)})"
  when 13 then "(?m:#{sequence(depth - 1)})"
  else pick(%w[(.*)b\\1 (.*)a\\2 (?:.*)+ (?:.+)*])
  end
end

def sequence(depth) = Array.new(RNG.rand(1..3)) { atom(depth) }.join

TEXTS = ["ab", "abab", "xab", "b\nab", "éab", "aéb", "", "a b x", "xbéa"].freeze
CALLS = ["s.rindex(r)", "s.rindex(r, -2)", "s.byterindex(r)", "s.rpartition(r)", "s.index(r)", "s.index(r, 1)", "s[r]", "s.scan(r).size",
         "s.sub(r, \"_\")", "s.byteindex(r)"].freeze

# [プログラム, CRuby の出力] の並び。CRuby が断る正規表現と、例外になる呼び出しは作り直す
jobs = []
while jobs.size < count
  source = sequence(2) + pick(["b", "", "b", "a"])
  next unless source.include?(".")

  text = pick(TEXTS)
  call = pick(CALLS)
  begin
    shown = eval("s = #{text.inspect}; r = /#{source}/m; (#{call}).inspect", binding, __FILE__, __LINE__)
  rescue SyntaxError, StandardError
    next
  end
  jobs << ["s = #{text.inspect}\nr = /#{source}/m\np(#{call})\n", "#{shown}\n"]
end

results = Array.new(jobs.size)
queue = Queue.new
jobs.each_index { |i| queue << i }
queue.close
Array.new(4) do
  Thread.new do
    while (i = queue.pop)
      code, expected = jobs[i]
      begin
        program = SpinelAst.program(code, "regexp_lead.rb")
      rescue SpinelAst::Unsupported
        results[i] = :unread
        next
      end
      json = ProgramInput.ruby_json(JSON.generate(SpinelAst.with_input(program, ProgramInput.new), max_nesting: 0), "cruby")
      out, err, = Open3.capture3(LEAN_SEM, "cruby", stdin_data: json)
      results[i] = out == expected ? :ok : err.include?("OutOfModel") ? :out : "#{code}CRuby:  #{expected}意味論: #{out}#{err}"
    end
  end
end.each(&:join)

bad = results.grep(String)
bad.first(5).each { puts _1, "" }
abort "regexp-lead-check: #{bad.size} 個が CRuby と違う（--seed #{seed}）" if bad.any?
puts "regexp-lead-check: ok（#{count} 個の呼び出しのうち、CRuby と一致 #{results.count(:ok)} 個、対象外 #{results.count(:out)} 個、読めない #{results.count(:unread)} 個）"
