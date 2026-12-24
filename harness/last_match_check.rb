# frozen_string_literal: true

# `$~`・`$1` を読むメソッドの中の、`$~` を書くメソッドの読み方のランダムな差分テスト（docs/decisions/2026-12-24-last-match.md）。
#
#   $CRUBY harness/last_match_check.rb [--seed N] [--count N]
#
# 文字列・Symbol・配列・Hash に、正規表現やほかの値を渡す呼び出しを並べ、間で `$~` を出力するプログラムを作る。
# CRuby と意味論（CRuby モード）、最後まで動いたものは Spinel とも、出力を比べる。
# harness/source_rewrite_last_match.rb が書き換えない形（`s[re] = v`・2つの引数の byteindex など）も混ぜる。
# それを黙って読むと、`$~` が古いままになって違いが出る。

require "etc"
require_relative "runners"

seed = 1
count = 160
args = ARGV.dup
until args.empty?
  case args.shift
  when "--seed" then seed = Integer(args.shift)
  when "--count" then count = Integer(args.shift)
  else abort "usage: harness/last_match_check.rb [--seed N] [--count N]"
  end
end

class LastMatchProgram
  TEXTS = %w[abcabc xbz a1b22 zz].map(&:inspect).push('""').freeze
  RES = ["/b(.)/", "/a/", "/z/", "/(\\d)+/", "/(x)|b/", "/^/", "/[ab](?<n>.)?/"].freeze
  PLAIN = RES - ["/[ab](?<n>.)?/"]
  OTHERS = ['"b"', '"z"', "1", "0..1", "-1"].freeze
  SHOW = ["p $~ && $~[0]", "p $1", "p [$~ && $~.begin(0), $&]", "p $~.nil?"].freeze
  HEAD = "RES = [/b(.)/, /z/, /a/]\nLAST = /c(.)?/\n"

  def initialize(rng)
    @rng = rng
    # Regexp が変数に入るプログラムと、入らないプログラム
    @stored = @rng.rand < 0.5
  end

  def source
    # 読まない形が1つでもあると全体を読まないので、混ぜるのは5本に1本
    @odd = @rng.rand < 0.2
    # 添字だけのプログラム。書き換えがなくても読めてしまうので、`$~` が変わらない誤りが見える
    @index = @rng.rand < 0.15
    defs = Array.new(4) do |i|
      body = Array.new(3 + @rng.rand(4)) { "  #{statement}\n  #{pick(SHOW)}\n" }.join
      "def m#{i}(s, k, w)\n  \"seed\" =~ /#{pick(%w[e q])}/\n#{body}end\n"
    end
    calls = Array.new(6) { "begin; m#{@rng.rand(4)}(#{pick(TEXTS)}, #{key}, #{pick(['"abc"', ":cab", "nil", "3", '"zz"'])}); rescue TypeError, NoMethodError, IndexError => e; p e.class; end\n" }
    "#{HEAD if @stored}#{defs.join}#{calls.join}"
  end

  private

  def key = @stored ? pick(RES + OTHERS + ["LAST", "RES[1]"]) : pick(OTHERS)

  def re = @stored ? pick(RES + %w[LAST RES[0] k]) : pick(RES)

  def arg = @rng.rand < 0.7 ? re : pick(OTHERS)

  def statement
    return pick(["p s[#{arg}]", "p s[k]", "p s[#{pick(PLAIN)}, 1]", "p [s, \"cab\"].map { |t| t[#{arg}] }"]) if @index
    return odd if @odd && @rng.rand < 0.3

    case @rng.rand(19)
    when 0, 1 then "p s[#{arg}]"
    when 2 then "p s[k]"
    when 3 then "p s.slice(#{arg})"
    when 4 then "p s[#{pick(PLAIN)}, #{pick(%w[0 1])}]"
    when 5 then "p s.partition(#{pick([re, '"b"'])})"
    when 6 then "p s.rpartition(#{pick([pick(RES), '"b"'])})"
    when 7 then "p s.start_with?(#{pick([re, '"a"', "#{pick(RES)}, \"x\"", "\"x\", #{pick(RES)}", "#{pick(RES)}, #{pick(RES)}"])})"
    when 8 then "p s.byteindex(#{pick([pick(RES), '"b"'])}), s.byterindex(#{pick([pick(RES), '"b"'])})"
    when 9 then "p(#{re} === #{pick(%w[s w nil 1 :abc])})"
    when 10 then "p((case #{pick(%w[s w])} when #{pick(['"abc"', "nil", re])} then :one when #{@stored ? pick([re, "*RES", "k"]) : re}, #{pick([re, "3", "String"])} then [:two, $~ && $~[0]] else :none end))"
    when 11 then "t = s.dup\n  p t.slice!(#{pick([pick(RES), '"b"', "0"])}), t"
    when 12 then "p s.gsub(#{pick(PLAIN)}).with_index#{pick(["", "(2)"])} { |m, i| \"\#{i}\#{$~[0]}\" }"
    when 13 then "p s.match(#{re}) { |m| m[0] }"
    when 14 then "p s.split(#{pick(RES)})\n  s =~ #{pick(RES)}"
    when 15 then "p [s, \"cab\"].map { |t| t[#{arg}] }"
    when 16 then "p [s, \"cab\"].grep(#{re})"
    when 17 then "p({ \"b\" => 1 }[\"b\"], [4, 5][1], s[0, 2])"
    else "p s.index(#{pick([pick(RES), '"b"'])})"
    end
  end

  # `$~` を書くが、書き換えない形
  def odd
    pick(["t = s.dup\n  t[#{pick(RES)}] = \"Q\"", "t = s.dup\n  t[/b/] += \"Q\"", "p s&.[](#{pick(RES)})", "p s.byteindex(#{pick(RES)}, 1)", "p s.split(#{pick(RES)})",
          "p [s].any?(#{pick(RES)})", "p [s].grep(#{pick(RES)}) { |x| x }", "p s.send(:[], #{pick(RES)})", "t = s.dup\n  t[#{pick(RES)}], u = \"Q\", 1", "f = proc { s[#{pick(RES)}] }\n  p f.call", "p s.slice(*[#{pick(RES)}])"])
  end

  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
sources = Array.new(count) { LastMatchProgram.new(rng).source }
build = File.join(ROOT, "build", "last_match_check")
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
      want = run_cruby(path, timeout: 30)
      got = run_lean(json, "cruby", timeout: 60)
      cut = got.exc == "LeanOutOfModel"
      bad = cut ? !want.stdout.start_with?(got.stdout) : want.to_h != got.to_h
      next [i, :bad, "CRuby: #{want.show}\n意味論: #{got.show}"] if bad
      next [i, :cut, got.show] if cut

      native = run_spinel(path, build)
      # Spinel が読めないもの・Spinel のバグは、CRuby との一致だけを見る
      [i, native.to_h == want.to_h ? :same : :other, "CRuby: #{want.show}\nSpinel: #{native.show}"]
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
  puts sources[i], why
  abort "last-match-check: #{i} 本目で違う出力になりました（--seed #{seed}）"
end
if ENV["SHOW"]
  results.each { |i, k, why| puts "#{i} #{k} #{why.to_s[0, 700]}" if k.to_s == ENV["SHOW"] }
end
n = results.map { _1[1] }.tally
abort "last-match-check: 最後まで比べられたものがありません" unless n[:same]
puts "last-match-check: ok（#{count} 本のうち、3つとも一致 #{n[:same]} 本、CRuby と意味論だけ一致 #{n[:other] || 0} 本、途中で対象外 #{n[:cut] || 0} 本（そこまでは一致）、読めない #{n[:unread] || 0} 本）"
