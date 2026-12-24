# frozen_string_literal: true

# `$~`・`$1` を読むメソッドの中の、`$~` を書くメソッドの読み方のランダムな差分テスト（docs/decisions/2026-12-24-last-match.md・2026-12-25-regexp-forms.md）。
#
#   $CRUBY harness/last_match_check.rb [--seed N] [--count N]
#
# 文字列・Symbol・配列・Hash に、正規表現やほかの値を渡す呼び出しを並べ、間で `$~` を出力するプログラムを作る。
# CRuby と意味論（CRuby モード）、最後まで動いたものは Spinel とも、出力を比べる。
# harness/source_rewrite_last_match.rb が書き換えない形（`s[re] += v`・`s&.[](re)` など）も混ぜる。
# それを黙って読むと、`$~` が古いままになって違いが出る。

require_relative "random_compare"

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
  TEXTS = %w[abcabc xbz a1b22 zz aéb1].map(&:inspect).push('""').freeze
  RES = ["/b(.)/", "/a/", "/z/", "/(\\d)+/", "/(x)|b/", "/^/", "/[ab](?<n>.)?/"].freeze
  PLAIN = RES - ["/[ab](?<n>.)?/"]
  OTHERS = ['"b"', '"z"', "1", "0..1", "-1"].freeze
  SHOW = ["p $~ && $~[0]", "p $1", "p [$~ && $~.begin(0), $&]", "p $~.nil?", "p $+, \"<\#$+>\"", "p Regexp.last_match(k.is_a?(Integer) ? k : 0)"].freeze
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

    case @rng.rand(26)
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
    when 18 then "t = s.dup\n  t[#{pick(RES)}] = #{pick(['"Q"', '""', '"éé"'])}\n  p t"
    when 19 then "p s.#{pick(%w[byteindex byterindex])}(#{pick([pick(RES), '"b"'])}, #{@rng.rand(-6..6)})"
    when 20 then "t = s.dup\n  p t.slice!(#{re}, #{@rng.rand(-2..2)}), t"
    when 21 then "$~ = #{pick(["nil", "s.match(#{pick(RES)})", "k"])}"
    when 22 then "o = $~\n  p s =~ #{pick(RES)}\n  $~ = o"
    when 23 then "p s.rpartition(#{re}), k.is_a?(Regexp)#{", $~.is_a?(MatchData)" if @odd}"
    when 24 then "2.times { |i| p(s =~ /\#{i}|#{pick(%w[a b])}(.)?/o) }"
    else "p s.index(#{pick([pick(RES), '"b"'])})"
    end
  end

  # `$~` を書くが、書き換えない形
  def odd
    pick(["t = s.dup\n  t[/b/] += \"Q\"", "p s&.[](#{pick(RES)})", "p s.split(#{pick(RES)})",
          "p [s].any?(#{pick(RES)})", "p [s].grep(#{pick(RES)}) { |x| x }", "p s.send(:[], #{pick(RES)})", "t = s.dup\n  t[#{pick(RES)}], u = \"Q\", 1", "f = proc { s[#{pick(RES)}] }\n  p f.call", "p s.slice(*[#{pick(RES)}])"])
  end

  def pick(xs) = xs[@rng.rand(xs.size)]
end

rng = Random.new(seed)
RandomCompare.compare("last-match-check", seed, Array.new(count) { LastMatchProgram.new(rng).source })
