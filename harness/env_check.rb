#!/usr/bin/env ruby
# frozen_string_literal: true

# ENV を代わりのオブジェクトにする書き換え（harness/source_rewrite_env.rb）のランダムな差分テスト（CRuby と、書き換えた後の CRuby と、意味論）。
# 起動したときの環境変数は動かす環境で違うので、どのプログラムも、はじめに ENV を空にする。
#
#   $CRUBY harness/env_check.rb [--seed N] [--count N]

require "etc"
require "json"
require "optparse"
require_relative "ast"
require_relative "runners"
require_relative "rewrite_output"

class EnvProgram
  NAMES = ['"A"', '"B"', '"C"', '"zz"', "k", '"é"', '"a b"'].freeze
  ODD = [":A", "nil", "1", "1.5", "true", '"x\0"', "[1]", "{}", "K.new", "K"].freeze
  VALUES = ['"1"', '"2"', '""', "s", '"é"', '"x=y"', "nil"].freeze
  BLOCKS = ['{ |a, b| a == "A" }', '{ |a, b| b == "1" }', "{ |a, _| a > \"A\" }", "{ false }", "{ true }", "{ |a| p a; a }"].freeze

  def initialize(rng) = @rng = rng

  def source
    lines = Array.new(7) { "begin; #{line}; rescue TypeError, ArgumentError, KeyError, NoMethodError => x; p x.class, x.message; end" }
    ["ENV.clear", "class K; def inspect = \"K!\"; end", "k = \"A\"", "s = +\"s\"", "f = #{pick(%w[true false])}", "e = f ? ENV : { \"A\" => \"h\" }", "def env = (print \".\"; ENV)", "ENV[\"B\"] = \"2\"", "ENV[k] = \"1\"", *lines, "p ENV.to_h"].join("\n") + "\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]
  def name = @rng.rand(8).zero? ? pick(ODD) : pick(NAMES)
  def value = @rng.rand(9).zero? ? pick(ODD) : pick(VALUES)
  def on = pick(%w[ENV ENV ENV e env])
  def hash = pick(["{ #{name} => #{value} }", "{ #{name} => #{value}, #{name} => #{value} }", "{}", "ENV.to_h.merge(\"C\" => \"c\")", "5", "nil", "{ \"A\" => \"n\" }"])

  def line
    case @rng.rand(20)
    when 0 then "p(#{on}[#{name}] = #{value})"
    when 1 then "p #{on}[#{name}], #{on}.fetch(#{name}, #{value})"
    when 2 then "p #{on}.fetch(#{name})#{pick(["", " { |q| [q, 1] }"])}"
    when 3 then "p #{on}.#{pick(%w[key? has_key? include? member? value? has_value? key assoc rassoc])}(#{name})"
    when 4 then "p #{on}.delete(#{name})#{pick(["", " { |q| q }"])}"
    when 5 then "p ENV.#{pick(%w[update merge!])}(#{[hash, hash].first(@rng.rand(3)).join(", ")})#{pick(["", "", " { |q, o, n| p [q, o, n]; o }", " { nil }"])}"
    when 6 then "p ENV.replace(#{hash})"
    when 7 then "p #{on}.#{pick(%w[select filter reject])} #{pick(BLOCKS)}"
    when 8 then "p ENV.#{pick(%w[select! filter! reject! delete_if keep_if])} #{pick(BLOCKS)}"
    when 9 then "p ENV.#{pick(%w[values_at slice except])}(#{Array.new(@rng.rand(3)) { name }.join(", ")})"
    when 10 then "p #{on}.#{pick(%w[keys values size length empty? to_a invert to_h inspect])}"
    when 11 then "p #{on}.#{pick(%w[each each_pair each_key each_value])} { |q, r| p [q, r] }"
    when 12 then "p ENV.#{pick(%w[each each_pair map flat_map])} { |a, b| p [a, b] }"
    when 13 then "p ENV.#{pick(["shift", "clear", "rehash", "dup", "clone", "freeze", "to_s", "frozen?", "class", "fetch", "key?", "to_hash"])}"
    when 14 then "p ENV.#{pick(["count", "first", "sort", "min", "max", "to_a.last", "count { |a, b| b }", "find { |a, b| b == \"1\" }", "any? { |a, b| a == \"B\" }", "all? { |a, b| b }", "sort_by { |a, b| b }", "group_by { |a, b| b.size }", "partition { |a, b| b == \"2\" }", "each_with_index { |x, i| p x, i }", "each_with_object([]) { |(a, b), r| r << a }", "sum { |a, b| b.size }", "to_h { |a, b| [b, a] }", "filter_map { |a, b| b }", "grep(Array)", "reduce { |a, b| b }"])}"
    when 15 then "x = [e, 1, \"s\"]; p x.map { |y| y.class }, e.equal?(ENV), x.include?(e)"
    when 16 then "p(#{on}[#{pick(NAMES)}] ||= #{value})"
    when 17 then "p \"#{'#'}{ENV}\", ENV.store(#{name}, (s << \"!\"; #{value})), s"
    when 18 then "p({ \"Z\" => \"z\" }.#{pick(%w[merge update])}(#{on}), Hash(#{on}), { **#{on}, y: 1 })"
    else "ENV.each { |a, b| ENV.delete(\"B\"); ENV[\"n\"] = \"3\"; p a }"
    end
  end
end

# replace は、組ごとに名前を先に調べる。[]= と update は、値の型を名前の \0 より先に調べる（docs/decisions/2026-12-29-stdin-limit-env-replace.md）
FOUND = [<<~'RUBY'].freeze
  ENV.clear
  def t
    p yield
  rescue TypeError, ArgumentError => x
    p x.class, x.message
  end
  t { ENV.replace({ "A" => "1", "x\0" => 1 }) }
  t { ENV.replace({ "B" => 1, "x\0" => "1" }) }
  t { ENV.replace({ "x\0" => nil }) }
  t { ENV.update({ "x\0" => 1 }) }
  t { ENV["x\0"] = 1 }
  p ENV.to_h
RUBY

if $PROGRAM_NAME == __FILE__
  opts = { seed: 7, count: 200 }
  OptionParser.new do |o|
    o.on("--seed N", Integer) { opts[:seed] = _1 }
    o.on("--count N", Integer) { opts[:count] = _1 }
  end.parse!
  rng = Random.new(opts[:seed])
  sources = FOUND + Array.new(opts[:count]) { EnvProgram.new(rng).source }
  bad = sources.find { !Prism.parse(_1).success? }
  abort "env-check: 作ったプログラムに文法の誤りがあります\n#{bad}" if bad
  compare_rewrites("env-check", sources, "seed #{opts[:seed]}")
end
