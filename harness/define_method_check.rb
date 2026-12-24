# frozen_string_literal: true

# `define_method` を `def` にする書き換え（harness/source_rewrite_define_method.rb）で、できるメソッド・動く順・例外が変わらないかの
# ランダムな差分テスト（docs/decisions/2026-12-24-define-method.md）。
#
#   $CRUBY harness/define_method_check.rb [--seed N] [--count N]
#
# 直接書く形・`each` で並べる形・クラスの関数（自分・上のクラス・extend したモジュール）から呼ぶ形を混ぜたクラスを作り、書き換えの前と後を
# CRuby で動かして、出力が同じかを比べる。ブロックには、外の変数を読み書きするもの、next・break・return で抜けるものを混ぜる。

require "optparse"
require_relative "ast"
require_relative "rewrite_output"

opts = { seed: 1, count: 300 }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
end.parse!

class DefineMethodProgram
  PARAMS = [["", ""], ["", ""], ["|a|", "1"], ["|a, b = 2|", "3"], ["|a, *r|", "4, 5"], ["|a, k: 6|", "7, k: 8"], ["|(a, b)|", "[9, 10]"], ["|a, &b|", "11"]].freeze

  def initialize(rng)
    @rng = rng
    @names = []
    @n = 0
  end

  def source
    @macros = Array.new(1 + @rng.rand(3)) { |i| macro(i) }
    body = Array.new(2 + @rng.rand(5)) { statement }
    shared, own = @macros.partition { |m| m[:where] == :module }
    up, own = own.partition { |m| m[:where] == :super }
    late = chance(0.3) ? late_call : nil
    <<~RUBY
      LOG = []
      def note(v) = (puts "note \#{v.inspect}"; v)
      LIST = %i[l1 l2].freeze
      module Macros
      #{shared.map { _1[:text] }.join("\n")}
      end
      class Base
      #{up.map { _1[:text] }.join("\n")}
        def initialize = @v = 1
        def show(x) = "show \#{x}"
      end
      class Item < Base
        extend Macros
      #{own.map { _1[:text] }.join("\n")}
        seen = 0
      #{body.join("\n")}
        puts "seen \#{seen}"
      end
      #{late}
      o = Item.new
      #{@names.shuffle(random: @rng).flat_map { |n, args| calls(n, args) }.join("\n")}
      p LOG, o.instance_variables, Item.instance_methods(false).sort
    RUBY
  end

  private

  def pick(list) = list[@rng.rand(list.size)]
  def chance(p) = @rng.rand < p
  def fresh = "f#{@n += 1}"

  def calls(n, args)
    c = "o.#{n}#{"(#{args})" unless args.empty?}"
    c = "o.#{n.chomp("=")} = 5" if n.end_with?("=")
    rescued = ->(x) { "begin; p((#{x})); rescue ArgumentError, NoMethodError, TypeError, FrozenError => e; puts e.class, e.message; end" }
    [rescued.(c), *(rescued.("o.#{n}(1, 2, 3)") if chance(0.15) && !n.end_with?("=")), *(rescued.(c) if chance(0.4))]
  end

  # ブロックの本体。vars は外の変数
  def block(vars, params)
    has = params.empty? ? [] : ["a"]
    v = pick(vars + has + ["@v"])
    one = pick([v, "[#{(vars + has).join(", ")}]", "\"\#{#{v}}!\"", "show(#{v})", "@v += 1", "(LOG << #{v}; LOG.size)", "[1, 2].map { |x| [x, #{v}] }", "self.class", "[self.class.name, __method__]", "{ v: #{v} }", "#{v}.to_s"])
    out = case @rng.rand(7)
          when 0 then "next #{one} if @v == 1; :after"
          when 1 then "return #{one}; :never"
          when 2 then "break #{one} if @v < 3; :end"
          when 3 then "[1, 2].each { |x| next if x == 1; LOG << x }; #{one}"
          when 4 then "\n    # comment }\n    r = #{one}\n    r\n  "
          else one
          end
    [params, out].reject(&:empty?).join(" ")
  end

  def maker(name, vars, singleton: false)
    ps, args = pick(PARAMS)
    b = block(vars, ps)
    fun = singleton ? "define_singleton_method" : "define_method"
    text = pick(["#{fun}(#{name}) { #{b} }", "#{fun} #{name} do #{b} end", "#{fun}(#{name}, &proc { #{b.gsub(/\breturn\b/, "next")} })", "#{fun}(#{name}, lambda { #{b} })"])
    [text, args]
  end

  # クラスの関数。names は、引数の名前から作るメソッドの名前と引数
  def macro(i)
    where = pick(%i[own super module])
    made = []
    kind = @rng.rand(4)
    extra = pick(["", ", x", ", x = note(20)", ", x: 21"])
    params = kind == 3 ? "*names" : "name#{extra}"
    vars = kind == 3 ? ["n"] : ["name", *("x" unless extra.empty?)]
    lines = []
    lines << "LOG << [:m#{i}, #{vars[0]}]" if chance(0.4) && kind != 3
    if kind == 1
      lines << "cell = 0"
      lines << "cell += 5" if chance(0.5)
      vars << "cell"
      lines << "define_method(\"\#{name}_inc\") { cell += 1 }"
      made << ["%s_inc", ""]
    end
    if kind == 2
      lines << "full = \"\#{name}_full\""
      text, args = maker("full", vars)
      lines << text
      made << ["%s_full", args]
    end
    if kind == 3
      text, args = maker(pick(["n", "\"\#{n}\"", ":\"\#{n}\""]), vars)
      lines << "names.each { |n| #{text} }"
      made << ["%s", args]
    else
      text, args = maker("name", vars)
      lines << text
      made << ["%s", args]
      lines << "attr_accessor :\"\#{name}_at\"" if chance(0.3)
      if chance(0.3)
        lines << "define_method(\"\#{name}=\") { |v| @v = [name, v] }"
        made << ["%s=", ""]
      end
    end
    lines << "cell = 50" if kind == 1 && chance(0.5)
    { name: "m#{i}", where: where, text: "  def #{"self." unless where == :module}m#{i}(#{params})\n    #{lines.join("\n    ")}\n  end", made: made, rest: kind == 3, extra: extra }
  end

  def use(m)
    names = Array.new(m[:rest] ? 1 + @rng.rand(3) : 1) { fresh }
    names.each { |n| m[:made].each { |form, args| @names << [form.sub("%s", n), args] } }
    more = case m[:extra]
           when ", x" then ", #{pick(["1", "\"s\"", "[1, 2]", "note(3)", "nil"])}"
           when ", x = note(20)" then chance(0.5) ? ", note(4)" : ""
           when ", x: 21" then chance(0.5) ? ", x: note(5)" : ""
           else ""
           end
    "#{m[:name]} #{names.map { ":#{_1}" }.join(", ")}#{more unless m[:rest]}"
  end

  def late_call = "Item.#{use(pick(@macros))}"

  def statement
    case @rng.rand(5)
    when 0
      n = fresh
      text, args = maker(pick([":#{n}", "\"#{n}\"", ":\"#{n}\""]), ["seen"])
      @names << [n, args]
      "  #{text}"
    when 1
      ns = [fresh, fresh]
      text, args = maker(pick(["n", "\"\#{n}\""]), %w[n seen])
      ns.each { @names << [_1, args] }
      list = pick(["%i[#{ns.join(" ")}]", "%w[#{ns.join(" ")}]", "[:#{ns[0]}, \"#{ns[1]}\"]"])
      "  #{list}.each { |n| seen += 1; #{text} }"
    when 2
      ns = [fresh, fresh]
      text, args = maker("n", %w[n w])
      ns.each { @names << [_1, args] }
      list = pick(["[[:#{ns[0]}, 1], [:#{ns[1]}, \"w\"]]", "({ #{ns[0]}: note(1), #{ns[1]}: [2] })"])
      "  #{list}.each do |n, w|\n    #{text}\n  end"
    when 3 then "  seen += note(1)"
    else "  #{use(pick(@macros))}"
    end
  end
end

rng = Random.new(opts[:seed])
changed = cut = 0
opts[:count].times do |i|
  source = DefineMethodProgram.new(rng).source
  before, status = output(source)
  abort "define-method-check: 作ったプログラムが動きません\n#{source}\n#{before}" unless status == 0

  root = Prism.parse(source).value
  local = SourceRewrite::BodyLocalPass.new(source, root, SourceRewrite::Counter.new(0, {})).run
  rewritten = SourceRewrite::DefineMethodPass.new(local, Prism.parse(local).value, SourceRewrite::Counter.new(100, {})).run
  next if rewritten.match?(/\bdefine_(?:singleton_)?method\b(?!")/)

  changed += 1
  after, status = output(rewritten)
  cut += 1 if status == 3
  next if status == 3 ? before.start_with?(after) : status == 0 && before == after

  puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
  abort "define-method-check: #{i} 本目で違う出力になりました（--seed #{opts[:seed]}）"
end
abort "define-method-check: 書き換えたものが少なすぎます（#{changed} 本）" if changed < opts[:count] / 2
puts "define-method-check: #{opts[:count]} 本を作り、書き換えた #{changed} 本（途中で対象外になった #{cut} 本を含む）は全部同じ"
