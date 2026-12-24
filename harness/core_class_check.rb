# frozen_string_literal: true

# 組み込みのクラスを開く形・継承する形の書き換え（harness/source_rewrite_core.rb）で、呼ばれるメソッドが変わらないかの
# ランダムな差分テスト（docs/decisions/2026-12-23-core-class-rewrite.md）。
#
#   $CRUBY harness/core_class_check.rb [--seed N] [--count N] [--kind core|implicit]
#
# 同じ名前のメソッドを、組み込みのクラス・それを継承したクラス・ふつうのクラスに重ねて置いたプログラムを作り、いろいろなクラスの値に
# 呼ぶ。定義の間に文を動かすもの、クラスのメソッドを足すものも混ぜる。書き換えの前と後を CRuby で動かして、出力が同じかを比べる。書き換えた後が「意味論の対象外」で止まったら、そこまでを比べる。
#
# `--kind implicit` は、組み込みが中で呼びうる名前を定義し直すプログラムで調べる（harness/implicit_call_program.rb）。種類を書かなければ両方。

require "optparse"
require_relative "source_rewrite"
require_relative "rewrite_output"
require_relative "implicit_call_program"

opts = { seed: 7, count: 1500, kinds: %w[core implicit] }
OptionParser.new do |o|
  o.on("--seed N", Integer) { opts[:seed] = _1 }
  o.on("--count N", Integer) { opts[:count] = _1 }
  o.on("--kind KIND", %w[core implicit]) { opts[:kinds] = [_1] }
end.parse!

class CoreClassProgram
  # 名前と、足りる引数の数
  NAMES = { "foo" => 0, "bar" => 0, "baz" => 1, "size" => 0, "first" => 0, "last" => 0, "sum" => 0, "reverse" => 0, "upcase" => 0, "keys" => 0, "empty?" => 0, "include?" => 1,
            "sort" => 0, "join" => 1, "each_foo" => :block, "map" => :block, "count" => 0, "max" => 0, "[]" => 1, "+" => 1, "<<" => 1, "push" => 1, "tap" => :block }.freeze
  OPENED = %w[Array Hash String Integer Symbol NilClass Object Kernel Comparable Enumerable Range Numeric TrueClass].freeze
  VALUES = ["[3, 1, 2]", "[]", '"abc"', '""', "{ a: 1 }", "5", ":sym", "nil", "(1..3)", "true", "2.5", "[[1], [2]]"].freeze

  def initialize(rng)
    @rng = rng
    @n = 0
    @names = Array.new(1 + @rng.rand(3)) { pick(NAMES.keys) }.uniq
    @classes = {}
    @singletons = ["Array.mk", "String.mk2"]
  end

  def source
    defs = Array.new(1 + @rng.rand(4)) { definition }
    values = VALUES.shuffle(random: @rng).first(4) + @classes.map { |c, base| made(c, base) }
    vars = values.each_with_index.map { |v, i| "v#{i} = #{v}" }
    all = (0...values.size).map { "v#{_1}" }
    calls = Array.new(6 + @rng.rand(6)) { show(all, values) }
    # 定義の間にも文を動かす。そこで作れるのは、もう定義したクラスの値だけ
    defs = defs.flat_map.with_index { |d, i| [d, *(early_calls(i) if @rng.rand < 0.4)] }
    "#{[*defs, *vars, "all = [#{all.join(", ")}]", *calls].join("\n")}\n"
  end

  private

  def pick(list) = list[@rng.rand(list.size)]

  def made(name, base)
    case base
    when "Array" then pick(["#{name}.new([4, 5])", "#{name}.new", "#{name}[1, 2]"])
    when "String" then "#{name}.new(\"xy\")"
    when "Hash" then "#{name}.new"
    else "#{name}.new"
    end
  end

  def early_calls(i)
    values = [pick(VALUES), pick(VALUES)]
    ["e#{i} = #{values[0]}", "f#{i} = #{values[1]}", "all = [e#{i}, f#{i}]", show(["e#{i}", "f#{i}"], values, own: false)]
  end

  def definition
    if @rng.rand < 0.4
      name = "K#{@n += 1}"
      parent = @rng.rand < 0.7 ? pick(%w[Array Hash String]) : pick(@classes.keys + [nil])
      @classes[name] = parent && (@classes.fetch(parent, parent) || "Object")
      head = "class #{name}#{" < #{parent}" if parent}"
      kind = @classes[name]
    else
      kind = pick(OPENED)
      head = "#{%w[Kernel Comparable Enumerable].include?(kind) ? "module" : "class"} #{kind}"
    end
    names = @names.shuffle(random: @rng).first(1 + @rng.rand(2))
    body = names.map { method(_1) }
    body << "  alias al_#{@n += 1} #{pick(names)}" if @rng.rand < 0.1 && names.all?(/\A\w+\z/)
    body << "  private" << method("hid#{@n += 1}") if @rng.rand < 0.1
    if @rng.rand < 0.1
      mod = "M#{@n += 1}"
      head = "module #{mod}\n#{method(pick(NAMES.keys))}\nend\n#{head}"
      body.unshift("  include #{mod}")
    end
    # クラスのメソッド
    if !name && @rng.rand < 0.2
      f = pick(%w[mk mk2])
      body << "  def self.#{f}(x) = [#{@n += 1}, x, #{pick(["self", "name", "self.name", "[1].map { self }", "#{kind == "Array" ? "new(2, x)" : "block_given?"}", "self.mk(3)", "mk2(4)"])}]"
      @singletons << "#{kind}.#{f}"
    end
    # オブジェクトの番地を出力に入れない
    body << "  def to_s = \"obj\"" << "  def inspect = \"obj\"" if name && [nil, "Object"].include?(kind)
    [head, *body, "end"].join("\n")
  end

  def method(name)
    @n += 1
    arity = NAMES.fetch(name, 0)
    inner = pick(["#{@n}", "[#{@n}, #{own_call}]", "[#{@n}, #{own_call}]", "[#{@n}, super]", "[#{@n}, is_a?(Array)]", "[#{@n}, self.class == Array]", "[#{@n}, self]"])
    inner = pick(["[#{@n}, super(x)]", "[#{@n}, super]", "(x = 0; [#{@n}, super])"]) if inner.include?("super") && arity == 1
    case arity
    when 0 then "  def #{name} = #{inner}"
    when 1 then "  def #{name}(x) = #{inner}"
    else pick(["  def #{name}\n    [#{@n}, yield(#{@n})]\n  end", "  def #{name}(&b) = [#{@n}, super]", "  def #{name} = [#{@n}, super]", "  def #{name}(&b) = [#{@n}, super(&b)]", "  def #{name} = [#{@n}, super { |z| z }]"])
    end
  end

  # 値の写しと、クラスで分ける形
  def extra(v, name)
    copy = pick(["#{v}.dup", "#{v}.clone", "#{v}.to_a", "#{v}.to_s"])
    k = pick(@classes.keys + ["Array", "String"])
    pick(["#{copy}.class", "#{copy}.is_a?(#{k})", "#{k} === #{v}", "(case #{v} when #{k} then 1 else 2 end)", "#{v} == #{copy}", "#{v}.respond_to?(:#{name})", ("#{copy}.#{name}" if NAMES[name] == 0), "#{v}.itself.class"].compact)
  end

  def own_call
    name = pick(@names + %w[size class])
    case NAMES[name]
    when 1 then name.match?(/\A\w/) ? "#{name}(1)" : "self#{name == "[]" ? "[0]" : " #{name} self"}"
    when :block then "#{name} { |y| y }"
    else pick([name, "self.#{name}"]).sub(/\Aclass\z/, "self.class")
    end
  end

  def show(all, values, own: true)
    name = pick(@names)
    v = @rng.rand < 0.2 ? "(#{pick(values)})" : pick(all)
    call = case NAMES[name]
           when 0 then pick(["#{v}.#{name}", "#{v}.#{name}", "#{v}&.#{name}", "[#{v}].map(&:#{name})", "all.map { |e| e.#{name} }"])
           when 1 then { "[]" => "#{v}[#{pick([0, ":a"])}]", "+" => "#{v} + #{v}", "<<" => "(#{v} << 7)" }[name] || "#{v}.#{name}(#{pick(["1", '"a"'])})"
           else "#{v}.#{name} { |e| e.inspect }"
           end
    call = "#{pick(@singletons)}(#{v})" if @singletons.size > 2 && @rng.rand < 0.3
    call = extra(v, name) if own && @rng.rand < 0.15
    call = "[#{call}, #{v}.class, #{v}.is_a?(#{pick((own ? @classes.keys : []) + ["Array"])})]" if @rng.rand < 0.3
    "begin; p(#{call}); rescue NoMethodError, TypeError, ArgumentError; puts \"error\"; end"
  end
end

PROGRAMS = { "core" => CoreClassProgram, "implicit" => ImplicitCallProgram }.freeze

# Proc の番地と行、Enumerator などの番地、番地から決まる hash の値は比べない
def result(source)
  out, status = output(source)
  [out.gsub(/#<Proc:0x\h+[^>]*>/, "#<Proc>").gsub(/0x\h{8,}/, "0x").gsub(/-?\b\d{15,}\b/, "N"), status]
end

def check(kind, seed, count)
  rng = Random.new(seed)
  changed = 0
  cut = 0
  count.times do |i|
    source = PROGRAMS.fetch(kind).new(rng).source
    rewritten = SourceRewrite.apply(source)
    next if rewritten == source
    # 組み込みのクラスを開く形が残ったものは、harness/ast.rb が断る
    next if kind == "implicit" && rewritten.match?(/^class /)

    before, status = result(source)
    next unless status == 0

    changed += 1
    after, status = result(rewritten)
    cut += 1 if status == 3
    next if status == 3 ? before.start_with?(after) : status == 0 && before == after

    puts source, "--- 書き換えた後", rewritten, "--- 前", before, "--- 後（終了ステータス #{status}）", after
    abort "core-class-check: #{i} 本目で違う出力になりました（--kind #{kind} --seed #{seed}）"
  end
  abort "core-class-check: 比べられたものがありません（#{kind}）" if changed.zero?
  puts "core-class-check（#{kind}）: #{count} 本を作り、書き換えて動かせた #{changed} 本（途中で対象外になった #{cut} 本を含む）は全部同じ"
end

opts[:kinds].each { check(_1, opts[:seed], opts[:count]) }
