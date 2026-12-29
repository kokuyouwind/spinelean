# frozen_string_literal: true

# harness/core_reopen_check.rb が使う、ランダムなプログラムの作り方の続き（docs/decisions/2026-12-30-core-reopen-more.md）。
module CoreReopenProgram
  # 計算した名前で呼ぶ形・引数のない演算子・トップレベルの同じ名前の def・いくつものクラスに include するモジュール・`instance_eval`・
  # 組み込みを継承したクラスの名前とキーワード・別々のクラスの同じ名前
  class More < Forms
    def source = "#{send(pick(%i[names unaries beside shared evals children apart answers]))}\n"

    private

    def lines(*xs) = xs.flatten.compact.join("\n")

    VALUES = ["[3, 1]", "\"ab\"", "7", "1.5", "nil", ":q", "{ a: 1 }", "K.new", "(1..3)", "true"].freeze
    PLAIN = "class K\n  def k = :k\n  def tag = :own\nend"

    def values(n) = Array.new(n) { pick(VALUES) }

    # `send(:"to_#{x}")` のように、呼ぶ名前を組み立てる
    def names
      k = pick(%w[Object Array String Integer])
      asked = pick(["respond_to?(:\"\#{d}\")", "respond_to?(\"\#{d}\".to_sym)", "respond_to?(d)", "send(:\"\#{d}\")", "public_send(\"\#{d}\")", "respond_to?(:\"t\#{d}\")", "send((puts \"n\"; d))"])
      on = pick(["", "self.", "v."])
      lines(PLAIN, "class #{k}\n  def tag = :t\n  def ask(d, v = self) = #{on}#{asked}\nend", "def out(v, d) = v.#{asked}",
            Array.new(4) { tried("#{pick(["#{pick(VALUES)}.ask", "out(#{pick(VALUES)},"]).then { |s| s.end_with?(",") ? "#{s} :#{pick(%w[to_s tag ag size zork])})" : "#{s}(:#{pick(%w[to_s tag ag size zork])})" }}") }, tried("#{pick(VALUES)}.tag"))
    end

    UNARY = { "Float" => %w[-@ +@], "Integer" => %w[-@ ~ +@], "String" => %w[-@ +@], "Object" => %w[-@ ~], "Array" => %w[-@ ~] }.freeze
    # 引数のない演算子
    def unaries
      ks = UNARY.keys.sample(@rng.rand(1..2), random: @rng)
      defs = ks.map { |k| "class #{k}\n#{UNARY[k].sample(@rng.rand(1..2), random: @rng).map { |o| "  def #{o} = #{pick([":#{k.downcase}", "[self]", "(puts \"u\"; 9)", "super"])}" }.join("\n")}\nend" }
      uses = Array.new(4) { tried(pick(["-(V)", "+(V)", "~(V)", "-x", "+x", "~x", "V.-@", "[V, V].map(&:-@)", "V.send(:-@)", "-(-(V))", "2 - x"]).gsub("V") { pick(VALUES) }) }
      lines(PLAIN, "x = #{pick(VALUES)}", (tried("-x") if chance(0.2)), defs, uses)
    end

    # トップレベルの def と、開いたクラスの同じ名前
    def beside
      arg = chance(0.4)
      body = ->(s) { arg ? "f(a) = [#{s}, a]" : "f = #{s}" }
      ks = %w[String Integer Array NilClass Hash].sample(@rng.rand(1..2), random: @rng)
      call = arg ? "f(1)" : "f"
      top = "def #{body[":top"]}"
      opened = ks.map { |k| "class #{k}\n  def #{body[pick([":#{k.downcase}", "to_s", "self"])]}\n#{"  def g = #{call}\n" if chance(0.2)}end" }
      uses = Array.new(4) { tried(pick(["V.#{call}", call, "K.new.h", "[V, V].map { |v| v.#{call} }", "V.respond_to?(:f)", "V.send(:f#{", 2" if arg})", "[V].map(&:f)"]).gsub("V") { pick(VALUES) }) }
      lines("class K\n  def h = #{call}\nend", chance(0.5) ? [top, opened] : [opened, top], uses)
    end

    # 1つのモジュールを、いくつもの組み込みのクラスに include する
    def shared
      ks = %w[String Array Integer Hash NilClass Symbol Float Numeric Comparable Object].sample(@rng.rand(2..4), random: @rng)
      defs = ["tag(o = nil) = o ? super(o) : :enc", "tag(o = 1) = [:enc, o]", "tag(*) = \"e\#{self}\"", "tag(o = 2) = inspect", "tag(o = 1) = size", "tag(o = 1) = (@t = o)"]
      base = "class Object\n  def tag(o = nil) = [:obj, o]\nend" if chance(0.5)
      own = "class #{pick(ks - %w[Comparable]) || "String"}\n  def tag(o = nil) = :mine\nend" if chance(0.3)
      uses = Array.new(5) { tried("#{pick(VALUES)}.tag#{pick(["", "(3)"])}") }
      lines("class K\nend", (base if chance(0.5)), "module Enc\n  def #{pick(defs)}\nend", ks.map { |k| "#{k == "Comparable" ? "module" : "class"} #{k}; include Enc; end" }, base && own ? own : [base, own], uses).then { |s| base && s.scan("[:obj, o]").size > 1 ? s.sub(base, "") : s }
    end

    # 組み込みのクラスを開くか継承するファイルの instance_eval
    def evals
      inside = ["size", "self.size", "keys", "first", "k", "tag", "self.tag", "[1].tag", "upcase", "@a", "[size, 1]", "self"]
      block = -> { "instance_eval { #{pick(inside)} }" }
      ex = -> { "instance_exec(2) { |n| [n, #{pick(inside)}] }" }
      head = if chance(0.5) then "class #{pick(%w[Object String Array])}\n  def tag = :t\nend"
             else "class A < Array; end\nclass S < String; end\nclass H < Hash; end"
             end
      subs = head.include?("<")
      vs = subs ? ["A.new([1, 2])", "S.new(\"ab\")", "H.new", "a", "s", "h"] : [*VALUES, "x"]
      lines("class K\n  def initialize = @a = 5\n  def k = :k\n  def tag = :own\nend", head, subs ? "a = A.new([4])\ns = S.new(\"xy\")\nh = H.new\nh[:z] = 1" : "x = #{pick(VALUES)}", ("def go(v) = v.#{block.()}" if chance(0.4)).tap { @go = _1 },
            Array.new(4) { tried(pick(["V.#{block.()}", "V.#{ex.()}", (@go ? "go(V)" : "V.#{block.()}")]).sub("V") { pick(vs) }) })
    end

    # 組み込みを継承したクラスの name と、キーワードで渡す Hash
    def children
      k = pick(%w[Hash Array])
      add = k == "Hash" ? "src.each_pair { |a, b| self[a.to_s] = b }" : "push(src)"
      args = ["a: 1, b: 2", "{ a: 1 }", "\"x\" => 1, y: 2", "a: (puts \"v\"; 3)", "**o", "b: 1, **o"]
      lines("o = { z: 9 }", "class S < #{k}\n  #{pick(["attr_accessor :name", "def name = :n", "def name = \"\#{size}\"", "def label = 1"])}\n  def initialize(src#{", more = 0" if chance(0.4)})\n    super()\n    #{add}\n  end\nend",
            "s = S.new(#{pick(args)})", "p s, s.size", Array.new(3) { tried(pick(["S.new(#{pick(args)})", "s.name", "S.name", "s.class.name", "s.dup.name", "(s.name = 3; s.name)", "S.new(#{pick(args)}).name", ":a.name", "S.new(s)"])) })
    end

    # 組み込みのメソッドを別名に取り、別々のクラスで置き換える。間に動く呼び出しもある
    def apart
      ks = %w[Array Hash String].sample(@rng.rand(1..3), random: @rng)
      way = pick([["[]", "(i)", "[I]"], ["size", "", ".size"], ["to_s", "", ".to_s"], ["dig", "(i)", ".dig(I)"], ["[]=", "(i, v)", "[I] = 5"]])
      rest = { "[]" => "old(i) || :none", "size" => "old + 10", "to_s" => "\"<\#{old}>\"", "dig" => "[old(i)]", "[]=" => "old(i, [v])" }[way[0]]
      opened = ks.reject { |k| k == "String" && way[0] == "dig" }.map { |k| "class #{k}\n  #{pick(["alias_method :old, :#{way[0]}", "alias old #{way[0]}"])}\n  def #{way[0]}#{way[1]} = #{rest}\nend" }
      vals = { "x" => "[1, nil, 3]", "h" => "{ 0 => :z, 1 => nil }", "s" => "\"abc\"" }
      uses = Array.new(5) { v = pick(vals.keys); way[0] == "[]=" ? "#{v}[#{pick(%w[0 1])}] = #{v == "s" ? "\"q\"" : "5"} rescue p $!.class\np #{v}" : tried("#{v}#{way[2].sub("I", pick(%w[0 1 7]))}") }
      lines(vals.map { |k, v| "#{k} = #{v}" }, uses.shift, opened[0], uses.shift, opened[1..], uses, tried("h.transform_keys(&:to_s)"))
    end

    # respond_to?・new・instance_variables・=~・& の定義し直し
    def answers
      ds = { "Object" => ["respond_to?(n, *) = n == :zz || super", "respond_to?(n, all = false) = n == :zz", "instance_variables = [:@q]", "methods = [:m]", "singleton_methods = [:s]"],
             "Integer" => ["new = :n", "=~(o) = \"m\#{o}\"", "respond_to?(n, *) = :int", "&(o) = :and"], "Float" => ["&(o) = \"and\#{o}\"", "=~(o) = :f", "name = \"f\""], "Array" => ["name = :arr", "new = first", "respond_to?(n) = n == :first"] }
      ks = ds.keys.sample(@rng.rand(1..2), random: @rng)
      uses = ["V.respond_to?(:zz)", "V.respond_to?(:size)", "V.respond_to?(:k)", "V.instance_variables", "V.methods.first", "V.singleton_methods", "V.new", "K.new.new", "V =~ 1", "V & 3", "(2.5 & 1)", "f & 1", "f =~ 2", "V.name", "Array.new(2)", "[V, V].flatten.size", "\"\#{V}\".size", "K.name", "Array(V).size"]
      hidden = chance(0.2) ? "class String\n  private def raise(*a) = :r\n  def boom = raise(1)\nend\np \"a\".boom" : nil
      hidden = "class #{pick(%w[Object String])}\n  def say = [self.format(\"%d\", 1), self&.Integer(\"2\"), size]\nend\np \"a\".say" if chance(0.1)
      lines(PLAIN, "f = 2.5", ks.map { |k| "class #{k}\n  def #{pick(ds[k])}\nend" }, hidden, Array.new(5) { tried(pick(uses).gsub("V") { pick(VALUES) }) })
    end
  end
end
