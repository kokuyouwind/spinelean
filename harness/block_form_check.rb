# frozen_string_literal: true

# ブロックの受け渡しの残り（`k.new(…, &b)`、モジュールのメソッドとクラスの関数の `&b`、ブロックを使うメソッドへの `super`、`|v, &b|` と
# `f.call(x) { … }`、代入し直す `&b`、`Array.new(n, &b)`・`Hash.new(&b)`・`loop(&b)`・`scrub { … }` など）の、ランダムな差分テスト
# （docs/decisions/2026-12-27-block-forms.md）。
#
#   $CRUBY harness/block_form_check.rb [--seed N] [--count N] [--jobs N]
#
# ブロックがどのメソッドに届くか・評価の順・例外のメッセージを、CRuby と意味論で比べる。

require_relative "semantics_compare"

class BlockFormCase
  HEAD = <<~RUBY
    def note(x)
      print "<", x.inspect, ">"
      x
    end

    def try
      p yield
    rescue ArgumentError, TypeError, LocalJumpError, NoMethodError => e
      puts "\#{e.class}: \#{e.message}"
    end

    PR = proc { |v| [:pr, v] }
    LA = lambda { |v| [:la, v] }
    TB = proc { |v, &b| [:tb, v, b.nil?] }
    NO = nil
    q = 5

  RUBY

  def initialize(rng) = @rng = rng

  def source = HEAD + pick([method(:objects), method(:objects), method(:functions), method(:supers), method(:procs), method(:procs), method(:kept), method(:builtins), method(:scrubs)]).call

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def times(n, &) = Array.new(n, &).join("\n")
  def value(i) = chance(0.35) ? "note(#{i})" : chance(0.1) ? "q" : i.to_s
  def args(n) = Array.new(@rng.rand(n)) { |i| value(i) }

  # 渡すブロック。なければ空
  def handed = pick([" { |v| [v, #{@rng.rand(9)}] }", " { |v| note(v) }", " { :lit }", "&PR", "&LA", "&NO", "&(note(1); PR)", "&(q += 1; PR)", "", ""])

  # `f(args)` にブロックを付けた文面
  def with_block(f, list, block = handed)
    block.start_with?("&") ? "#{f}(#{[*list, block].join(", ")})" : "#{f}(#{list.join(", ")})#{block}"
  end

  # 受け取ったブロックを使う式
  def use(name)
    pick(["(block_given? ? yield(1) : :none)", "(yield 2)", "block_given?", "block_given?.to_s", "[3, 4].map { |z| block_given? ? yield(z) : z }",
          *(name ? ["(#{name} ? #{name}.call(5) : :nil)", "#{name}.nil?", "[6].map { |z| #{name} ? #{name}.call(z) : z }", "inner(&#{name})"] : ["inner", "inner { |z| [:in, z] }", "proc { block_given? ? yield(7) : 0 }.call"])])
  end

  def parameters(block)
    list = pick([[], %w[a], ["a", "b = 5"], ["*r"], ["a = 1", "k: 2"], ["a = block_given?"], ["a = TB[1]"]])
    [(list + (block ? ["&#{block}"] : [])).join(", "), list.map { _1[/[a-z]/] }]
  end

  def method_text(name, self_name = "")
    block = chance(0.6) ? "blk" : nil
    list, names = parameters(block)
    "def #{self_name}#{name}#{"(#{list})" unless list.empty?}\n    #{"note(\"in #{name}\")\n    " if chance(0.3)}#{"@v = " if name == "initialize"}[#{[*names, use(block)].join(", ")}]\n  end"
  end

  # 値にしたクラスの `new` と、initialize のブロック
  def objects
    call = -> { with_block("#{pick(["A", "B", "C", "[A, B, C][#{@rng.rand(3)}]", "KS.fetch(#{@rng.rand(3)})", "pickc(#{@rng.rand(3)})"])}.new", args(3)) }
    <<~RUBY
      class A
        attr_reader :v
        #{method_text("initialize")}
        def inner = block_given? ? [:i, yield(8)] : :bare
      end
      class B < A
        #{chance(0.5) ? "def initialize(*r, &b)\n    #{pick(["super", "super(*r, &b)", "super(1)", "super(1) { |z| [:sup, z] }"])}\n    @w = b.nil?\n  end" : "def other = 1"}
      end
      class C
        attr_reader :v
        def initialize(n = 0) = @v = [:c, n]
      end
      KS = [A, B, C]
      def pickc(i) = [C, A, B][i]
      def forward(k, *r, &b)
        #{pick(["", "", "b ||= PR", "b ||= :to_s", "b = LA if r.empty?"])}
        k.new(*r, &b)
      end
      #{times(4) { "try { #{call.call}.v }" }}
      try { #{with_block("forward", [pick(%w[A B C]), *args(2)])}.v }
    RUBY
  end

  # モジュールのメソッドとクラスの関数の `&b`
  def functions
    call = lambda do
      pick([-> { with_block("#{pick(%w[M K])}.mk", args(3)) }, -> { with_block("K.new.walk", args(3)) }, -> { with_block("K.relay", args(2)) }, -> { with_block("K.new.twice", []) }]).call
    end
    <<~RUBY
      module M
        def self.inner = block_given? ? [:i, yield(8)] : :bare
        #{method_text("mk", "self.")}
        def inner = block_given? ? [:mi, yield(9)] : :mbare
        #{method_text("walk")}
        def twice(&f) = [walk(1, &f), walk(2) { |z| f ? f.call(z) : [:own, z] }]
      end
      class K
        include M
        def self.inner = block_given? ? [:ki, yield(7)] : :kbare
        #{method_text("mk", "self.")}
        def self.relay(*r, &b) = mk(*r, &b)
      end
      #{times(5) { "try { #{call.call} }" }}
    RUBY
  end

  # ブロックを使うメソッドへの `super`
  def supers
    up = pick(["super", "super()", "super(1)", "super(9) { |z| [:sup, z] }", "super(&PR)", "super(3, &nil)"])
    call = -> { with_block("#{pick(%w[Q.new P.new R.new [Q.new,R.new][1]])}.go", args(2)) }
    <<~RUBY
      class P
        def inner = block_given? ? [:i, yield(8)] : :bare
        #{method_text("go")}
      end
      class Q < P
        def go(a = 4, &f)
          #{pick(["x = #{up}\n    [x, f.nil?]", "[#{up}, block_given?]", "[#{up}, #{up}]", "begin\n      #{up}\n    ensure\n      note(:done)\n    end"])}
        end
      end
      class R < Q
        #{chance(0.5) ? "def go(*) = [:r, super]" : ""}
      end
      #{times(5) { "try { #{call.call} }" }}
    RUBY
  end

  # ブロックを受け取る Proc
  def procs
    literal = lambda do
      list, body = pick([["v, &b", "[v, b ? b.call(v) : :no]"], ["&b", "b ? b.call(0) : :no"], ["v, w, &b", "[v, w, b.nil?]"], ["v", "[v, F.call(v)]"], ["v, &b", "[v, F.call(v, &b)]"], ["v, &b", "b = nil if v == 1; [v, b&.call(2)]"], ["v, &b", "[3, 4].map { |z| b ? b.call(z) : z }"]])
      body = body.gsub("F", pick(%w[F0 F0 PR]))
      "#{pick(%w[lambda proc])} { |#{list}| #{body} }"
    end
    fs = %w[f g h]
    call = lambda do
      f = pick(fs)
      pick([-> { with_block("#{f}.call", args(3)) }, -> { with_block("#{f}.call", [value(4)]) }, -> { with_block("#{f}.", [value(4)]) }, -> { with_block("give", args(2), "&#{f}") }, -> { with_block("feed", [value(1)], "&#{f}") }, -> { "[1, [2, 3]].map(&#{f})" }, -> { "#{f}.arity" }, -> { with_block("#{f}.curry.call", [value(2)]) }]).call
    end
    <<~RUBY
      F0 = lambda { |x, &b| b ? [:f0, b.call(x)] : [:f0, x] }
      f = #{literal.call}
      g = #{literal.call}
      h = #{literal.call}
      def give(*r) = yield(*r)
      def feed(x, &c) = c.call(x) { |z| [:fed, z] }
      #{times(6) { "try { #{call.call} }" }}
      try { feed(1) { |v, &b| [v, b.call(v), b.nil?] } }
    RUBY
  end

  # 代入し直す `&b` と、proc の既定値
  def kept
    change = pick(["b = proc { |v| [:new, v] }", "b ||= proc { |v| [:default, v] }", "b = nil if a == 1", "b = b ? proc { |v| b0 = v; [:wrap, yield(b0)] } : PR", "b &&= LA"])
    default = pick(["f = -> { a }", "f = -> { a = a.nil? ? 0 : [a] }", "f = proc { |z = 1| [z, a] }", "a2 = [a].map { |q| [q] }, f = -> { a2 }"])
    <<~RUBY
      def go(a = 0, *r, &b)
        #{change}
        [b ? b.call(a) : :nil, block_given?, (yield(a) if block_given?), r]
      end
      def later(a, #{default})
        x = f.call
        a = :after
        [x, f.call, a]
      end
      #{times(3) { "try { #{with_block("go", args(3))} }" }}
      #{times(2) { "try { later(#{args(3).join(", ")}) }" }}
      try { later(1#{", 2" if default.start_with?("a2")}, -> { note(:mine) }) }
    RUBY
  end

  # 組み込みのクラスの `new` などに渡すブロック
  def builtins
    call = lambda do
      pick([-> { with_block("Array.new", [value(@rng.rand(4)), *(chance(0.3) ? [value(7)] : [])]) }, -> { with_block("Array.new", args(4)) }, -> { with_block("Array.new", ["[1, 2]"]) },
            -> { "#{with_block("Hash.new", args(3), pick([" { |h, k| h[k] = [k] }", " { |h, k| k }", "&HP", "&NO", ""]))}[:q]" }, -> { with_block("Array.new", ["*xs"]) },
            -> { "proc(&PR).equal?(PR)" }, -> { "Proc.new(&LA).call(1)" }, -> { "proc(&NO)" },
            -> { "(i = 0; step = proc { i += 1; raise StopIteration if i > #{@rng.rand(4)} }; loop(&step); i)" }]).call
    end
    <<~RUBY
      HP = proc { |h, k| [:hp, k, h.size] }
      xs = [#{pick(["", "2", "2, 5", "1, 2, 3"])}]
      #{times(6) { "try { #{call.call} }" }}
    RUBY
  end

  # 正しくないバイトの並びの置き換え
  def scrubs
    parts = ["a", "é", "あ", "😀", "\\xFF", "\\xC3", "\\xE3\\x81", "\\xE3", "\\xF0\\x9F\\x98", "\\xF0", "\\x80", "\\xED\\xA0\\x80", "\\xC0\\xAF", "\\xF4\\x90", "\\xE0\\x80"]
    text = -> { "\"#{Array.new(@rng.rand(6)) { parts[@rng.rand(parts.size)] }.join}\"" }
    call = lambda do
      s = text.call
      pick(["#{s}.scrub { |b| \"<\#{b.bytes.join(\"-\")}>\" }", "#{s}.scrub { |b| \"\" }", "#{s}.scrub { |b| b }", "#{s}.scrub(&SC)", "(s = +#{s}; s.scrub! { |b| note(b.bytesize).to_s }; s)", "#{s}.scrub { |b| #{pick(%w[nil 1 :a])} }", "#{s}.scrub(\"?\")", "#{s}.scrub(nil) { |b| \"é\" }", "#{s}.scrub(\"!\") { |b| \"?\" }"])
    end
    <<~RUBY
      SC = proc { |b| "[\#{b.bytesize}]" }
      #{times(6) { "try { #{call.call} }" }}
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 250)
SemanticsCompare.run("block-form-check", opts) { |rng| BlockFormCase.new(rng).source }
