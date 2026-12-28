# frozen_string_literal: true

# キーワードを渡す形の残り（`curry`、引数の数が合わない `Hash.new` など、呼び出しより後で定義するクラスへのキーワード、
# `keyword_init: true` の Struct、名前のない `**`・`...`）の、ランダムな差分テスト（docs/decisions/2026-12-28-keyword-forms.md）。
#
#   $CRUBY harness/keyword_form_check.rb [--seed N] [--count N] [--jobs N] [--kind curry|counts|late|structs|forward]
#
# 引数の値・評価の順・例外のメッセージを、CRuby と意味論で比べる。

require_relative "semantics_compare"

class KeywordFormCase
  KINDS = %w[curry counts late structs forward].freeze
  HEAD = <<~RUBY
    def note(x)
      print "<", x.inspect, ">"
      x
    end

    def try
      p yield
    rescue ArgumentError, TypeError, NoMethodError => e
      puts "\#{e.class}: \#{e.message}"
    end

    H = { k: 7 }
    E = {}

  RUBY

  def initialize(rng, kinds) = (@rng, @kinds = rng, kinds)

  # TypeError の文面にはクラスの見せ方が入りうるので、受けるファイルでは `keyword_init: true` のクラスを見せる形を読まない
  def source = pick(@kinds).then { |k| (k == "structs" ? HEAD.sub("TypeError, ", "") : HEAD) + send(k) }

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def chance(x) = @rng.rand < x
  def times(n, &) = Array.new(n, &).join("\n")
  def value(i) = chance(0.4) ? "note(#{i})" : i.to_s
  def tries(n, &) = times(n) { "try { #{yield} }" }

  # 値を最後にいくつか渡したキーワード。空になる `**E` も混ぜる
  def keys = pick(["k: 1", "k: note(2)", "z: 3", "**H", "**E", "**nil", "k: 1, z: note(4)", "**H, z: 5", "k: 1, **E", "**note(H)", "m: 6, k: 7"])

  def arguments(most, keyed)
    args = Array.new(@rng.rand(most + 1)) { |i| value(i) }
    args << "*[8, 9]" if chance(0.12)
    args << keys if chance(keyed)
    args.join(", ")
  end

  def parameters
    list = Array.new(@rng.rand(3)) { |i| "a#{i}" }
    list << "o = note(5)" if chance(0.4)
    list << "*r" if chance(0.3)
    list += %w[k m].select { chance(0.4) }.map { |k| chance(0.4) ? "#{k}:" : "#{k}: 0" }
    # 必須の引数とキーワードだけの def は、CRuby 4.0.4 が2つ目の呼び出しから引数の数を調べないことがあるので作らない（keyword_box_check.rb と同じ）
    list << "**q" if chance(0.3) || (list.any? { |x| x.include?(":") } && list.none? { |x| x.start_with?("o", "*") })
    [list.join(", "), "[#{list.map { |x| x[/\w+/] }.join(", ")}]"]
  end

  # 1つずつ、またはまとめて渡す curry。数えた個数と、最後の値として渡るキーワード
  def curry
    list, seen = parameters
    other, others = parameters
    named = chance(0.3)
    made = ["f", "f", "fs[1]", *("method(:top)" if named)]
    count = -> { pick(["", "", "(1)", "(2)", "(3)", "(n)", "(m)", "(note(2))", "(2.7)", "(nil)", "(\"2\")", "(:a)"]) }
    call = lambda do
      steps = Array.new(1 + @rng.rand(3)) { pick([".(#{arguments(2, 0.2)})", "[#{value(1)}]", ".call(#{arguments(1, 0.2)})"]) }.join
      "c = #{pick(made)}.curry#{count.call}; c = c#{steps}; c.is_a?(Proc) ? #{pick(["c.lambda?", "c.arity", ":proc", "c.(#{arguments(2, 0.2)}).is_a?(Proc)"])} : c"
    end
    <<~RUBY
      #{"def top(#{list}) = #{seen}" if named}
      n = 2
      m = [3, nil][#{@rng.rand(2)}]
      f = #{pick(%w[lambda proc])} { |#{list}| #{seen} }
      fs = [1, #{pick(%w[lambda proc])} { |#{other}| #{others} }]
      #{tries(5, &call)}
      #{"try { f.curry.arity }" if chance(0.3)}
    RUBY
  end

  # 組み込みの作り方と Math の関数を、合わない数の引数で呼ぶ。このファイルが直したクラスや、ないメソッドも混ぜる
  def counts
    made = lambda do
      pick(["Hash.new(#{Array.new(@rng.rand(4)) { |i| value(i) }.join(", ")}).class", "String.new(#{[pick(['"a"', 'note("b")']), *Array.new(@rng.rand(3)) { |i| value(i) }].join(", ")})", "Array.new(#{Array.new(@rng.rand(4)) { |i| value(i) }.join(", ")})",
            "Set.new(#{Array.new(@rng.rand(3)) { |i| "[#{value(i)}]" }.join(", ")})", "Math.#{pick(%w[sqrt exp log sin hypot atan2 cbrt])}(#{Array.new(@rng.rand(4)) { |i| value(i + 1) }.join(", ")})",
            "Own.new(#{arguments(3, 0)}).class", "Sub.new(#{arguments(3, 0)}).class", "Plain.new.zork(#{arguments(2, 0.8)})", "Plain.zork(#{arguments(2, 0.8)})", "#{pick(%w[nil 5 [1] "s" :s true])}.zork(#{arguments(2, 0.8)})", "Plain.new.zork(#{arguments(1, 0.5)})"])
    end
    <<~RUBY
      class Plain; end
      class Own < Hash
        def initialize(a, b = 2, c = 3) = super()
      end
      class Sub < #{pick(%w[Hash String Array])}; end
      #{"class Hash\n  def initialize(*a) = note(a)\nend" if chance(0.1)}
      #{tries(6, &made)}
    RUBY
  end

  # 呼び出しより後で定義するクラス、モジュールの super、クラスの値への new
  def late
    a, va = parameters
    b, vb = parameters
    c, vc = parameters
    call = lambda do
      args = arguments(2, 0.7)
      pick(["go(A.new, #{args.empty? ? "1" : args})", "go(B.new, #{args.empty? ? "1" : args})", "make(#{pick(%w[A B])}#{", #{args}" unless args.empty?}).class", "[A.new, B.new].map { |v| v.run(#{args}) }", "B.new.run(#{args})", "pass(#{pick(%w[A B])}.new#{", #{args}" unless args.empty?})"])
    end
    mixed = "module M\n  def run(#{pick(["*, **", "...", "*a, **o", "x = 1, k: 2"])}) = [:m, super]\nend" if chance(0.4)
    early = chance(0.7)
    <<~RUBY
      #{mixed if early}
      def go(v, *a, **o) = v.run(*a, **o)
      def make(c, *a, **o) = c.new(*a, **o)
      def pass(v, ...) = v.run(...)
      class A
        def run(#{a}) = #{va}
      end
      #{tries(2) { "go(A.new, #{arguments(2, 0.7).then { |x| x.empty? ? "0" : x }})" }}
      #{mixed unless early}
      class B < #{pick(%w[A A Object])}
        #{"include M" if mixed}
        #{"def run(#{b}) = #{vb}" if chance(0.6)}
        #{"def initialize(#{c}) = @v = #{vc}" if chance(0.4)}
      end
      #{tries(5, &call)}
    RUBY
  end

  # `keyword_init: true` の Struct の、作り方と見せ方
  def structs
    mode = pick(["true", "true", "true", "false", "nil"])
    body = pick(["", " do\n  def sum = [a, b]\nend", " do\n  def initialize(x = 0, a: note(1), b: 2) = super(a: a, b: b)\nend"])
    made = pick(["K = Struct.new(:a, :b, keyword_init: #{mode})#{body}", "class K < Struct.new(:a, :b, keyword_init: #{mode})\n  def two = 2\nend"])
    given = -> { pick(["a: 1", "a: 1, b: 2", "b: note(3), a: note(4)", "**{ a: 5 }", "", "1", "1, 2", "c: 1", "a: 1, c: 2, d: 3", "**E", "1, a: 2", "({ a: 1 })"]) }
    use = -> { pick(["v", "v.to_h", "v.a", "v.to_a", "v == K.new(#{given.call})", "v.inspect", "\"\#{v}\"", "v.members", "v.b = 9; v", "K.members", "v.class", "[K]", "K.keyword_init?", "K.inspect", "K.to_s", "K.name", "\"\#{K}\"", "v.class.inspect", "L.new(#{given.call})", "L", "v.dup", "v.zork(k: 1)"]) }
    <<~RUBY
      #{made}
      class L < K; end
      #{tries(6) { "v = K.new(#{given.call}); #{use.call}" }}
    RUBY
  end

  # 名前のない `*`・`**`・`...` の先が、このファイルのメソッドか組み込みのメソッドのどちらか
  def forward
    a, va = parameters
    call = lambda do
      pick(["ev(w, :go#{", " + arguments(2, 0.7) if chance(0.9)})".gsub(", )", ")"), "all(w#{", #{arguments(2, 0.6)}"})".gsub(", )", ")"), "ev(#{pick(["[3, 1], :first, 1", "[3, 1], :push, #{keys}", "\"abc\", :index, \"b\"", "3, :+, #{value(4)}", "[1], :size", "[1], :size, z: 1", "{ a: 1 }, :merge, #{keys}", "[1, 2], :include?, k: 1"])})",
            "w.also(#{arguments(2, 0.7)})", "W.build(#{arguments(1, 0.6)}).class", "w.twice(#{arguments(1, 0.8)})"])
    end
    <<~RUBY
      def ev(o, m, *a, **) = o.#{pick(%w[send public_send __send__])}(m, *a, **)
      def all(o, ...) = o.go(...)
      class W
        def self.build(*, **) = new(*, **)
        def initialize(#{pick(["", "x = 1", "x = 1, k: 3", "*r, **o"])}) = @w = 1
        def go(#{a}) = #{va}
        def also(*, **) = go(*, **)
        def twice(**) = [go(**), go(#{pick(["**, k: 1", "m: 2, **", "**", "0, **"])})]
      end
      w = W.new
      #{tries(6, &call)}
    RUBY
  end
end

kinds = (i = ARGV.index("--kind")) ? [ARGV.slice!(i, 2).last] : KeywordFormCase::KINDS
opts = SemanticsCompare.options(ARGV, seed: 1, count: 300)
SemanticsCompare.run("keyword-form-check", opts) { |rng| KeywordFormCase.new(rng, kinds).source }
