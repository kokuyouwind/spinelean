# frozen_string_literal: true

# 引数の残りの形（`*xs` と `**h`、例外・Struct・Data・Array の new、ブロックの `*r`、どこにも渡さない `...`）と、StringIO や自作の定義のある
# ファイルの freeze について、読むのをやめる条件の境目の両側を作るランダムな差分テスト（docs/decisions/2027-01-01-argument-rest-stops.md）。
#
#   $CRUBY harness/argument_rest_check.rb [--seed N] [--count N] [--jobs N]

require_relative "semantics_compare"

class ArgumentRestCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, TypeError, ArgumentError, IndexError, RuntimeError, IOError => e
      puts "\#{e.class}: \#{e.message}"
    end
    def lit(x) = (print x, " "; x)
  RUBY

  KINDS = %i[string_io_freeze file_freeze built_errors raised_errors records repeated_keys arrays to_ary_blocks products unused_forward own_freeze error_names reopened_missing].freeze

  def initialize(rng) = @rng = rng

  def source = HEAD + send(pick(KINDS))

  private

  def pick(xs) = xs[@rng.rand(xs.size)]
  def lines(n, &) = Array.new(n, &).join("\n")
  def some(xs, least = 1) = xs.sample(least + @rng.rand(xs.size - least + 1), random: @rng)
  def rare(x, rate = 0.08) = @rng.rand < rate ? x : nil

  # --- StringIO のあるファイルの freeze。StringIO の中身と凍結した値が重ならないとき ---

  def string_io_freeze
    <<~RUBY
      require "stringio"
      K = #{pick(["%w[a b].freeze", "\"k\".freeze", "{a: 1}.freeze", "[1, \"x\"].freeze"])}
      io = StringIO.new(#{pick(["+\"\"", "", "\"ab\\ncd\"", rare("\"ab\".dup"), rare("K.to_s"), rare("K"), rare("K.first.to_s")].compact)})
      s = +"tail"
      #{lines(5) { "try { #{pick(["io.write(\"q\")", "io << s", "io.string", "io.read", "io.gets", "s.freeze.frozen?", "s << \"z\"", "K.frozen?", "io.rewind", "io.string.size", "K << 1", rare("io.string.freeze"), rare("io.string.frozen?"), rare("io.freeze.frozen?"), "io.is_a?(StringIO)"].compact)} }" }}
      p s
    RUBY
  end

  def file_freeze
    <<~RUBY
      require "tmpdir"
      N = "a.txt"#{pick(["", ".freeze"])}
      Dir.mktmpdir do |d|
        Dir.chdir(d) do
          File.write(N, "a\\nbb\\n")
          s = +"a.txt"
          f = File.open(s)
          #{lines(5) { "try { #{pick([rare("f.gets.freeze.frozen?"), "f.gets.freeze", "s << \"z\"", "f.path", "s.freeze.frozen?", rare("f.read.frozen?"), "N.frozen?", "[f.gets].freeze", rare("f.path.frozen?"), rare("f.freeze.frozen?"), "File.basename(N).freeze", "s"].compact)} }" }}
          f.close
        end
      end
    RUBY
  end

  # --- 引数つきで作った例外の中身 ---

  def built
    message = pick(["\"m\"", "\"x \#{1}\"", "nil", "lit(\"w\")"])
    pick(["NameError.new(#{message}, #{pick([":nm", "nil", "lit(:q)"])}#{pick(["", ", receiver: #{pick(["3", "[1]", "nil"])}"])})",
          "NameError.new(#{message}#{pick(["", ", receiver: lit(5)"])})",
          "NoMethodError.new(#{message}, :nm#{pick(["", ", [1, 2]", ", [], true", ", [lit(1)], false"])}#{pick(["", ", receiver: 4"])})",
          "KeyError.new(#{message}#{pick(["", ", key: :k", ", receiver: {a: 1}", ", receiver: {}, key: lit(1)", ", key: 1, receiver: 2"])})",
          "FrozenError.new(#{message}#{pick(["", ", receiver: [1]", ", receiver: nil"])})"])
  end

  def built_errors
    <<~RUBY
      e = #{built}
      g = #{pick([built, "e", rare("e.dup", 0.2) || "e", "RuntimeError.new(\"r\")"])}
      #{lines(5) { "try { #{pick(%w[e g])}.#{pick(%w[message name args receiver key private_call? class inspect to_s])} }" }}
      try { [e.equal?(g), e.name.inspect] }
    RUBY
  end

  def raised_errors
    <<~RUBY
      def go(n)
        case n
        when 0 then raise #{built}
        when 1 then raise #{rare("#{built}, \"over\"", 0.2) || "KeyError, \"over\""}
        when 2 then {a: 1}.fetch(:zz)
        when 3 then #{rare("nope", 0.15) || "raise(#{built})"}
        else raise #{pick(["KeyError, \"plain\"", "NameError.new(\"q\", :w), \"two\"", "NoMethodError"])}
        end
      end
      #{lines(3) { "begin; go(#{@rng.rand(5)}); rescue NameError, KeyError, FrozenError => e; p e.class; try { e.message }; try { e.#{pick(%w[name receiver key args message])} }; end" }}
    RUBY
  end

  # --- 例外の name と、equal? や receiver ---

  def error_names
    text = -> { pick(["\"m\"", "\"undefined method 'fake' for nil\"", "\"undefined local variable or method 'v' for main\""]) }
    raised = lambda do
      k = pick(%w[NameError NoMethodError])
      pick(["raise #{k}, #{text.()}", "raise #{k}.new(#{text.()})", "raise #{k}.new(#{text.()}, :nm)", "nil.nope", "5.nope(1)", "raise ArgumentError, #{text.()}", rare("raise #{k}.new(#{text.()}, :nm, receiver: 3)", 0.4), rare("raise K, #{text.()}", 0.3)].compact)
    end
    <<~RUBY
      K = #{pick(%w[NameError NoMethodError])}
      def name_of
        yield
      rescue NameError => e
        #{pick(["e.name", "[e.name, e.class]", "[e.name, e.message]"])}
      end
      x = [1]
      #{lines(4) { "try { name_of { #{raised.()} } }" }}
      #{pick(["try { x.equal?(x) }", "begin; #{raised.()}; rescue => e; try { e.receiver }; end", "begin; #{raised.()}; rescue => e; f = e; try { e.equal?(f) }; end", ""])}
    RUBY
  end

  # --- 開き直した組み込みのクラスを継承した、method_missing のあるクラス ---

  def reopened_missing
    core, made, calls = pick([["String", "\"ab\"", %w[length upcase index("b") <<("c") reverse]], ["Array", "", %w[length push(1) <<(2) first size]]])
    <<~RUBY
      #{pick(["class #{core}; def shout = #{pick(["length", "size + 1", "[size]", rare("zork")].compact)}; end", ""])}
      class Q < #{core}
        def method_missing(name, #{pick(["*a", "...", "*a, **k"])}) = [:mm, name]
        #{pick(["def first = 7", "def size = super + 1", "", ""])}
      end
      #{pick(["class R < Q; def initialize(*r) = super; end", "class R < Q; end"])}
      q = #{pick(%w[Q R])}.new#{"(#{made})" unless made.empty?}
      #{lines(5) { "try { q.#{pick([*calls, "shout", "zork(1)", "zork"])} }" }}
    RUBY
  end

  # --- Struct と Data の new(*xs, **h) ---

  def records
    made = pick(["Struct.new(:a, :b)", "Struct.new(:a, :b, keyword_init: true)", "Struct.new(:a, :b, keyword_init: false)", "Data.define(:a, :b)"])
    <<~RUBY
      R = #{made}
      class R
        def self.mk(*r, **k) = new(*r, **k)
      end
      Q = #{pick(["Data.define(:a, :b)", "Struct.new(:a)", "Struct.new(:a, :b)"])}
      no = {}
      h = {b: 2}
      z = {c: 1}
      xs = #{pick(["[1]", "[]", "[1, 2]", "[1, 2, 3]"])}
      #{lines(6) { "try { #{pick(%w[R Q])}.#{pick(["new(*xs, **no)", "new(*xs, **h)", "new(1, **no)", "new(1, **h)", "new(1, 2, **no)", "new(**h)", "new(*xs, b: lit(3))", "new(*xs, a: 1, **h)", "new(**z)", "new(a: lit(1), **h)", "new(*[], **{a: 1, b: 2})", "new({a: 1}, **no)", "new(lit(1), **{b: lit(2)})"])} }" }}
      #{lines(3) { "try { R.mk(#{pick(["1", "1, 2", "a: 1, b: 2", "b: 2, a: 1", "1, b: 2", "", "1, 2, 3", "c: 1", "{a: 1}"])}) }" }}
    RUBY
  end

  # --- 同じキーを2回書いた呼び出し ---

  def repeated_keys
    pair = -> { "#{pick(%w[a b c])}: #{pick(["1", "lit(2)", "\"s\"", "nil"])}" }
    spread = -> { "**#{pick(["h", "no", "{a: 7}", "{b: lit(8)}", "{}"])}" }
    args = -> { (Array.new(2 + @rng.rand(3)) { pair.call } + (@rng.rand < 0.85 ? [spread.call] : [])).shuffle(random: @rng).join(", ") }
    <<~RUBY
      def all(**k) = k
      def last(x) = x
      def few(a: 0, b: 1, c: 2) = [a, b, c]
      def rest(*r, a: 0, **k) = [r, a, k]
      N = Struct.new(:a, :b, :c, keyword_init: true)
      P = Data.define(:a, :b, :c)
      h = {b: 5, a: 6}
      no = {}
      #{lines(6) { "try { #{pick(%w[all last few rest N.new P.new])}(#{args.call}) }" }}
      try { {#{args.call}} }
      try { [#{args.call}] }
    RUBY
  end

  # --- Array.new(*xs) ---

  def arrays
    given = ["", "2", "2, :v", "1, 2, 3", "[1, 2]", "-1", "\"a\"", "nil", "2.7", "0, 1", "[1], 2", "2, +\"s\"", "*[], 1", "*[2, 3]"]
    block = pick(["", " { |i| i * 2 }", " { |i| next 9 if i == 1; i }", rare(" { |i| break i }")].compact)
    <<~RUBY
      #{pick(["", "class Other; def self.new(*a) = [:other, a]; end", rare("class Conv; def to_int = 2; end")].compact)}
      def make(*args) = Array.new(*args)#{block}
      #{lines(5) { "try { make(#{pick(given)}) }" }}
      xs = [3, 4]
      try { Array.new(*xs) }
      try { Array.new(*xs.take(#{@rng.rand(3)})) }
      try { Array.new(2, *xs.drop(#{@rng.rand(3)}))#{block} }
      a = make(2, +"t")
      try { a[0] << "u"; a }
      b = [1, 2]
      c = make(b)
      try { c << 3; [b, c] }
    RUBY
  end

  # --- to_ary のあるファイルの、必須でない引数を取るブロック ---

  def shape
    pick(["a, *r", "*r", "*r, z", "a, *r, z", "a, b = lit(8)", "a = lit(7), b = lit(8)", "a = lit(7), *r", "a = lit(7), z", "a, b = lit(8), *r, z", "a, b = lit(8), c = lit(b), *r", "a, b", "a, ", "a, *", "a, *, z", "a", "a, (b, c)"])
  end

  def shown(shape) = "[#{shape.scan(/(?<![(\w])[a-z]\b/).uniq.join(", ")}]"

  def to_ary_blocks
    <<~RUBY
      class W
        def initialize(v) = @v = v
        def to_ary = @v
        def inspect = "W"
      end
      vs = [#{some(["0", "nil", "[]", "[1]", "[1, 2]", "[1, 2, 3]", "[1, 2, 3, 4]", "[[1, 2], 3]", "W.new([5, 6])", "W.new([])", "W.new(nil)", "W.new([5, 6, 7])", rare("W.new(3)")].compact, 4).join(", ")}]
      #{lines(4) { (s = shape) && "try { vs.#{pick(%w[each map each_entry reverse_each rindex find_index find count partition flat_map filter_map])} { |#{s}| p #{shown(s)}; #{pick(["nil", "true", "false", "1"])} } }" }}
      try { [1, 2].each_with_index { |#{s = shape}| p #{shown(s)} } }
      try { {k: 1, m: [2]}.#{pick(%w[each map find count])} { |#{s = shape}| p #{shown(s)}; nil } }
      row = [1, 2, 3]
      try { [W.new(row)].each { |a, b = (row.clear; 9), *r| p [a, b, r] } }
      try { row }
    RUBY
  end

  def products
    others = ["[5, 6]", "[]", "W.new([7, 8])", "3..4", "nil", "a", "W.new(nil)"]
    <<~RUBY
      class W
        def initialize(v) = @v = v
        def to_ary = @v
        def inspect = "W"
      end
      a = [1, [2, 3]]
      #{lines(4) { (s = shape) && "try { a.#{pick(%w[product zip])}(#{pick(others)}) { |#{s}| p #{shown(s)}#{pick(["", "; break 4", "; next"])} } }" }}
      def sum(xs, ys) = (n = 0; xs.product(ys) { |x, y| n += x * y }; n)
      try { sum([1, 2], #{pick(["[3]", "W.new([4])", "5"])}) }
    RUBY
  end

  # --- 受け取った残りをどこにも渡さない `...` ---

  def unused_forward
    <<~RUBY
      class N
        def none(...) = 1
        def one(a, ...) = a
        def blk(...) = block_given? ? yield(1) : :none
        def on(...) = one(...)
        #{pick(["def each(...) = yield(2)", "def opt(a = 1, *r, k: 2, **o, &b) = [a, r, k, o, b.nil?]", rare("def pass(...) = method(:none).parameters")].compact)}
      end
      def top(...) = :top
      n = N.new
      h = {k: 1}
      xs = [1, 2]
      #{lines(6) { "try { #{pick(%w[n.none n.one n.blk n.on top])}(#{pick(["", "1", "1, 2", "*xs", "k: 1", "1, k: 2", "**h", "*xs, **h", "{a: 1}", "*xs, &nil"])})#{pick(["", " { |x| [x] }"]) } }" }.gsub("&nil) { |x| [x] }", "&nil)")}
    RUBY
  end

  # --- 自分で定義する freeze と frozen? ---

  def own_freeze
    <<~RUBY
      class G
        attr_accessor :v
        def initialize(v) = @v = v#{rare("; freeze")}
        #{pick(["def freeze = (@v.freeze; super)", "def freeze = 5", "def freeze\n    @log = 1\n    super()\n  end", "def frozen? = :own", "def freeze = self", rare("def freeze(x) = x")].compact)}
        def seal = freeze
        def ask = frozen?
      end
      class H < G
        #{pick(["", "def freeze = (@w = 2; super; self)", "def w = @w"])}
      end
      class Plain; attr_accessor :v; end
      g = G.new([1])
      h = H.new(+"s")
      q = Plain.new
      #{lines(7) { "try { #{pick(["g.freeze.equal?(g)", "g.frozen?", "h.freeze.equal?(h)", "h.frozen?", "g.v.frozen?", "h.v.frozen?", "h.seal.equal?(h)", "g.ask", "[1].freeze.frozen?", "\"s\".freeze.frozen?", "q.freeze.equal?(q)", "q.frozen?", "[g, q, 1].each(&:freeze).size", "[h, \"x\"].map(&:frozen?)", "g.dup.frozen?", "h.clone.frozen?", "nil.freeze.frozen?", rare("g.send(:freeze).equal?(g)")].compact)} }" }}
    RUBY
  end
end

opts = SemanticsCompare.options(ARGV, seed: 1, count: 400)
SemanticsCompare.run("argument-rest-check", opts, least: 6) { |rng| ArgumentRestCase.new(rng).source }
