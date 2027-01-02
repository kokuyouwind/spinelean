# frozen_string_literal: true

# クラスの表を使う読み方（harness/world_reader.rb。docs/decisions/2027-01-01-class-world-reader.md）の差分テスト。
#
#   $CRUBY harness/world_check.rb [--seed N] [--count N] [--jobs N] [--every N]
#
# 1. テストプログラム集（tests/programs/）の N 本に1本を、この読み方で読んで CRuby と比べる（--every 1 で全部）。いまの読み方で動くものも、
#    この読み方で動かす。途中で対象外になったものは、そこまでの出力を比べる。tests/class_world/ のものは、全部を最後まで比べる
# 2. クラスの仕組み（継承・include・prepend・extend・super・可視性・alias・undef・define_method・method_missing・定数・クラス変数・
#    シングルトン・Struct・自作の each を持つ Enumerable）を、ランダムに組み合わせたプログラムを CRuby と比べる

require_relative "semantics_compare"
require_relative "runners"
require_relative "class_world"

class WorldCase
  HEAD = <<~RUBY
    def try
      p yield
    rescue NameError, ArgumentError, TypeError, FrozenError => e
      puts "\#{e.class}: \#{e.message}"
    end

    def err
      p yield
    rescue NameError, KeyError, FrozenError, ArgumentError, TypeError => e
      p e.class
      p e.name, (e.receiver.class rescue [$!.class, $!.message]) if e.is_a?(NameError)
      p e.args, e.args.equal?(e.args) if e.is_a?(NoMethodError)
      p((e.key rescue [$!.class, $!.message]), (e.receiver rescue [$!.class, $!.message])) if e.is_a?(KeyError)
      puts e.message
    end

    def made
      p yield
    rescue => e
      puts "\#{e.class}: \#{e.message}"
    end
  RUBY
  NAMES = %i[f g h].freeze

  def initialize(rng) = @rng = rng

  def source
    return outside_values if rand(15) == 0
    return reflection if rand(5) == 0

    @mods = %w[M N].first(1 + rand(2))
    @classes = []
    parts = [HEAD]
    parts += @mods.map { |m| "module #{m}\n#{body(m, mod: true)}\nend" }
    (2 + rand(2)).times do |i|
      name = "C#{i}"
      parts << "class #{name}#{" < #{pick(@classes)}" if @classes.any? && rand(4) > 0}\n#{body(name)}\nend"
      @classes << name
    end
    parts << "S = Struct.new(:f, :v)#{pick(["", " do\n  def g(x = 1) = [:s, v, x]\n  def f = [super]\nend"])}"
    parts << pick(["", "class #{pick(@classes)}\n#{body("R")}\nend"])
    parts << "os = [#{@classes.map { |c| "#{c}.new" }.join(", ")}, S.new(1, 2)]"
    # 特異メソッドを持つオブジェクトの例外は、文面に番地が入って止まるので、少なめにする
    parts << pick(["", "", "", "", "def (os[0]).#{pick(NAMES)}(x = 0) = [:single, x]", "os[0].extend(#{pick(@mods)})", "os[1].singleton_class.include(#{pick(@mods)})"])
    parts += Array.new(8) { "try { #{call} }" }
    parts << "held = (os[0].method(:#{name}) rescue nil)\n#{pick(@classes)}.include(#{pick(@mods)})\ntry { held&.call(1) }" if rand(4) == 0
    parts << top_level if rand(2) == 0
    parts += Array.new(3) { "err { #{failing} }" }
    parts << enumerable if rand(2) == 0
    parts << block_values if rand(4) == 0
    parts += Array.new(4) { "try { #{listing} }" } if rand(3) == 0
    parts << made_values if rand(2) == 0
    parts.join("\n")
  end

  # トップレベルの `include`・`private`・`public`・`define_method`（Object に効く）
  def top_level
    n = name
    made = pick(["def #{n}(x = 0) = [:top, x]", "private def #{n}(x = 0) = [:top, x]", "public def #{n}(x = 0) = [:top, x]", "define_method(:#{n}) { |x = 1| [:top, x] }",
                 "public\ndef #{n}(x = 0) = [:top, x]\nprivate", "include #{pick(@mods)}", "p((include #{pick(@mods)}))"])
    after = pick(["", "private :#{n}", "public :#{n}", "private(:#{n}, :#{n})"])
    "#{made}\n#{"err { #{after} }\n" unless after.empty?}" + ["err { #{n} }", "err { 3.#{n}(2) }", "err { os[0].#{n} }", "try { #{pick(@classes)}::K }"].join("\n")
  end

  # 例外の `name`・`receiver`・`args`・`key` と、Method の `super_method`・`bind_call`・`original_name`
  def failing
    o = "os[#{rand(@classes.size + 1)}]"
    k = pick(@classes)
    n = name
    args = pick(["", "(1)", "(1, a: 2)", "(*[1, 2])", "(**{})", "(nil) { 1 }"])
    case rand(19)
    when 18 then pick(['e = KeyError.new("m", receiver: 5, key: 6); e.send(:initialize, "new"); raise e', 'e = NameError.new("m", :n, receiver: 5); e.send(:initialize); raise e',
                       "#{o}.instance_eval { #{pick(["os[0]", "os[1]"])}.#{n} }"])
    when 0 then "#{pick([o, k, "nil", "3", '"s"', "[1]", *@mods])}.zork#{args}"
    when 1 then "#{o}.#{n}#{args}"
    when 2 then "#{o}.public_send(:#{n}#{args == "" ? "" : ", #{args[/\((.*)\)/, 1]}"})".sub(", )", ")")
    when 3 then pick(%w[zork zork() self.zork])
    when 4 then "#{pick([k, *@mods])}::ZORK"
    when 5 then "#{k}.#{pick(["const_get(:zork)", "class_variable_get(:@@zork)", "class_variable_get(:zork)", "instance_method(:zork)", "send(:remove_method, :zork)", "send(:undef_method, :zork)", "send(:alias_method, :a, :zork)", "send(:public, :zork)"])}"
    when 6 then "#{o}.#{pick(["instance_variable_get(:zork)", 'instance_variable_get("zork")', "method(:zork)", "public_method(:#{n})"])}"
    when 7 then "raise #{pick(["NameError.new", 'NameError.new("m")', 'NameError.new("m", :n)', 'NameError.new("m", :n, receiver: 3)', 'NoMethodError.new("m", "n", [1], receiver: nil)', 'KeyError.new("m", receiver: 1, key: 2)', 'KeyError.new("m", key: nil)', 'NoMethodError, "m"', "KeyError"])}"
    when 8 then "{ a: 1, \"b\" => 2 }.fetch(#{pick([":a", ":z", '"b"', '"z"', "nil", ":z, 3"])})"
    when 9 then "S.new(1, 2)[#{pick([":f", ":z", '"z"', "0"])}]"
    when 10, 11 then "#{o}.method(:#{n}).super_method#{pick(["&.call(4)", "&.owner", "&.name", "&.super_method&.owner", "&.unbind&.bind_call(#{o}, 1)"])}"
    when 12 then "#{k}.instance_method(:#{n}).#{pick(["super_method&.owner", "super_method&.super_method&.owner", "bind_call(#{o}, 5)", "bind_call(#{o}#{args == "" ? "" : ", 1, a: 2"})", "original_name", "bind(#{o}).call"])}"
    when 13 then "#{o}.method(:#{n}).#{pick(%w[original_name name owner])}"
    when 14 then "[1, 2].map(&#{pick(["#{o}.method(:#{n})", "3.method(:+)", '"x".method(:*)', "[0].method(:push)", "{ 1 => 2 }.method(:fetch)"])})"
    when 15 then "x = (#{o}.zork rescue $!); y = (#{o}.zork rescue $!); [x.equal?(x), x.equal?(y), x == x, x.equal?(3)]"
    when 16 then "#{o}.instance_eval { #{pick(["zork", "zork()", "#{n}(1)", "@a.zork"])} }"
    else "begin; #{o}.zork(8); rescue NameError => e; raise#{pick([" e", ""])}; end"
    end
  end

  # メソッドの一覧とシングルトンクラス（並び順は決まらないので、並べ替えるか、含むかだけを見る）
  def listing
    o = "os[#{rand(@classes.size + 1)}]"
    k = pick([*@classes, *@mods])
    vis = pick(["", "public_", "private_", "protected_"])
    case rand(8)
    when 0 then "(#{o}.#{vis}methods - Object.instance_methods - Object.private_instance_methods).sort"
    when 1 then "#{o}.#{pick(["#{vis}methods", "send(:#{vis}methods)"])}.#{pick(["include?(:#{name})", "count { |m| m == :#{name} }", "map(&:to_s).include?(\"#{name}\")", "grep(/\\A[fgh]\\z/).sort", "select { |m| m.size == 1 }"])}"
    when 2 then "#{o}.#{vis}methods(#{pick(%w[false true])}).select { |m| m.size == 1 }.sort"
    when 3 then "(#{k}.#{vis}instance_methods - Object.instance_methods - Object.private_instance_methods).sort"
    when 4 then "#{k}.#{vis}instance_methods(#{pick(%w[false true])}).include?(:#{name})"
    when 5 then "#{pick(@classes)}.singleton_class.#{pick(["to_s", "inspect", "name", "instance_methods(false).sort", "instance_method(:#{name}).owner", "ancestors.first(3)"])}"
    when 6 then "#{pick(@classes)}.#{pick(["singleton_methods(false).sort", "method(:singleton_methods).call(false)", "singleton_class.instance_method(:#{name}).super_method&.owner", "method(:#{name}).owner", "method(:new).owner", "constants.sort"])}"
    else "#{o}.method(:#{pick(%w[to_s class frozen? == respond_to? send])}).owner"
    end
  end

  # parameters・arity、private_constant、クラスの freeze、respond_to_missing? のあるオブジェクトの method、組み込みの instance_method
  def reflection
    params = lambda do |lam|
      req = %w[a b].first(rand(3))
      req << "(c, d)" if rand(6) == 0
      rest = pick(["", "", "*r", "*"])
      opt = pick(["", "", "o = 1", "o = 1, q = 2"])
      post = opt.empty? && rest.empty? ? "" : pick(["", "", "z"])
      key = pick(["", "", "k:", "j: 1", "k:, j: 1"])
      (req + [opt, rest, post, key, pick(["", "", "**s"]), lam ? "" : pick(["", "&e"])]).reject(&:empty?).join(", ")
    end
    ask = pick(["parameters", "arity", "then { |m| [m.arity, m.parameters, m.name, m.owner] }", "unbind.parameters"])
    calls = [
      -> { "R1.new.method(:#{pick(%w[f g h v v= df al])}).#{ask}" }, -> { "R1.instance_method(:#{pick(%w[f g h v v= df al])}).#{pick(%w[parameters arity owner name])}" },
      -> { "R1.new.#{pick(%w[f g h df])}(#{pick(["", "1", "1, 2", "1, k: 3"])})" },
      -> { "#{pick(%w[PC PD])}::#{pick(%w[X Y Z W])}" }, -> { "#{pick(%w[PC PD])}.#{pick(["constants.sort", "const_get(:X)", "const_get(:Y)", "const_defined?(:X)", "x", "y", "constants(false).sort"])}" },
      -> { "defined?(#{pick(%w[PC PD])}::#{pick(%w[X Y Z W])})" }, -> { "#{pick(%w[PC PD])}.#{pick(%w[private_constant public_constant])}#{pick(["", "(:X)", "(:Y)", '("X", :Y)', "(:W)"])}" },
      -> { "#{pick(%w[FA FB FM])}.#{pick(["freeze", "frozen?", "class_eval { def zz = 1 }", "const_set(:Q, 1)", "define_method(:n) { 1 }", "attr_reader :n", "include(Comparable)", "send(:remove_method, :f)", "instance_variable_set(:@a, 1)", "class_variable_set(:@@a, 1)", "instance_variable_get(:@a)", "send(:alias_method, :n, :f)", "instance_methods(false)", "name", "private_constant", "send(:alias_method, :n)", "include(String)", "extend(FM)", "singleton_class.const_set(:W, 1)", "singleton_class.allocate", "send(:undef_method, :zork)", "remove_class_variable(:@@a)", "attr_accessor(:n, :o)"])}" },
      -> { "#{pick(%w[FA FB])}.new.#{pick(["f", "frozen?", "tap { |x| x.instance_variable_set(:@q, 1) }.class", "dup.f"])}" }, -> { "def (#{pick(%w[FA FB FM])}).sing = 4" },
      -> { "class #{pick(%w[FA FB])}; #{pick(["def f = 9", "N = 3", "@@n = 1", "@n = 2", "private :f", "undef f", "alias n f", "self"])}; end" }, -> { "class #{pick(%w[PC PD])}::#{pick(%w[X Z V])}; 7; end" }, -> { "class FC < #{pick(%w[FA FB])}; def g = [f]; end; FC.new.g" },
      -> { "RM.new.method(:#{pick(%w[zork nope f to_s])}).#{pick(["call", "call(1, 2)", "arity", "owner", "name", "parameters", "receiver.class", "to_proc.call(3)"])}" }, -> { "RM.new.#{pick(["public_method(:zork).call", "respond_to?(:zork)", "respond_to?(:nope)", "zork(1)", "nope"])}" },
      -> { "#{pick(["R1", "Object", "Kernel", "Comparable"])}.instance_method(:#{pick(%w[to_s class frozen? clamp f respond_to?])}).#{pick(%w[owner name class])}" },
      -> { "#{pick(["R1.new", "RM.new"])}.then { |x| #{pick(["RM", "R1"])}.instance_method(:f).bind_call(x#{pick(["", ", 1"])}) }" }
    ]
    made = "{ |#{params.(true).gsub(/[*]{1,2}(?=,|\z)/) { |x| "#{x}u" }.sub(/\*u(.*)\*\*u/, '*u\1**w')}| [:df] }"
    <<~RUBY
      #{HEAD}
      class R1
        attr_accessor :v
        def f(#{params.(false)}) = [:f]
        def g(#{params.(false)}) = [:g]
        #{pick(["private ", "protected ", ""])}def h(#{params.(false)}) = [:h]
        alias al f
        define_method(:df) #{made}
      end
      class PC
        X = 1
        Y = [2]
        module Z; end
        def self.x = X
        def self.y = self::Y
        private_constant :#{pick(%w[X Y Z])}#{pick(["", ", :X"])}
        #{pick(["def self.const_missing(n) = [:cm, n]", "", "", ""])}
      end
      class PD < PC; #{pick(["X = 5", "W = 3; private_constant :W", "def self.x = X"])}; end
      class FA; @a = 3; def f = :fa; end
      class FB < FA; #{pick(["", "def f = [:fb, super]"])}; end
      module FM; def self.f = :fm; end
      #{pick(%w[FA FB])}.freeze#{pick(["", "; FM.freeze"])}
      class RM
        def f = :rm
        def respond_to_missing?(m, all) = #{pick(["m == :zork", "(p [m, all]; m == :zork)", "m == :zork && all"])}
        def method_missing(m, *a) = m == :zork ? [:mm, a] : super
      end
      #{Array.new(12) { "#{pick(%w[try err])} { #{pick(calls).()} }" }.join("\n")}
    RUBY
  end

  # `each` の途中の出力で、どこまで進んだかも比べる
  def enumerable
    vs = Array.new(rand(5)) { pick(%w[1 2 3 2.0 nil :b "a" [1,2]]) }
    each = vs.each_with_index.map { |v, i| "yield(#{v}); puts \"e#{i}\"" }.join("; ")
    "class E\n  include Enumerable\n  def each\n    #{each}\n    self\n  end\nend\n" + Array.new(5) { "try { E.new.#{enum_call} }" }.join("\n")
  end

  def enum_call
    v = pick(%w[1 2 nil "a" Integer String :b])
    n = pick(%w[0 1 2 2.5 -1 nil "a"])
    b = pick(["{ |x| x }", "{ |x| x == #{v} }", "{ |x| x.to_s }", "{ |x| p x; x.nil? }"])
    case rand(12)
    when 0 then "#{pick(%w[any? all? none? one?])}(#{v})"
    when 1 then "#{pick(%w[any? all? none? one? find find_index count partition reject])} #{b}"
    when 2 then "#{pick(%w[find_index count include? member?])}(#{v})"
    when 3 then "#{pick(%w[first take drop])}(#{n})"
    when 4 then "#{pick(%w[min max])}#{pick(["", "(#{n})"])}"
    when 5 then "#{pick(%w[min max])} { |a, b| #{pick(["a.to_s <=> b.to_s", "(a.to_s.size - b.to_s.size).to_f", "nil", "0"])} }"
    when 6 then "#{pick(%w[inject reduce])}(#{pick([":+", "1, :+", "10, \"-\"", ":to_s"])})"
    when 7 then "inject { |a, b| [a, b].to_s }"
    when 8 then "#{pick(%w[each_slice each_cons])}(#{n}) { |x| p x }.class"
    when 9 then "#{pick(%w[min_by max_by sort_by])} { |x| x.to_s }"
    when 10 then "#{pick(%w[min_by max_by])}(#{n}) { |x| x.to_s }"
    else pick(["to_a", "first", "each_with_index.to_a", "each_entry { |x| p x }.class", "tally", "uniq", "zip([1, 2])", "sum", "sort", "take_while { |x| x }"])
    end
  end

  # 組み込みのメソッドのブロックの値: 変換される値・例外・組み込みを継承したクラスの値を、ブロックの渡し方を変えて返す
  def block_values
    value = pick(["1", "2.5", "nil", ":b", '"s"', "[1, :a]", "V.new", 'W.new("w")', "L[1]", 'StandardError.new("m")', "StandardError.new", "T.new", "Float::NAN"])
    call = pick(['"axa".gsub("a")', '"axa".sub("x")', "[1, 2].sum", "[1, 2].sum(0)", "[1, 2].sum(1.5)", "G.new.flat_map", "G.new.to_h", "G.new.sum", "G.new.map", "[1, 2].each_slice(1).sum", '"ab".then'])
    block = pick(["{ #{value} }", "{ next #{value} }", "{ |x| next 3 if x == 1; #{value} }", "{ [1].each { next #{value} }; #{value} }", "{ break #{value} }", "{ |x| x }"])
    passed = pick([block, block, "(&proc #{block})", "(&:val)"])
    passed = block if passed == "(&:val)" && !call.start_with?("G") || call.end_with?(")")
    <<~RUBY.chomp
      class V; def to_s = "v"; end
      class W < String; end
      class L < Array; def to_s = "l"; end
      class T; def to_ary = [:k, 2]; end
      class H; def val = #{value}; end
      class G
        include Enumerable
        def each = (yield H.new; puts "g"; yield H.new; self)
      end
      def show(x) = x.instance_of?(Array) ? x.map { |y| show(y) } : [Integer, Float, NilClass, Symbol, String, Hash].include?(x.class) ? x : x.class
      try { show(#{call}#{passed}) }
    RUBY
  end

  # 外から来る値（ENV・RUBY_ENGINE）。同一性や Time と一緒には読まないので、プログラムを分ける
  def outside_values
    key = -> { pick(%w["SPW_A" "SPW_B" "SPW_NONE" :SPW_A nil]) }
    object = rand(2) == 0
    envs = ["ENV[#{key.()}]", "ENV[#{key.()}] == \"1\" ? 1 : 2", "ENV[#{key.()}].to_s + \"b\"", "(ENV[#{key.()}] || 3)"]
    engine = ['RUBY_ENGINE == "ruby"', '"jruby" != RUBY_ENGINE', 'RUBY_ENGINE == "spinel" ? 1 : 2', 'RUBY_VERSION >= "3.0"', 'RUBY_ENGINE.size']
    envs += ["ENV.fetch(#{key.()}, 2)", "ENV.fetch(#{key.()})", "ENV.fetch(#{key.()}) { |k| [k] }", "ENV.key?(#{key.()})", "ENV.delete(#{key.()})", "ENV[#{key.()}] = #{pick(['"x"', "nil", "3"])}", "ENV.to_h.class", "ENV.include?(#{key.()})",
             "ENV.dup", "ENV.clone", "ENV.freeze", "ENV.values_at(#{key.()}, #{key.()})", "ENV.select { |k, v| k.start_with?(\"SPW\") }.to_a", "ENV.class", "ENV.zork", "ENV.to_s"] if object
    <<~RUBY
      def made
        p yield
      rescue KeyError => e
        p e.class, e.message, e.key
      rescue => e
        puts "\#{e.class}: \#{e.message}"
      end
      class K; def initialize = @v = ENV["SPW_A"]; def v = @v; end
      #{'ENV["SPW_A"] = "1"' if object}
      #{Array.new(8) { "made { #{pick(pick([envs, envs, engine]))} }" }.join("\n")}
      made { K.new.v }
    RUBY
  end

  # 組み込みのクラスの `new`（既定値のブロックを持つ Hash など）・数の変換・例外のクラス
  def made_values
    "#{pick(["", "class Hash; def zork = [:hash_zork, size]; end", "class SubHash < Hash; def initialize(*a, **k, &b) = (super; self[:own] = 1); end"])}\n" +
      Array.new(8) { "made { #{made_value} }" }.join("\n")
  end

  def made_value
    key = pick(%w[:a 1 "s" nil 2.5 [1]])
    block = pick(["{ |h, k| h[k] = [k] }", "{ |h, k| k.to_s }", "{ |_, k| k }", "{ 7 }", "{ |*a| a.size }", "{ |h| h.size }", "{ |h, k| h.size < 3 ? (h[[h.size]] = 1; h[k.to_s]) : k }", "(&->(h, k) { [k] })"])
    hash = pick(["Hash.new #{block}", "Hash.new#{block}", "Hash.new(3)", "Hash.new", "Hash.new(4, capacity: 2)", "Hash.new(capacity: 9) #{block.start_with?("(") ? "{ 1 }" : block}", "Hash.new(1) { 2 }", "Hash.new(1, 2)", "Hash.new(zork: 1)", "{ 1 => 2 }.merge(Hash.new { 5 })", "{ 1 => 2 }.tap { |h| h.default_proc = proc #{block.start_with?("(") ? "{ 1 }" : block} }"]).sub("Hash.new{", "Hash.new {")
    num = -> { pick(%w[1 0 -3 2.5 1r 3/2r 0.0]) }
    bad = pick(["NotImplementedError", "LoadError", "ScriptError", "SecurityError", "RegexpError"])
    case rand(14)
    when 0..3
      steps = Array.new(1 + rand(3)) { pick(["h[#{key}]", "h[#{key}] = 5", "h.fetch(#{key}, 0)", "h.key?(#{key})", "h.default", "h.default(#{key})", "h.default_proc.class", "h.default = 8", "h.default_proc = nil", "h.delete(#{key})", "h[#{key}] ||= 6"]) }
      view = pick(["h", "h.size", "h.dup[#{key}]", "h.merge({ z: 1 })[#{key}]", "h.select { true }[#{key}]", "h.reject { false }.default_proc", "h.to_a", "h.transform_values(&:to_s)[#{key}]", "h.freeze[#{key}]", "h.compact[#{key}]", "h == { 1 => 2 }", "h.sort_by { |k, v| k.to_s }.to_h[#{key}]", "h.invert[#{key}]", "h.clear[#{key}]", "h.to_h[#{key}]", "h.filter_map { |k, v| k }", "h.replace({ q: 1 })[#{key}]", "h.min_by { |k, v| k.to_s }", "h.group_by { |k, v| v.class }[#{key}]", "h.partition { true }"])
      "h = #{hash}; #{steps.join("; ")}; #{view}"
    when 4 then "String.new(#{pick(["", '"ab"', "capacity: 5", '"ab", capacity: 5', "nil", "3", '"a", "b"', '"a", zork: 1', ":a"])})"
    when 5 then "Array.new(#{pick(["", "2", "2, :x", "-1", '"a"', "nil", ":b", "1, 2, 3", "[1, 2]", "2**70", "2**62", "2**60, 1", "-2**63 - 1"])})#{pick(["", " { |i| i * 2 }"])}"
    when 6 then "Regexp.new(#{pick(['"a.b"', '"(a"', '"["', '"a", true', '"a", 3', "/x/i", '"a", nil', '"[b-a]"'])})#{pick(["", '.match("xa")', ".source", ".options", " == /a/"])}"
    when 7 then "#{pick(%w[Complex Rational])}(#{num.()}#{pick(["", ", #{num.()}"])})"
    when 8 then "#{pick(%w[Integer Float])}(#{pick(['"12"', '"z"', '"1_0"', '" 3 "', "4.7", "nil", '""', ":a", '"0x1f"'])}#{pick(["", ", exception: false", ", exception: true"])})"
    when 9 then "t = Time.at(#{rand(10**9)}#{pick(["", ", #{rand(10**6)}"])}); #{pick(["t.to_i", "t.to_f", "t.usec", "(t + 5) > t", "t <=> Time.at(3)", "t == t + 0", "t.getutc", "t.class", "t.is_a?(Comparable)", "Time.ancestors", "[t.getutc]", "t - Time.at(1)", "t.zork"])}"
    when 10 then "Time.#{pick(%w[utc gm])}(#{1970 + rand(99)}, #{1 + rand(12)}, #{1 + rand(28)}).#{pick(%w[to_s inspect to_i wday yday month year to_a])}"
    when 11 then "begin; raise #{bad}#{pick(["", ', "m"', ".new(3)"])}; rescue #{pick([bad, "ScriptError", "StandardError", "Exception"])} => e; [e.class, e.message, e.class.superclass, e.is_a?(StandardError), e.inspect]; rescue Exception => e; [:out, e.class]; end"
    when 12 then "b = BasicObject.new; #{pick(["b.zork", "b.inspect", "b == b", "b != 3", "!b", "Object === b", "BasicObject === b", "[b].size", "[b, 1].count { |x| Object === x }", "b.class", "b.instance_eval { 3 }", "[1, b].include?(1)"])}"
    else "h = #{pick(%w[SubHash Hash])}.new#{pick(["", "(2)", "(capacity: 3)", " { |_, k| k }"])}; [h[:own], h[:zz], h.class]"
    end
  end

  private

  def rand(n) = @rng.rand(n)
  def pick(xs) = xs[rand(xs.size)]
  def name = pick(NAMES)
  def other = pick(NAMES)

  def body(tag, mod: false)
    Array.new(2 + rand(4)) { "  #{statement(tag.downcase, mod)}" }.join("\n")
  end

  def statement(tag, mod)
    n = name
    case rand(25)
    when 0..5 then "def #{n}(x = 0) = [:#{tag}, x]"
    when 6 then "def #{n}(x = 0) = [:#{tag}, *(defined?(super) ? super : :top)]"
    when 7 then "def #{n}(x = 0) = [:#{tag}, x, #{other}(x + 1)].flatten.first(5) if false || #{pick(%w[true false])}"
    when 8 then pick(["private", "public", "protected"])
    when 9 then "#{pick(%w[private public protected])} def #{n}(x = 0) = [:#{tag}_v, x]"
    when 10 then "alias #{other} #{n} if method_defined?(:#{n})"
    when 11 then "define_method(:#{n}) { |x = 3| [:#{tag}_d, x] }"
    when 12 then mod ? "def self.included(k) = (puts \"in \#{k}\")" : "include #{pick(@mods)}"
    when 13 then mod ? "K = :#{tag}" : "prepend #{pick(@mods)}"
    when 14 then "K = :#{tag} unless const_defined?(:K, false)"
    when 15 then "def #{n}(*) = K"
    when 16 then "@@c#{tag} = #{rand(5)}; def #{n}(x = 0) = @@c#{tag} += x"
    when 17 then "def method_missing(m, *a) = m == :#{pick(%i[zork f])} ? [:mm, a] : super"
    when 18 then "def respond_to_missing?(m, all = false) = m == :zork || super"
    when 19 then mod ? "module_function def #{n}(x = 0) = [:#{tag}_mf, x]" : "class << self; def #{n}(x = 0) = [:#{tag}_s, self, x]; end"
    when 20 then "undef_method(:#{n}) if method_defined?(:#{n}, false) && #{pick(%w[true false])}"
    when 21 then "#{pick(%w[private public protected])} :#{n} if method_defined?(:#{n}) || private_method_defined?(:#{n})"
    when 22 then mod ? "module_function :#{n} if instance_methods(false).include?(:#{n})" : "private_class_method :new if false"
    when 23 then "puts [method_defined?(:#{n}, true), private_method_defined?(:#{n}), public_method_defined?(:#{n})].inspect"
    else "remove_method(:#{n}) if instance_methods(false).include?(:#{n})"
    end
  end

  def call
    o = "os[#{rand(@classes.size + 1)}]"
    k = pick(@classes)
    case rand(16)
    when 0..4 then "#{o}.#{name}"
    when 5 then "#{o}.#{name}(7)"
    when 6 then "#{o}.send(:#{name}, 2)"
    when 7 then "#{o}.public_send(:#{name})"
    when 8 then "#{o}.zork(1)"
    when 9 then "[#{o}.respond_to?(:#{name}), #{o}.respond_to?(:#{name}, true), #{o}.respond_to?(:zork)]"
    when 10 then "#{k}.ancestors.first(4)"
    when 11 then "#{pick([k, *@mods])}.#{name}"
    when 12 then "#{k}::K"
    when 13 then "#{k}.instance_method(:#{name}).owner"
    when 14 then "#{o}.method(:#{name}).call(5)"
    else "[#{o}.is_a?(#{pick(@mods)}), #{pick(@mods)} === #{o}, #{k} <= #{pick(@classes)}]"
    end
  end
end

opts = { seed: 1, count: 400, jobs: [Etc.nprocessors, 4].min, every: 8 }
OptionParser.new { |o| opts.each_key { |k| o.on("--#{k} N", Integer) { opts[k] = _1 } } }.parse!

read = ->(source) { ClassWorld.program(source) || raise(SpinelAst::Unsupported, "world") }
SemanticsCompare.run("world-check", opts, least: 4, read:) { |rng| WorldCase.new(rng).source }

# この読み方でだけ動くプログラム（tests/class_world/）は全部、最後まで同じになることを確かめる
whole = Dir[File.join(ROOT, "tests", "class_world", "*.rb")].sort
files = whole + Dir[File.join(ROOT, "tests", "programs", "*.rb")].sort.each_slice(opts[:every]).map { |fs| fs[opts[:seed] % fs.size] }
found = Array.new(opts[:jobs]) do |j|
  r, w = IO.pipe
  pid = fork do
    r.close
    out = files.each_with_index.filter_map do |f, i|
      next if i % opts[:jobs] != j

      input = ProgramInput.lines(f).first
      prog = ClassWorld.program(RequiredFiles.read(f), input, file: f) or next [f, :unread]
      got = run_lean(JSON.generate(prog, max_nesting: 0), "cruby", timeout: 30)
      next [f, :late] if %w[Timeout LeanOutOfFuel LeanOutOfMemory].include?(got.exc)

      want = run_cruby(f, input:, timeout: 30)
      stopped = got.exc == "LeanOutOfModel"
      next [f, stopped ? :out : :same] if stopped ? want.stdout.start_with?(got.stdout) : want.to_h == got.to_h

      [f, :different, "CRuby: #{want.show}\n意味論: #{got.show}"]
    end
    w.write(Marshal.dump(out))
    w.close
    exit!(0)
  end
  w.close
  [pid, r]
end.flat_map { |pid, r| Marshal.load(r.read).tap { Process.wait(pid) } }
found.each { |f, kind, why| puts f, why if kind == :different }
counts = found.map { _1[1] }.tally
counts.default = 0
abort "world-check: テストプログラム #{counts[:different]} 本で違う出力になりました" if counts[:different].positive?
short = found.select { |f, kind, _| whole.include?(f) && kind != :same }.map { _1[0, 2] }
abort "world-check: 最後まで動くはずのプログラムが動きません（#{short}）" if short.any?
abort "world-check: 比べられたテストプログラムが少なすぎます（#{counts}）" if counts[:same] * 3 < files.size
puts "world-check: テストプログラム #{files.size} 本のうち、全部同じ #{counts[:same]} 本、途中で対象外 #{counts[:out]} 本（そこまでの出力は同じ）、読めない #{counts[:unread]} 本、時間切れ #{counts[:late]} 本"
