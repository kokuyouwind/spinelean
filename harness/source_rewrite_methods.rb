# frozen_string_literal: true

module SourceRewrite
  # Method と UnboundMethod の値（docs/decisions/2026-12-24-instance-exec.md）。
  #
  #   o.method(:f)  K.instance_method(:f)  method(:puts)  m.unbind.bind(o)  m.super_method  m.arity
  #
  # 意味論は Method の値を、必須の引数だけのメソッドを呼ぶ lambda としてだけ持つ。そこで、メソッドごとに値を作る `__sr_mN(o)` を
  # 置き、呼び方・持ち主・引数の並びをこのファイルの def から決めたオブジェクトを返す。どのクラスの f が見つかるかは、実行時に
  # 受け手のクラスで決める。組み込みのクラスのメソッドなら、同じ引数を渡して呼ぶだけで、arity などは意味論の対象外で止まる。
  class MethodPass < Pass
    include Prelude
    include MethodNames

    BOUND = "Method#{PREFIX}object"
    UNBOUND = "Unbound#{PREFIX}object"
    NAME = /\A[a-z_]\w*[?!]?\z/
    # レシーバなしで呼ぶ組み込みのメソッドと、[渡せる引数の数の下限, 上限（nil はいくつでも）, arity, parameters]
    KERNEL = { puts: [0, nil, -1, "[[:rest]]"], p: [0, nil, -1, "[[:rest]]"], print: [0, nil, -1, "[[:rest]]"], format: [0, nil, -1, "[[:rest]]"], sprintf: [0, nil, -1, "[[:rest]]"],
               Integer: [1, 2, -2, "[[:req, :arg], [:opt, :base], [:key, :exception]]"], Float: [1, 1, -2, "[[:req, :arg], [:key, :exception]]"], Rational: [1, 2, -1, "[[:rest]]"], Complex: [1, 2, -1, "[[:rest]]"],
               String: [1, 1, 1, "[[:req]]"], Array: [1, 1, 1, "[[:req]]"] }.freeze
    # 見つかるメソッドを変えるもの、Method の値かを問うもの
    HIDDEN = /\b(?:private|private_class_method|protected|undef|undef_method|remove_method|class_eval|module_eval|class_exec|BasicObject|prepend|refine|define_method|define_singleton_method|Method|UnboundMethod|ObjectSpace)\b/n
    # harness/ast.rb がクラスをヒープに置くもの
    HEAP = /\b(?:freeze|frozen\?|compare_by_identity|instance_exec|instance_eval)|\bdef\s+(?:==|eql\?|hash)/n
    RESERVED = %i[method public_method instance_method bind bind_call unbind super_method respond_to? method_missing respond_to_missing? is_a?].freeze
    LOOKUPS = %i[method public_method instance_method].freeze

    private

    def plan
      sites = @nodes.select { |n| n.is_a?(Prism::CallNode) && LOOKUPS.include?(n.name) && n.block.nil? && n.arguments&.arguments&.size == 1 && !n.safe_navigation? }
      return if sites.empty? || helpers_redefined? || code.match?(HIDDEN) || @nodes.any? { |d| d.is_a?(Prism::DefNode) && (RESERVED.include?(d.name) || enclosing(d, Prism::BlockNode)) }
      return if @nodes.any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && %w[Object Kernel Comparable Enumerable].include?(n.constant_path.slice) }
      # Method の値の呼び出しに、キーワード引数を渡せない
      return if @nodes.any? { |n| n.is_a?(Prism::CallNode) && %i[call bind_call [] yield].include?(n.name) && n.arguments&.arguments&.any?(Prism::KeywordHashNode) }
      return if code.include?(":===") || @nodes.any? { |w| w.is_a?(Prism::WhenNode) && w.conditions.any? { |c| !fixed_pattern?(c) } }
      return if sites.all? { |n| n.receiver.nil? && !KERNEL.key?(literal(n)) } && !blocks? && !code.match?(/\.\s*(?:owner|receiver|unbind|super_method|original_name)\b/n)

      classes or return
      @made = {}
      edits = sites.to_h { |n| [n, site(n)] }.compare_by_identity
      return if edits.value?(nil)

      edits.each { |n, new| @edits[n] = -> { new.respond_to?(:call) ? instance_exec(&new) : new } }
      @nodes.each { |n| guard(n) }
      front, after = @made.values.partition { |_, _, k| k.nil? }
      after.group_by { |_, _, k| k }.each do |k, ms|
        c = @nodes.find { |x| (x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode)) && x.name == k }
        was = @edits[c]
        @edits[c] = -> { (was ? instance_exec(&was) : inner(c)) + "; #{ms.map { _2 }.join(" ")}".b }
      end
      prepend_definitions { "#{prelude} #{front.map { _2 }.join(" ")}" }
    end

    # `when m` の m が Method でないと分かるもの
    def fixed_pattern?(c) = constant?(c) || c.is_a?(Prism::ConstantReadNode) || c.is_a?(Prism::RangeNode) || c.is_a?(Prism::RegularExpressionNode)

    def literal(n) = (a = n.arguments.arguments[0]).is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) ? a.unescaped.to_sym : nil

    # このファイルのクラスの、名前 => [上のクラスの名前, { メソッド名 => def か :reader }, { クラスの関数の名前 => def }]。
    # モジュールを取り込むなど、メソッドの見つかり方をここで決められないものがあれば nil
    def classes
      ks = @nodes.grep(Prism::ClassNode)
      return if @nodes.any? { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[include extend].include?(n.name) }
      return unless ks.all? { |k| k.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[k]].equal?(@root) } && ks.map(&:name).uniq.size == ks.size

      @classes = (ks + @nodes.grep(Prism::ModuleNode)).to_h do |k|
        ds = @nodes.select { |d| d.is_a?(Prism::DefNode) && enclosing(d, Prism::ClassNode, Prism::ModuleNode).equal?(k) }
        own, cls = ds.reject { |d| enclosing(d, Prism::DefNode) }.partition { |d| d.receiver.nil? && !singleton_def?(d) }
        up = k.is_a?(Prism::ClassNode) ? k.superclass : nil
        [k.name, [up.is_a?(Prism::ConstantReadNode) ? up.name : up && :"?", readers(k).merge(own.to_h { [_1.name, _1] }), cls.to_h { [_1.name, _1] }]]
      end
    end

    # クラスの本体の attr_reader・attr_accessor が作るメソッド（def はないので :reader）
    def readers(k)
      calls = (k.body.is_a?(Prism::StatementsNode) ? k.body.body : []).select { |c| c.is_a?(Prism::CallNode) && c.receiver.nil? && %i[attr_reader attr_accessor].include?(c.name) }
      calls.flat_map { |c| c.arguments&.arguments || [] }.grep(Prism::SymbolNode).to_h { [_1.unescaped.to_sym, :reader] }
    end

    def ancestors(k)
      out = []
      while k && @classes[k] && !out.include?(k)
        out << k
        k = @classes[k][0]
      end
      out
    end

    # alias で作るメソッドの名前
    def aliased
      @aliased ||= @nodes.filter_map do |n|
        a = n.is_a?(Prism::AliasMethodNode) ? n.new_name : (n.arguments&.arguments&.first if n.is_a?(Prism::CallNode) && n.name == :alias_method)
        a.unescaped.to_sym if a.respond_to?(:unescaped)
      end
    end

    def class?(k) = @nodes.any? { |x| x.is_a?(Prism::ClassNode) && x.name == k }

    # 上のクラスがどれもこのファイルにあるか
    def closed?(k) = @classes[ancestors(k).last][0].nil?

    def tops = @tops ||= @root.statements.body.grep(Prism::DefNode).select { _1.receiver.nil? }.to_h { [_1.name, _1] }

    def site(n)
      f = literal(n)
      return if f.nil? || !(f.match?(NAME) || KERNEL.key?(f)) || aliased.include?(f)
      return unbound(n, f) if n.name == :instance_method
      return bare(n, f) if n.receiver.nil?

      r = n.receiver
      return class_function(r.name, f) if r.is_a?(Prism::ConstantReadNode) && @classes.key?(r.name)
      return if f == :new || heredocs_in?(n)

      v = temp
      body = found(v, f, n)
      -> { "(#{v} = (#{text(r)}); #{body})" }
    end

    # n より前に定義がすんでいるクラス。メソッドの中なら、呼ばれるときには全部すんでいるとみなす（まだなら CRuby も NameError になる）
    def defined_at(n)
      return @classes.keys if enclosing(n, Prism::DefNode)

      @nodes.select { |x| (x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode)) && x.location.start_offset < n.location.start_offset }.map(&:name)
    end

    # v のクラスで見つかる f の Method
    def found(v, f, n)
      ready = defined_at(n)
      owners = ready.select { |k| @classes[k][1].key?(f) }.sort_by { |k| -ancestors(k).size }
      own = owners.map { |k| "#{v}.is_a?(#{k}) ? #{maker(k, f)}(#{v}) : " }.join
      holders = ready.select { |k| ancestors(k).any? { |c| @classes[c][2].key?(f) } }
      own += "#{holders.map { |k| "#{v} == #{k} ? #{class_function(k, f)} : " }.join}" if holders.any?
      "#{own}#{has_text(v, f)} ? #{builtin(f)}(#{v}) : #{missing(f)}"
    end

    # f を持たない受け手。NameError のメッセージは作らないので、読むところがあれば止まる
    def missing(f)
      return oom("Object#method of a name that the object does not have") if tops.key?(f) || DispatchPass::PRIVATE.include?(f) || code.match?(/\.\s*(?:message|full_message|inspect|detailed_message)\b|\bp e\b/n)

      "raise(NameError)"
    end

    def oom(why) = "#{PREFIX}out_of_model(\"#{why}\")"

    # レシーバのない `method(:f)`
    def bare(n, f)
      # ブロックの中の self が替わる
      return if code.match?(/\binstance_(?:exec|eval)\b/n) && enclosing(n, Prism::BlockNode, Prism::LambdaNode)

      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
      d = enclosing(n, Prism::DefNode)
      if c
        return unless d && d.receiver.nil? && !singleton_def?(d) && c.is_a?(Prism::ClassNode)
        return "(#{v = temp} = self; #{found(v, f, n)})" if @classes.any? { |_, (_, own, _)| own.key?(f) }
      end
      return "#{top(f)}()" if tops.key?(f)

      "#{kernel(f)}()" if KERNEL.key?(f) && @nodes.none? { |x| x.is_a?(Prism::DefNode) && x.name == f }
    end

    # key の Method を作る def の名前。k があれば、クラス k の定義の後に置く
    def made(key, k = nil)
      @made[key] ||= [temp, nil, k]
      return @made[key][0] if @made[key][1]

      @made[key][1] = ""
      @made[key][1] = yield(@made[key][0])
      @made[key][0]
    end

    def top(f)
      made([:top, f]) { |m| "def #{m}(); #{bound("nil", f, "Object", tops[f]) { |as, b| "#{f}(#{as_list(as, b)})" }}; end;" }
    end

    def kernel(f)
      min, max, arity, ps = KERNEL[f]
      call = max ? arms(min, max - min, false, "") { |as, _| "#{f}(#{as})" } : "#{f}(*a)"
      made([:kernel, f]) { |m| "def #{m}(); #{value("nil", f, oom("Method#owner of a builtin method"), arity, ps, "->(a#{", b" if blocks?}) { #{call} }", "nil", nil, nil)}; end;" }
    end

    # 組み込みの値のメソッド f の Method。名前が読めないものは作らない
    def builtin(f)
      return "#{PREFIX}no_method" unless readable?(f) || @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == f }

      made([:builtin, f]) do |m|
        body = blocks? ? "->(a, b) { b ? o.#{f}(*a, &b) : o.#{f}(*a) }" : "->(a) { o.#{f}(*a) }"
        "def #{m}(o); #{value("o", f, *%w[owner arity parameters].map { oom("Method##{_1} of a builtin method") }, body, "nil", oom("Method#super_method of a builtin method"), oom("UnboundMethod#bind of a builtin method"))}; end;"
      end
    end

    # harness/ast.rb が、組み込みの値のメソッドとして読む名前か
    def readable?(f)
      require_relative "ast" unless defined?(SpinelAst)
      SpinelAst::RECEIVER_SENDS.include?(f.to_s)
    end

    # クラス k が定義する f の、受け手 o の Method
    def maker(k, f)
      made([k, f], k) do |m|
        d = @classes[k][1][f]
        alone = @classes.none? { |c, (_, own, _)| c != k && own.key?(f) && (ancestors(c).include?(k) || ancestors(k).include?(c)) }
        up = ancestors(k).drop(1).find { |c| @classes[c][1].key?(f) }
        above = up ? "#{maker(up, f)}(o)" : closed?(k) && !CoreMethods::OBJECT.include?(f.to_s) ? "nil" : oom("Method#super_method of a method of a builtin class")
        "def #{m}(o); #{bound("o", f, k, d, above) { |as, b| alone ? "o.#{f}(#{as_list(as, b)})" : "#{k}.instance_method(#{PREFIX}own = :#{f}).bind_call(#{as_list("o", as, b)})" }}; end;"
      end
    end

    def class_function(k, f)
      up = ancestors(k).find { |c| @classes[c][2].key?(f) } or return
      made([:function, k, f], k) { |m| "def #{m}(); #{bound(class?(k) ? k : oom("Method#receiver of a module"), f, oom("Method#owner of a class method"), @classes[up][2][f], oom("Method#super_method of a class method")) { |as, b| "#{k}.#{f}(#{as_list(as, b)})" }}; end;" }.then { "#{_1}()" }
    end

    def unbound(n, f)
      r = n.receiver
      return unless r.is_a?(Prism::ConstantReadNode)
      # `o.f` と書くので、このファイルが同じ名前のメソッドを定義していれば、そちらへ届きうる
      return if CORE_NAMES.include?(r.name) && !@classes.key?(r.name) && @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == f }
      return "#{builtin(f)}(nil).unbind_from(->(o) { o.is_a?(#{r.name}) ? #{builtin(f)}(o) : raise(TypeError, \"bind argument must be an instance of #{r.name}\") })" if CORE_NAMES.include?(r.name) && !@classes.key?(r.name)

      k = @classes[r.name] && ancestors(r.name).find { |c| @classes[c][1].key?(f) } or return
      "#{maker(k, f)}(nil).unbind"
    end

    # def d を呼ぶ Method の値。block は、引数の文面と、渡すブロックの文面から、呼び出しの文面を作る
    def bound(recv, f, owner, d, up = "nil", &call)
      ps = d.parameters unless d == :reader
      return oom("Method of a method with keyword arguments") if ps && (ps.keywords.any? || ps.keyword_rest || ps.posts.any? || ps.requireds.any?(Prism::MultiTargetNode))

      min = ps ? ps.requireds.size : 0
      opt = ps ? ps.optionals.size : 0
      rest = ps && ps.rest
      body = ->(b) { arms(min, opt, rest, b, &call) }
      va = blocks? ? "->(a, b) { b ? #{body["&b"]} : #{body[""]} }" : "->(a) { #{body[""]} }"
      args = Array.new(min) { "x#{_1}" }.join(", ")
      # `to_proc` した値にブロックを渡して呼ぶと、渡らない
      fixed = opt.zero? && !rest && !blocks? ? "->(#{args}) { #{call.call(args, "")} }" : "nil"
      bind = owner.is_a?(Symbol) ? "->(x) { x.is_a?(#{owner}) ? #{@made[[owner, f]][0]}(x) : raise(TypeError, \"bind argument must be an instance of #{owner}\") }" : nil
      value(recv, f, owner, opt.zero? && !rest ? min : -min - 1, list(ps), va, fixed, up, bind)
    end

    def as_list(*parts) = parts.reject(&:empty?).join(", ")

    def arms(min, opt, rest, b)
      return yield("*a", b) if rest

      cases = (min..min + opt).map { |n| "a.size == #{n} ? #{yield(Array.new(n) { |i| "a[#{i}]" }.join(", "), b)} : " }.join
      "(#{cases}raise(ArgumentError, \"wrong number of arguments (given \#{a.size}, expected #{opt.zero? ? min : "#{min}..#{min + opt}"})\"))"
    end

    def list(ps)
      return "[]" if ps.nil?

      out = ps.requireds.map { "[:req, :#{_1.name}]" } + ps.optionals.map { "[:opt, :#{_1.name}]" }
      out << "[:rest, :#{ps.rest.name || "*"}]" if ps.rest.is_a?(Prism::RestParameterNode)
      out << "[:block, :#{ps.block.name || "&"}]" if ps.block.is_a?(Prism::BlockParameterNode)
      "[#{out.join(", ")}]"
    end

    def value(recv, f, owner, arity, params, body, fixed, up, bind)
      # このファイルが問わない事実は置かない
      facts = { "receiver" => recv == "nil" ? oom("Method#receiver of main") : recv, "owner" => owner, "arity" => arity, "parameters" => params, "super_method" => up || "nil",
                "unbind" => bind || oom("Method#unbind of this method") }
      facts = facts.map { |m, v| used?(m) ? "->() { #{v} }" : "nil" }
      "#{BOUND}.new(:#{f}, #{body}, #{fixed}, #{facts.join(", ")})"
    end

    # このファイルに名前 m が出てくるか。`instance_method`・`super_method` は中で unbind を使う
    def used?(m) = (m == "unbind" && (used?("instance_method") || used?("super_method"))) || code.match?(/(?<!\w)#{Regexp.escape(m)}(?!\w)/n)

    # Method の値をブロックつきで呼ぶところがあるか
    def blocks?
      return @blocks unless @blocks.nil?

      @blocks = @nodes.any? { |n| n.is_a?(Prism::CallNode) && %i[call bind_call [] === yield].include?(n.name) && n.block }
    end

    # ds がブロックに渡す値の数（1 か 2。決まらなければ 0）
    def yielded(ds)
      return 0 if ds.any? { |d| d.parameters&.block }

      ys = ds.flat_map { |d| descendants(d).grep(Prism::YieldNode) }.map { |y| (y.arguments&.arguments || []).then { |as| as.any?(Prism::SplatNode) ? 0 : as.size } }.uniq
      ys.size == 1 && ys[0] <= 2 ? ys[0] : 0
    end

    # Method の値でありうる受け手か
    def value?(r) = !(r.is_a?(Prism::SelfNode) || r.is_a?(Prism::ConstantReadNode) || r.class.name.match?(/String|Array|Hash|Global|MatchLast/))

    # `m[x]`・`m.class`・`m.to_proc`・`&m` は、Method の値かを実行時に見る
    def guard(n)
      return hand(n, enclosing(n, Prism::DefNode)&.name) if n.is_a?(Prism::SuperNode)
      return unless n.is_a?(Prism::CallNode)

      r = n.receiver
      if n.name == :class && r && n.arguments.nil? && !n.safe_navigation? && !r.is_a?(Prism::SelfNode) && !r.class.name.match?(/GlobalVariable|String|Integer|Array|Hash|Symbol|Float/) && !heredocs_in?(n)
        @edits[n] = -> { "#{PREFIX}class_of(#{text(r)})" }
      elsif n.name == :=== && n.block.nil? && !n.safe_navigation? && value?(r) && !r.nil? && !heredocs_in?(n) && (as = n.arguments&.arguments || []).size == 1 && !as[0].is_a?(Prism::SplatNode)
        @edits[n] = -> { "#{PREFIX}eqq_of(#{text(r)}, #{text(as[0])})" }
      elsif n.name == :to_proc && n.arguments.nil? && !n.safe_navigation? && value?(r) && !r.nil?
        @edits[n] = -> { "#{PREFIX}as_proc(#{text(r)}, 3)" }
      elsif n.name == :[] && n.opening_loc && n.block.nil? && !n.safe_navigation? && value?(r) && !heredocs_in?(n) && n.arguments&.arguments&.any?(Prism::SplatNode)
        t = temp
        @edits[n] = -> { "(#{t} = (#{text(r)}); #{t}.is_a?(#{BOUND}) ? #{t}.call(#{text(n.arguments)}) : #{t}[#{text(n.arguments)}])" }
      elsif n.name == :[] && n.opening_loc && n.block.nil? && (as = n.arguments&.arguments || []).size.between?(1, 2) && !n.safe_navigation? && value?(r) && !heredocs_in?(n) && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
        @edits[n] = -> { "#{PREFIX}at#{as.size}_of(#{[r, *as].map { text(_1) }.join(", ")})" }
      elsif %i[[] ===].include?(n.name) && n.call_operator_loc && n.block.is_a?(Prism::BlockNode) && value?(r) && !r.nil? && !heredocs_in?(n) && @nodes.none? { |d| d.is_a?(Prism::DefNode) && d.name == n.name }
        # ブロックを受け取る `[]`・`===` は、Proc と Method のものだけ
        @edits[n] = -> { "#{text(r)}#{n.call_operator}call#{"(#{text(n.arguments)})" if n.arguments} #{text(n.block)}" }
      else
        hand(n, n.name)
      end
    end

    # 名前 name のメソッドの呼び出し n に渡す `&m`
    def hand(n, name)
      e = n.block
      return unless e.is_a?(Prism::BlockArgumentNode) && e.expression && !e.expression.is_a?(Prism::SymbolNode) && !e.expression.is_a?(Prism::LambdaNode)

      x = e.expression
      return if x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[proc lambda].include?(x.name)

      ds = @nodes.select { |d| d.is_a?(Prism::DefNode) && d.name == name }
      way = ds.any? ? yielded(ds) : BlockPass::ONE.include?(name) ? 1 : BlockPass::TWO.include?(name) ? 2 : 0
      @edits[e] = -> { "&#{PREFIX}as_proc(#{text(x)}, #{way})" }
    end

    # 値のクラスと、値かを見て呼ぶ関数。後の書き換えは文面の `arity` などの名前を見て諦めるので、このファイルが使う名前だけを定義する
    def prelude
      b = blocks? ? ", &b" : ""
      pass = blocks? ? "a, b" : "a"
      nob = blocks? ? ", nil" : ""
      refuse = ->(names, of) { names.to_h { |m| [m, "def #{m}(*a); #{oom("#{of}##{m}")}; end;"] } }
      facts = { "owner" => "@o", "arity" => "@i", "parameters" => "@s" }.to_h { |m, v| [m, "def #{m}; #{v}.call; end;"] }
      both = refuse.(%w[source_location frozen? box], "Method").merge(facts, "original_name" => "def original_name; @name; end;")
      bound = both.merge(refuse.(%w[bind bind_call], "Method"), "receiver" => "def receiver; @r.call; end;", "super_method" => "def super_method; @u.call; end;",
                         "curry" => "def curry; as_lambda.curry; end;", "unbind" => "def unbind; unbind_from(@b.call); end;")
      unbound = both.merge("super_method" => "def super_method; m = @u.call; m.nil? ? nil : m.unbind; end;", "unbind" => "", "bind" => "def bind(o); @b.call(o); end;",
                           "bind_call" => "def bind_call(o, *a#{b}); @b.call(o).call(*a#{b}); end;")
      used = ->(defs) { defs.select { |m, _| used?(m) }.values.join(" ") }
      # `==`・`hash` は、オブジェクトをヒープに置くプログラムでだけ値を持つ。ほかでは意味論がもともと対象外で止まる
      always = "def inspect; #{oom("Method#inspect")}; end;"
      always += " def ==(x); #{oom("Method#==")}; end; def hash; #{oom("Method#hash")}; end; def eql?(x); #{oom("Method#eql?")}; end;" if code.match?(HEAP)
      "class #{BOUND}; attr_reader :name; def initialize(n, f, l, r, o, i, s, u, b); @name = n; @f = f; @l = l; @r = r; @o = o; @i = i; @s = s; @u = u; @b = b; end; " \
        "def call(*a#{b}); @f.call(#{pass}); end; def as_lambda; @l || #{oom("Method#to_proc with optional arguments")}; end; " \
        "def run1(x); @f.call([x]#{nob}); end; def run2(x, y); @f.call([x, y]#{nob}); end; " \
        "def unbind_from(b); #{UNBOUND}.new(@name, @o, @i, @s, @u, b); end; #{used[bound]} #{always} end; " \
        "class #{UNBOUND}; attr_reader :name; def initialize(n, o, i, s, u, b); @name = n; @o = o; @i = i; @s = s; @u = u; @b = b; end; #{used[unbound]} #{always} end; " \
        "def #{PREFIX}class_of(x); x.is_a?(#{BOUND}) ? Method : x.is_a?(#{UNBOUND}) ? #{oom("UnboundMethod#class")} : x.class; end; " \
        "def #{PREFIX}eqq_of(m, x); m.is_a?(#{BOUND}) ? m.run1(x) : m === x; end; def #{PREFIX}no_method(o); #{oom("Object#method of a method outside the semantics")}; end; def #{PREFIX}at1_of(m, i); m.is_a?(#{BOUND}) ? m.run1(i) : m[i]; end; def #{PREFIX}at2_of(m, i, j); m.is_a?(#{BOUND}) ? m.run2(i, j) : m[i, j]; end; " \
        "def #{PREFIX}as_proc(m, n); return n == 3 ? m.to_proc : m unless m.is_a?(#{BOUND}); return ->(x) { m.run1(x) } if n == 1; return ->(x, y) { m.run2(x, y) } if n == 2; m.as_lambda; end;"
    end
  end
end
