# frozen_string_literal: true

require "prism"
require_relative "repeated_procs"
require_relative "world_outside"

# クラスの仕組みを意味論の中の表（lean/SpinelSem/Eval.lean の「クラスの表」）で動かすための読み方（試作。
# docs/decisions/2027-01-01-class-world.md）。
#
# ふつうの読み方（ast.rb と source_rewrite*.rb）は、メソッドの行き先を読むときに決める。ここでは、メソッドの呼び出し・定義・定数の参照を、どれも
# `%world(操作, ...)` という1つの形にし、行き先は動かしたときに表を引いて決める。名前や継承の解析はしない。
module WorldReader
  class Unsupported < StandardError; end

  # `%w:`・`%s:` は表の中の名前に使う。元の文面にあると、表示から外すときに区別できない
  RESERVED = /%[ws]:|__wb\d/
  MUTATORS = %i[<< concat insert replace []= force_encoding frozen? freeze equal? object_id __id__ clear upcase! downcase! capitalize!
                swapcase! gsub! sub! strip! lstrip! rstrip! chomp! chop! squeeze! tr! delete! slice! reverse! succ! next! setbyte unicode_normalize!
                encode! prepend tr_s! delete_prefix! delete_suffix! dup clone instance_variable_set append_as_bytes +@ singleton_class extend
                define_singleton_method].freeze
  ZEROARGS = { t: "nil" }.freeze

  # 読んだ結果: 意味論の AST（文の並び）。`mutable` なら、文字列リテラルを書き換えられる String にする。
  # `file` は起動するときのファイルの名前（`__FILE__` と `$0`）。なければ、それを使うプログラムは読まない
  def self.program(src, mutable: nil, file: nil)
    raise Unsupported, "a source that is not valid UTF-8" unless src.encoding == Encoding::UTF_8 && src.valid_encoding?
    raise Unsupported, "a reserved name in the text" if src.match?(RESERVED)
    raise Unsupported, "a name of the prelude in the text" if src.include?("__w_")
    lead = []
    at = nil
    lead << "enumerable" if src.match?(/\b(Enumerable|Struct|Data)\b/)
    lead << "struct" if src.match?(/\bStruct\b/)
    lead << "data" if src.match?(/\bData\b/)
    lead << "forwardable" if src.match?(/\bForwardable\b/)
    lead << "errors" if ERRORS.any? { |n, _| src.match?(/\b#{n}\b/) } || src.match?(/\bRegexp\b/)
    outside = WorldOutside.new(src)
    lead |= outside.preludes
    unless lead.empty?
      pre = lead.map { |n| prelude(n, src) }.join
      magic = src[/\A(?:#.*\n)*/].lines.grep(/frozen_string_literal/).join
      at = magic.lines.length + 1
      src = magic + pre.lines.map(&:chomp).reject { |l| l.strip.empty? || l.strip.start_with?("#") }.join(";") + ";\n" + src.sub(/^__END__$.*/m, "")
    end
    result = Prism.parse(src)
    raise Unsupported, "a syntax error" unless result.success?
    # Prism は受け付けるが、CRuby がコンパイルのときに断る形（ブロックの中の `retry` など）。動かさずに確かめる
    begin
      RubyVM::InstructionSequence.compile(src)
    rescue SyntaxError
      raise Unsupported, "a syntax error"
    end
    Reader.new(result, mutable, at, file, lead, outside).program
  end

  # 意味論の例外の表にないクラス。中身のないクラスとして作る（終わりかたが違う SystemExit・SignalException は入れない）
  ERRORS = { "RegexpError" => "StandardError", "FiberError" => "StandardError", "ScriptError" => "Exception", "NotImplementedError" => "ScriptError",
             "LoadError" => "ScriptError", "SyntaxError" => "ScriptError", "SecurityError" => "Exception", "NoMemoryError" => "Exception",
             "SystemStackError" => "Exception" }.freeze

  # 先頭に足す定義の文面
  def self.prelude(name, src)
    if name == "errors"
      used = ERRORS.keys.select { |n| src.match?(/\b#{n}\b/) || (n == "RegexpError" && src.match?(/\bRegexp\b/)) }
      used |= used.map { |n| ERRORS[n] } & ERRORS.keys
      return ERRORS.select { |n, _| used.include?(n) }.map { |n, up| "class #{n} < #{up}; #{"attr_reader :path; " if %w[LoadError SyntaxError].include?(n)}end\n" }.join
    end
    if name == "ruby"
      return WorldOutside::RUBY.each_with_index.select { |n, _| src.match?(/\b#{n}\b/) }.map { |n, i|
        v = "(__w_ruby[#{i}] || __w_stop(\"#{n} without the name of the Ruby\"))"
        "#{n} = #{n == :RUBY_PATCHLEVEL ? "#{v}.to_i" : "\"\#{#{v}}\".freeze"}\n"
      }.join
    end
    text = File.read(File.join(__dir__, "world_prelude", "#{name}.rb"))
    return text unless name == "env"

    # いまの読み方が使う ENV のクラスの中身を、ENV の特異メソッドにする
    library = File.read(File.join(__dir__, "library_sources", "env.rb"))
    library.lines.grep_v(/__sr_library/).join.sub("class Env__sr\n", "ENV = Object.new\nclass << ENV\n").gsub("__sr_out_of_model", "__w_stop").gsub("__sr_", "__w_").gsub('+"#{', '"#{') + text
  end

  class Reader
    Scope = Struct.new(:kind, :names, :captures, :params, :blockish)

    def initialize(result, mutable, lead, file, preludes, outside)
      @file = file
      @root = result.value
      @repeated = RepeatedProcs.find(@root).names
      @lead_line = lead
      frozen = result.magic_comments.any? { |c| c.key.tr("-", "_").downcase == "frozen_string_literal" && c.value == "true" }
      calls = []
      walk(@root) do |n|
        next if n.location.start_line == lead
        calls << n.name if n.is_a?(Prism::CallNode)
        @argv = true if (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && n.name == :ARGV
      end
      @defs = defined_names
      if @defs.intersect?(%i[block_given? lambda proc __method__ require eval binding])
        raise Unsupported, "a method of the file named like one the reader handles"
      end
      if lead && @defs.intersect?(%i[public_send is_a? equal? nil?])
        raise Unsupported, "a method named like one the prelude calls on any value"
      end
      walk(@root) do |n|
        next unless n.is_a?(Prism::ParametersNode)
        ns = (n.requireds + n.optionals + [n.rest] + n.posts + n.keywords + [n.keyword_rest, n.block]).filter_map { |x| x.name if x.respond_to?(:name) }
        raise Unsupported, "two parameters of the same name" if ns.uniq.size < ns.size && ns.tally.any? { |x, k| k > 1 && n.requireds.count { |r| r.respond_to?(:name) && r.name == x } < k }
      end
      if lead && redefines_core?
        raise Unsupported, "a method of a built-in class that the prelude calls"
      end
      if preludes.intersect?(%w[struct data]) && members.intersect?(RESERVED_MEMBERS)
        raise Unsupported, "a member named like a method the prelude uses"
      end
      @string_sub = false
      walk(@root) { |n| @string_sub = true if n.is_a?(Prism::ClassNode) && n.superclass&.slice&.delete_prefix("::") == "String" }
      # 印が false のときだけ、リテラルは初めから書き換えられる（印がなければ、`+s` は写しを返す）
      if calls.include?(:+@) && result.magic_comments.any? { |c| c.key.tr("-", "_").downcase == "frozen_string_literal" && c.value == "false" }
        raise Unsupported, "+@ beside frozen_string_literal: false"
      end
      @outside = outside
      @env = outside.env
      @ruby = outside.ruby
      outside_constants(calls)
      @mutable = mutable.nil? ? (!frozen && calls.intersect?(MUTATORS)) : (mutable && !frozen)
      @calls = calls
      @parameters = @root.slice.include?("parameters")
      @core_changed = core_changed?
      # 照合の結果（`$~` など）は、最後に調べた要素で決まる
      @match_read = @root.slice.match?(/\$[~&`'+1-9]|last_match/)
      @lead = lead
      @err = nil
      @bodies = []
      @scopes = []
      @tmp = 0
      @errs = []
      @dropped = {}.compare_by_identity
    end

    # 起動するときに外から渡す値の定数を、ファイルが作り直していないか
    def outside_constants(calls)
      names = [(:ENV if @env), *(WorldOutside::RUBY if @ruby)].compact
      raise Unsupported, "a constant from outside that the file may assign" if names.any? && (names.any? { |n| shadowed?(n) } || calls.include?(:remove_const))
    end

    # `RUBY_ENGINE` の値。渡されていなければ止める
    def ruby_value(name)
      t = tmp
      ite(w("isnil", assign(t, raw({ t: "const", name: "$%ruby" }, "[]", int(WorldOutside::RUBY.index(name))))), w("oom", str("#{name} without the name of the Ruby")), var(t))
    end

    # 名前を文字列で書いた ENV の読み書き（WorldOutside の simple）
    def env_call(n)
      key, v = n.arguments.arguments
      env = { t: "const", name: "ENV" }
      k = str(key.unescaped)
      case n.name
      when :[] then raw(env, "[]", k)
      when :[]= then seq(raw(env, "[]=", k, str(v.unescaped)), expr(v))
      when :delete then raw(env, "delete", k)
      when :fetch
        t = tmp
        seq(assign(t, expr(v)), ite(raw(env, "key?", k), raw(env, "[]", k), var(t)))
      else raw(env, "key?", k)
      end
    end

    def walk(n, &f)
      f.(n)
      n.compact_child_nodes.each { |c| walk(c, &f) }
    end

    def members
      names = []
      walk(@root) { |n| (n.arguments&.arguments || []).each { |a| walk(a) { |x| names << x.unescaped.to_sym if x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode) } } if n.is_a?(Prism::CallNode) && n.location.start_line != @lead_line && %i[new define].include?(n.name) && n.receiver&.slice&.match?(/Struct|Data/) }
      names
    end

    # ファイルが作るメソッドの名前（`def`・`define_method`・alias・attr_*・`Struct.new` のメンバー）
    def defined_names
      names = []
      walk(@root) do |n|
        next if n.location.start_line == @lead_line
        case n
        when Prism::DefNode then names << n.name
        when Prism::AliasMethodNode then names << n.new_name.unescaped.to_sym if n.new_name.is_a?(Prism::SymbolNode)
        when Prism::CallNode
          next unless %i[define_method define_singleton_method alias_method attr_reader attr_accessor attr new define].include?(n.name)
          (n.arguments&.arguments || []).each { |a| names << a.unescaped.to_sym if (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped.valid_encoding? }
        end
      end
      names.uniq
    end

    # 前置きが配列・数・文字列などの値で呼ぶメソッドを、ファイルが定義し直していないか。CRuby の中の処理は、定義し直しても変わらない。
    # 前置きが作るクラスは、ファイルが足したメソッドを使ってよい
    PRELUDE_CLASSES = %w[Struct Data Enumerable Forwardable].freeze
    CHANGERS = %i[class_eval class_exec module_eval module_exec instance_eval instance_exec define_method define_singleton_method alias_method remove_method
                  undef_method attr attr_reader attr_writer attr_accessor include prepend extend send __send__ public_send].freeze

    def prelude_calls
      names = []
      walk(@root) do |n|
        next if n.location.start_line != @lead_line
        names << n.name if n.is_a?(Prism::CallNode)
        names << n.binary_operator if n.respond_to?(:binary_operator)
      end
      names.uniq
    end

    # 定数の指すクラス: 組み込みのもの（:core）、Object にメソッドを足すもの（:object）、自作のもの（:user）
    def place_of(node)
      name = node.slice.delete_prefix("::")
      return :object if %w[Object Kernel BasicObject].include?(name)
      return :user if PRELUDE_CLASSES.include?(name)
      @aliased ||= [].tap { |ns| walk(@root) { |n| ns << n.name.to_s if n.is_a?(Prism::ConstantWriteNode) && !n.value.is_a?(Prism::CallNode) } }
      name.match?(/\A[A-Z]\w*\z/) && Object.const_defined?(name) && CORE.key?(name.to_sym) || @aliased.include?(name.split("::").last) ? :core : :user
    end

    def redefines_core?
      used = prelude_calls
      kernel = used.select { |n| Object.method_defined?(n) || Object.private_method_defined?(n) }
      hit = ->(place, names) { names.intersect?(place == :core ? used : place == :object ? kernel : []) }
      visit = lambda do |n, place|
        next false if n.location.start_line == @lead_line && !n.equal?(@root) && !n.equal?(@root.statements)
        inner = place
        case n
        when Prism::ClassNode, Prism::ModuleNode then inner = place_of(n.constant_path)
        when Prism::SingletonClassNode
          inner = n.expression.is_a?(Prism::SelfNode) ? place : constant?(n.expression) && place_of(n.expression) != :user ? :core : :user
        when Prism::DefNode
          at = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) ? place : constant?(n.receiver) && place_of(n.receiver) != :user ? :core : :user
          next true if hit.(at, [n.name])
        when Prism::AliasMethodNode then next true if hit.(place, [n.new_name.slice.delete_prefix(":").to_sym])
        when Prism::UndefNode then next true if hit.(place, n.names.map { |y| y.slice.delete_prefix(":").to_sym })
        when Prism::CallNode
          at = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) ? place : constant?(n.receiver) ? place_of(n.receiver) : :user
          if CHANGERS.include?(n.name) && at != :user
            syms = (n.arguments&.arguments || []).grep(Prism::SymbolNode).map { |y| y.unescaped.to_sym }
            # 名前が書いていなければ、ファイルの中のどのメソッドも入りうる
            syms = @defs if syms.empty? || %i[include prepend extend send __send__ public_send].include?(n.name)
            next true if hit.(n.name == :include || n.name == :extend ? :object : at, syms)
          end
          # `Struct.new(:a) do … end` などの中の `def` は、できたクラスのメソッドになる
          inner = n.name.end_with?("_eval", "_exec") ? at : :user if n.receiver && n.block && (%i[new define].include?(n.name) || n.name.end_with?("_eval", "_exec"))
        end
        n.compact_child_nodes.any? { |c| visit.(c, inner) }
      end
      visit.(@root, :object)
    end

    def constant?(n) = n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)

    def program
      body = scoped(:top, @root.locals) do
        lead, rest = (@root.statements&.body || []).partition { |n| n.location.start_line == @lead }
        es = lead.map { |n| expr(n) }
        es << w("seal", int(@bodies.length)) if @lead
        drop(rest)
        main = rest.map { |n| expr(n) }
        main = [watched(seq(*main))] if @defs.intersect?(%i[message detailed_message full_message]) || (@defs.include?(:to_s) && @root.slice.match?(/Error|Exception/))
        seq(*es, *main)
      end
      start = []
      # 外から渡す値は、SpinelAst.with_input と ProgramInput.ruby_json が最初の式の中で替える
      start << { t: "const_set", name: "ENV", value: { t: "hash", elems: [nil_] } } if @env
      start << { t: "const_set", name: "$%ruby", value: { t: "array", elems: [] } } if @ruby
      # クラスの表はヒープの 0 番地に置くので、表を作るほうが先
      start = [seq(assign("self", w("init")), *start)] + %w[%cref %me %kw %blk].map { |x| assign(x, nil_) }
      start << w("cset", object_class, sym("ARGV"), arr([])) if @argv
      start << { t: "const_set", name: "$%catch", value: arr([]) } if @root.slice.match?(/\b(?:catch|throw)\b/)
      @bodies + (start + (body[:t] == "seq" ? flat(body) : [body])).map { |e| { t: "expr", e: e } }
    end

    # 受け止められずに終わる例外は、終わる前に `message` を呼ぶ
    def watched(body)
      x = tmp
      { t: "rescue_ex", body: body, arms: [{ classes: ["Exception"], var: { t: "var", name: x } }], handlers: [seq(w("uncaught", var(x)), { t: "raise_v", value: var(x) })] }
    end

    def flat(e) = e[:t] == "seq" ? flat(e[:first]) + flat(e[:second]) : [e]

    # --- 式を作る補助 ---
    def nil_ = { t: "nil" }

    # 値を使わない文
    def drop(ns) = ns.each { |n| @dropped[n] = true }

    def started = str(@file || no("the name or a line of a file that is not given"))

    # `name` が、組み込みのものではないかもしれないか（ほかのモジュールの中の同じ名前の定義、代入、`const_set`）
    def shadowed?(name, const = nil)
      @shadows ||= {}
      @shadows[[name, const]] ||= [shadow(@root, [name, const].compact, false)]
      @shadows[[name, const]][0]
    end

    def shadow(n, names, inside)
      return false if n.location.start_line == @lead_line
      hit = case n
            when Prism::ClassNode, Prism::ModuleNode
              c = n.constant_path
              names.include?(c.name) && (inside || c.is_a?(Prism::ConstantPathNode))
            when Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode, Prism::ConstantPathTargetNode
              names.include?(n.name)
            when Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode
              names.include?(n.target.name)
            when Prism::CallNode then n.name == :const_set
            else false
            end
      inside ||= n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) || n.is_a?(Prism::SingletonClassNode)
      hit || n.compact_child_nodes.any? { |c| shadow(c, names, inside) }
    end
    def int(n) = { t: "int", v: n.to_s }
    def str(s) = { t: "str", v: s }
    def sym(s) = { t: "sym", v: s.to_s }
    def bool(b) = { t: b ? "true" : "false" }
    def var(x) = { t: "var", name: x }
    def cvar(x) = { t: "cvar", name: x }
    def assign(x, e) = { t: "assign", name: x, value: e }
    def cassign(x, e) = { t: "cassign", name: x, value: e }
    def ite(c, a, b) = { t: "if", cond: c, then: a, else: b }
    def not_(e) = { t: "not", arg: e }
    def binop(op, a, b) = { t: "binop", op: op, lhs: a, rhs: b }
    def arr(es) = { t: "array", elems: es }
    def w(op, *args) = { t: "call", name: "%world", args: [sym(op), *args] }
    def raw(recv, name, *args) = { t: "send", recv: recv, name: name, args: args }
    def send_(recv, name, *args, flag: bool(false)) = w("send", recv, sym(name), flag, nil_, nil_, *args)
    def seq(*es) = es.reverse.inject { |acc, e| { t: "seq", first: e, second: acc } } || nil_

    def tmp
      @tmp += 1
      "%t#{@tmp}"
    end

    def no(what) = raise(Unsupported, what)

    def text(s)
      no("a string that is not UTF-8") unless s.encoding == Encoding::UTF_8 || s.ascii_only?
      s = s.dup.force_encoding("UTF-8")
      no("a string that is not valid UTF-8") unless s.valid_encoding?
      no("a reserved name in a string") if s.match?(RESERVED)
      s
    end

    def fresh(e) = @mutable ? raw(e, "%str_new") : e

    # --- 変数の範囲 ---
    def scoped(kind, names, params: nil)
      @scopes.push(Scope.new(kind, names, {}, params, nil))
      yield
    ensure
      @scopes.pop
    end

    # 隠した変数（`%cref` など）を読む。ブロックの中なら、メソッドの本体までとらえる
    def hidden(name)
      @scopes.reverse_each do |s|
        break unless s.kind == :block
        s.captures[name] = true
        # ブロックが受けたキーワードとブロックは、そのブロックのもの
        break if name.start_with?("%p")
      end
      cvar(name)
    end

    def local(name, depth)
      name = name.to_s
      @scopes.last(depth).each { |s| s.captures[name] = true } if depth.positive?
      name
    end

    def body_of(node)
      return nil_ if node.nil?
      return expr(node) unless node.is_a?(Prism::StatementsNode)
      drop(node.body[0...-1])
      seq(*node.body.map { |n| expr(n) })
    end

    def bodyname
      @bodies.length.then { |n| "__wb#{n}" }.tap { @bodies << nil }
    end

    HIDDEN = %w[self %cref %me %kw %blk].freeze

    # メソッドの本体を、トップレベルのメソッド `%bN` にする。戻り値は名前と仮引数の形
    def method_body(kind, locals, params, body)
      name = bodyname
      i = name[4..].to_i
      spec, ps, pre = nil
      code = scoped(kind, locals, params: params) do
        spec, ps, pre = parameters(params, false)
        seq(*pre, body_of(body))
      end
      @bodies[i] = { t: "def", name: name, params: HIDDEN + ps, body: code }
      [name, spec]
    end

    # 仮引数の並び。戻り値は、形の文字列・受け取る変数・本体の先頭で動かす式
    def parameters(params, block)
      return ["0|0|0|0|0|||0#{"|" if @parameters}", [], []] if params.nil?
      names = []
      pre = []
      take = lambda do |p|
        case p
        when Prism::RequiredParameterNode
          no("a repeated parameter name beside parameters") if names.include?(p.name.to_s) && @parameters
          names << (names.include?(p.name.to_s) ? tmp : p.name.to_s)
        when Prism::MultiTargetNode
          t = tmp
          names << t
          pre << [:multi, p, t]
        else no("a parameter #{p.class.name}")
        end
      end
      no("a trailing comma in the parameters of a lambda") if block == :lambda && params.rest.is_a?(Prism::ImplicitRestNode)
      params.requireds.each(&take)
      params.optionals.each { |p| names << p.name.to_s; pre << [:opt, p] }
      rest = params.rest
      if rest
        names << (rest.is_a?(Prism::ImplicitRestNode) || rest.name.nil? ? "%rest" : rest.name.to_s)
      end
      params.posts.each(&take)
      kreq = params.keywords.grep(Prism::RequiredKeywordParameterNode).map { |k| k.name.to_s }
      kopt = params.keywords.grep(Prism::OptionalKeywordParameterNode).map { |k| k.name.to_s }
      krest = params.keyword_rest
      no("**nil or ...") if krest && !krest.is_a?(Prism::KeywordRestParameterNode)
      kws = !params.keywords.empty? || krest
      spec = [params.requireds.length, params.optionals.length, rest ? 1 : 0, params.posts.length, kws ? 1 : 0,
              kreq.join(","), kopt.join(","), krest ? 1 : 0, *(shown_parameters(params) if @parameters)].join("|")
      # 分解する引数の中の変数は、ほかの引数の既定値を評価した後に入る
      steps = pre.filter_map do |kind, p, _t|
        x = p.name.to_s if kind == :opt
        ite(w("unset", cvar(x)), cassign(x, expr(p.value)), nil_) if x
      end
      kwv = block ? "%pkw" : "%kw"
      steps.unshift(w("kwcheck", str(spec), hidden(kwv))) if block && kws
      params.keywords.each do |k|
        x = k.name.to_s
        steps << cassign(x, w("kwget", hidden(kwv), sym(x)))
        steps << ite(w("unset", cvar(x)), cassign(x, expr(k.value)), nil_) if k.is_a?(Prism::OptionalKeywordParameterNode)
      end
      steps.concat(pre.flat_map { |kind, p, t| kind == :multi ? destructure(p, var(t)) : [] })
      steps << cassign((krest.name || "%krest").to_s, w("kwrest", hidden(kwv), str((kreq + kopt).join(",")))) if krest
      steps << cassign(params.block.name.to_s, hidden(block ? "%pblk" : "%blk")) if params.block&.name
      # 読み終えたら空に戻す（中に書いたブロックが、外のブロックのものを引き継がないように）
      steps << cassign("%pkw", nil_) if block && kws
      steps << cassign("%pblk", nil_) if block && params.block&.name
      [spec, names, steps]
    end

    # `Method#parameters` が返す、仮引数の種類と名前
    def shown_parameters(params)
      req = ->(p) { p.is_a?(Prism::RequiredParameterNode) ? "req:#{p.name}" : "req" }
      xs = params.requireds.map(&req) + params.optionals.map { |p| "opt:#{p.name}" }
      xs << "rest:#{params.rest.name || "*"}" if params.rest.is_a?(Prism::RestParameterNode)
      xs.concat(params.posts.map(&req))
      # 必須のキーワードが先に並ぶ
      req_keys, opt_keys = params.keywords.partition { |k| k.is_a?(Prism::RequiredKeywordParameterNode) }
      xs.concat(req_keys.map { |k| "keyreq:#{k.name}" } + opt_keys.map { |k| "key:#{k.name}" })
      xs << "keyrest:#{params.keyword_rest.name || "**"}" if params.keyword_rest.is_a?(Prism::KeywordRestParameterNode)
      xs << "block:#{params.block.name || "&"}" if params.block
      xs.join(",")
    end

    # --- 代入の左辺 ---
    def write(target, value)
      case target
      when Prism::LocalVariableTargetNode, Prism::LocalVariableWriteNode then cassign(local(target.name, target.depth), value)
      when Prism::RequiredParameterNode then cassign(target.name.to_s, value)
      when Prism::InstanceVariableTargetNode then w("ivset", self_, sym(target.name), value)
      when Prism::ClassVariableTargetNode then w("cvset", cvclass, sym(target.name), value)
      when Prism::GlobalVariableTargetNode then gset(target.name, value)
      when Prism::ConstantTargetNode then w("cset", w("crefcls", hidden("%cref")), sym(target.name), value)
      when Prism::IndexTargetNode
        no("a block or splat in an index target") if target.block
        recv, as = @held&.[](target) || [expr(target.receiver), plain_args(target.arguments)]
        send_(recv, "[]=", *as, value, flag: flag(target.receiver))
      when Prism::CallTargetNode
        no("&. in an assignment target") if target.safe_navigation?
        send_(@held&.[](target)&.first || expr(target.receiver), target.name, value, flag: flag(target.receiver))
      when Prism::MultiTargetNode then seq(*destructure(target, value))
      when Prism::ImplicitRestNode then value
      else no("a target #{target.class.name}")
      end
    end

    # 多重代入の左辺のレシーバと添字は、右辺より先に、左から評価する
    def hold_targets(node, out)
      (node.lefts + [node.rest] + node.rights).each do |x|
        x = x.expression if x.is_a?(Prism::SplatNode)
        case x
        when Prism::MultiTargetNode then hold_targets(x, out)
        when Prism::CallTargetNode, Prism::IndexTargetNode
          r = tmp
          out << assign(r, expr(x.receiver))
          as = x.is_a?(Prism::IndexTargetNode) ? plain_args(x.arguments).map { |a| tmp.tap { |t| out << assign(t, a) } } : []
          (@held ||= {}.compare_by_identity)[x] = [var(r), as.map { |a| var(a) }]
        end
      end
    end

    def destructure(node, value)
      t = tmp
      rest = node.rest
      spec = "#{node.lefts.length}|0|#{rest ? 1 : 0}|#{node.rights.length}|0|||0"
      targets = node.lefts + (rest ? [rest] : []) + node.rights
      [assign(t, w("destr", value, str(spec)))] + targets.each_with_index.filter_map do |x, i|
        x = x.expression if x.is_a?(Prism::SplatNode)
        next if x.nil? || x.is_a?(Prism::ImplicitRestNode)
        write(x, raw(var(t), "[]", int(i)))
      end
    end

    def self_ = { t: "self" }
    def flag(recv) = bool(recv.nil? || recv.is_a?(Prism::SelfNode))

    BADGLOBALS = %w[$stdout $stderr $stdin $~ $! $@ $_ $0 $, $; $/ $\\ $& $` $' $+ $1 $PROGRAM_NAME $VERBOSE $DEBUG $-w $: $LOAD_PATH $" $* $$ $? $< $>].freeze
    def gset(name, v)
      no("the global #{name}") if BADGLOBALS.include?(name.to_s)
      w("gset", sym(name), v)
    end

    # --- 引数 ---
    def plain_args(node)
      as = node ? node.arguments : []
      no("a splat or keywords here") if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
      as.map { |a| expr(a) }
    end

    # 引数の並び。戻り値は [式の並びか、splat があれば配列の式, 配列か, キーワードの式]
    def arguments(node)
      as = node ? node.arguments.dup : []
      no("...") if as.any?(Prism::ForwardingArgumentsNode)
      if as.last.is_a?(Prism::KeywordHashNode) && (i = as.index { |a| a.is_a?(Prism::SplatNode) })
        # CRuby は、splat の後ろの引数が動かすコードを、並びに写す前に動かすことがある
        runs = false
        as[i + 1..-2].each { |a| walk(a) { |x| runs = true if x.is_a?(Prism::CallNode) } }
        no("a call after a splat and before keywords") if runs
      end
      kw = as.last.is_a?(Prism::KeywordHashNode) ? hash_(as.pop.elements) : nil_
      if as.any?(Prism::SplatNode)
        [splat(as), true, kw]
      else
        [as.map { |a| expr(a) }, false, kw]
      end
    end

    def splat(as)
      as.inject(arr([])) do |acc, a|
        if a.is_a?(Prism::SplatNode)
          w("cat", acc, a.expression ? expr(a.expression) : cvar("%rest"))
        else
          w("cat", acc, arr([expr(a)]))
        end
      end
    end

    def hash_(elements)
      if (names = elements.grep(Prism::AssocNode).map(&:key).grep(Prism::SymbolNode).map(&:unescaped)) && names.uniq != names
        no("a repeated key")
      end
      if @string_sub && elements.any? { |e| e.is_a?(Prism::AssocNode) && ![Prism::SymbolNode, Prism::StringNode, Prism::IntegerNode].include?(e.key.class) }
        no("a computed key beside a subclass of String")
      end
      if elements.none?(Prism::AssocSplatNode)
        return { t: "hash", elems: [nil_] + elements.flat_map { |e| [expr(e.key), assoc_value(e)] } }
      end
      elements.inject({ t: "hash", elems: [nil_] }) do |acc, e|
        x = if e.is_a?(Prism::AssocSplatNode)
              e.value ? expr(e.value) : cvar("%krest")
            else
              { t: "hash", elems: [nil_, expr(e.key), assoc_value(e)] }
            end
        w("kwcat", acc, x)
      end
    end

    def assoc_value(e) = expr(e.value.is_a?(Prism::ImplicitNode) ? e.value.value : e.value)

    # ブロック。戻り値は [渡し方, 式]（:lit は書いたブロック、:value は Proc か nil の値）
    def block_of(node, name = nil)
      if node.is_a?(Prism::BlockNode) && %i[define_method define_singleton_method].include?(name)
        return [:value, proc_(node, true)]
      end
      case node
      when nil then nil
      when Prism::BlockArgumentNode
        [:value, node.expression ? w("toproc", expr(node.expression)) : hidden("%blk")]
      else
        old, @eval_self = @eval_self, %i[instance_eval instance_exec].include?(name)
        begin [:lit, proc_(node, false)] ensure @eval_self = old end
      end
    end

    def proc_(node, lam)
      ps = pre = nil
      scope = nil
      body = scoped(:block, node.locals) do
        scope = @scopes.last
        ps, pre = block_params(node, lam)
        seq(*pre, body_of(node.body))
      end
      { t: "proc", lambda: lam, params: ps, captures: scope.captures.keys + [@repeated[node]].compact, body: body }
    end

    def block_params(node, lam)
      p = node.parameters
      case p
      when nil then [[], []]
      when Prism::NumberedParametersNode then [(1..p.maximum).map { |i| "_#{i}" }, []]
      when Prism::ItParametersNode then [["%it"], []]
      else
        ps = p.parameters
        return [[], []] if ps.nil?
        spec, names, steps = parameters(ps, lam ? :lambda : true)
        keyed = ps.keywords.any? || ps.keyword_rest.is_a?(Prism::KeywordRestParameterNode)
        simple = ps.optionals.empty? && ps.rest.nil? && !keyed
        return [names, steps] if simple
        t = tmp
        [["*%xs"], [assign(t, w("barrange", var("%xs"), str(spec), bool(lam), keyed ? hidden("%pkw") : nil_)),
                    *names.each_with_index.map { |x, i| assign(x, raw(var(t), "[]", int(i))) }, *steps]]
      end
    end

    # --- 呼び出し ---
    def call(recv, name, args, splatted, kw, blk, flag, op: "send", head: nil)
      blk[1][:args] << bool(true) if splatted && blk && blk[0] == :value && blk[1][:args]&.first == sym("toproc")
      xs = splatted ? args : nil
      no("...") if name.nil?
      if op == "super"
        list = splatted ? args : arr(args)
        base = [head[0], head[1], kw]
        return with_block(blk, ["super", *base], [list])
      end
      splatted ? with_block(blk, ["sendv", recv, sym(name), flag, kw], [xs]) : with_block(blk, ["send", recv, sym(name), flag, kw], args)
    end

    # `%world(op, ..., pv, 引数...)`。書いたブロックは、`break` を受け止める形（callProc）で渡す
    def with_block(blk, head, tail)
      kind, e = blk
      kw = head.last
      late = kw != nil_ || (kind == :value && e[:t] != "cvar")
      if late && !tail.empty? && tail != [arr([])]
        return w("late", sym(head[0]), *head[1..-2], *tail, kw, kind == :value ? e : nil_) unless kind == :lit
        return { t: "call_proc", name: "%world", args: [sym("late"), sym(head[0]), *head[1..-2], *tail, kw], block: e }
      end
      case kind
      when nil then w(head[0], *head[1..], nil_, *tail)
      when :value then w(head[0], *head[1..], e, *tail)
      else { t: "call_proc", name: "%world", args: [sym(head[0]), *head[1..], *tail], block: e }
      end
    end

    def in_block? = @scopes.last.kind == :block

    def definee
      return w("sclass", self_) if in_block? && @eval_self
      in_block? ? w("definee", self_, hidden("%cref")) : w("crefcls", hidden("%cref"))
    end

    # メソッドの本体の直下でない（クラスの本体・トップレベル・そこに書いたブロック）か
    def in_body? = @scopes.reverse_each.find { |s| s.kind != :block }.kind != :method

    # CRuby が内部のハッシュ表の順に並べる一覧（意味論の wTableLists と同じ）。意味論は、要素が2つ以上なら止める。並び順によらない
    # 呼び出しは、`send` でなく `sendany` にする
    TABLE_LISTS = %i[constants instance_methods public_instance_methods private_instance_methods protected_instance_methods singleton_methods
                     methods public_methods private_methods protected_methods].freeze
    # 並び順によらない使い方
    ANY_ORDER = %i[sort size length count include? member? empty? any? none? all? min max].freeze
    # 並び順を変えずに、並びを返すもの
    SAME_ORDER = %i[- & | + grep grep_v select filter reject map collect to_a uniq].freeze

    # 例外も出さず、外に何も残さない計算: 受け手の型、メソッド、引数の型の並び、答えの型。:any は型を問わない
    PURE = [[:sym, %i[to_s name], [], :str], [:sym, %i[to_sym upcase downcase capitalize], [], :sym], [:str, %i[to_s upcase downcase capitalize chomp], [], :str], [:str, %i[to_sym], [], :sym],
            [:sym, %i[inspect], [], :str], [:str, %i[inspect], [], :str], [:sym, %i[size length], [], :int], [:str, %i[size length], [], :int], [:sym, %i[empty?], [], :any], [:str, %i[empty?], [], :any],
            [:str, %i[+ delete_prefix delete_suffix], [:str], :str], [:sym, %i[start_with? end_with?], [:str], :any], [:str, %i[start_with? end_with?], [:str], :any],
            [:sym, %i[start_with? =~ match?], [:regexp], :any], [:str, %i[start_with? =~ match?], [:regexp], :any], [:int, %i[to_s inspect], [], :str],
            [:any, %i[! nil?], [], :any], [:any, %i[== !=], [:any], :any]].freeze
    PURE_NAMES = (PURE.flat_map { |x| x[1] } + ANY_ORDER + SAME_ORDER + %i[<=> === eql? hash]).uniq.freeze

    # 一覧の使い方を見分けるのに使う、Symbol・String・配列などのメソッドを、ファイルが変えうるか。組み込みのクラスの別名や、名前を計算する
    # 定義があるので、組み込みのクラスの名前がファイルのどこかに出るかで見る（`Object.new`・`Object.instance_methods` は除く）
    def core_changed?
      computed = false
      walk(@root) do |n|
        next unless n.is_a?(Prism::CallNode) && n.location.start_line != @lead_line
        first = n.arguments&.arguments&.first
        name = n.name
        literal = first.is_a?(Prism::SymbolNode) || first.is_a?(Prism::StringNode)
        # `send(:define_method, n)` と、名前を計算する `send`
        name, literal = literal ? [first.unescaped.to_sym, false] : [:define_method, false] if %i[send public_send __send__ method].include?(name)
        computed = true if !literal && %i[define_method alias_method attr_reader attr_accessor attr].include?(name)
      end
      return false unless computed || @defs.intersect?(PURE_NAMES)

      text = @root.slice.gsub(/\bObject\.(?:new\b|\w*instance_methods\b)/, "")
      text.match?(/\b(?:Symbol|String|Array|Object|BasicObject|Integer|NilClass|TrueClass|FalseClass|Kernel|Enumerable|Comparable|Regexp|refine)\b|\.class\b[\s\S]*(?:class|module)_(?:eval|exec)/)
    end

    # 一覧の並び順が結果に出ない使い方をしている受け手と引数に、印をつける（外側の呼び出しから順に見る）
    def mark_order(n)
      marks = (@sorted ||= {}.compare_by_identity)
      return if @core_changed || !(ANY_ORDER.include?(n.name) || SAME_ORDER.include?(n.name))

      args = n.arguments&.arguments || []
      free = (ANY_ORDER.include?(n.name) || marks.key?(n)) && any_order_args?(n, args)
      marks[bare(n.receiver)] = true if free && n.receiver
      # 右辺は、受け手が配列だとわかるときだけ（自作の `-` は、右辺をそのまま返せる）
      args.each { |a| marks[bare(a)] = true } if array?(n.receiver) && (%i[- &].include?(n.name) || (%i[| +].include?(n.name) && free))
    end

    def bare(x)
      x = x.body.body[0] while x.is_a?(Prism::ParenthesesNode) && x.body.is_a?(Prism::StatementsNode) && x.body.body.length == 1
      x
    end

    def array?(x) = x && (bare(x).is_a?(Prism::ArrayNode) || !element(x).nil?)

    # 一覧から作った並びの、要素の型。わからなければ nil
    def element(x)
      x = bare(x)
      return x.elements.map { |e| pure(e, [], nil) }.uniq.then { |ts| ts.length == 1 ? ts[0] : nil } if x.is_a?(Prism::ArrayNode)
      return unless x.is_a?(Prism::CallNode)
      return :sym if listing(x)
      return if x.receiver.nil?

      of = element(x.receiver)
      case x.name
      when :-, :&, :grep, :grep_v, :select, :filter, :reject, :to_a, :uniq, :sort then x.block && %i[grep grep_v uniq sort].include?(x.name) ? nil : of
      when :|, :+ then x.arguments&.arguments&.length == 1 && element(x.arguments.arguments[0]) == of ? of : nil
      when :map, :collect then of && block_type(x.block, of)
      end
    end

    # 名前の一覧を返す呼び出し（`send(:methods)` も）の、一覧の名前
    def listing(n)
      return n.name if TABLE_LISTS.include?(n.name)
      first = n.arguments&.arguments&.first
      first.unescaped.to_sym if %i[send public_send __send__].include?(n.name) && (first.is_a?(Prism::SymbolNode) || first.is_a?(Prism::StringNode)) && TABLE_LISTS.include?(first.unescaped.to_sym)
    end

    # 渡したものが、要素を受け取った順を結果に出さないか
    def any_order_args?(n, args)
      # 比べ方を渡すと、同じと答えた要素の順が残る。型の違う要素は、どれとどれを比べたかが例外の文に出る
      return n.block.nil? && !element(n.receiver || n).nil? && element(n.receiver) != :any if %i[sort min max].include?(n.name)
      return !@match_read && n.block.nil? && args.all? { |a| [Prism::RegularExpressionNode, Prism::SymbolNode, Prism::StringNode].include?(a.class) } if %i[grep grep_v].include?(n.name)
      return false if %i[any? all? none?].include?(n.name) && args.any?

      n.block.nil? || (n.name != :uniq && !n.receiver.nil? && !block_type(n.block, element(n.receiver)).nil?)
    end

    # 要素の型が `of` のときの、ブロックの値の型。例外を出しうるか、ほかのものに触れるなら nil
    def block_type(block, of)
      return if of.nil?
      return block.expression.is_a?(Prism::SymbolNode) ? pure_call(of, block.expression.unescaped.to_sym, []) : nil if block.is_a?(Prism::BlockArgumentNode)
      return unless block.is_a?(Prism::BlockNode) && block.body.is_a?(Prism::StatementsNode)

      ps = block.parameters
      names = [:_1]
      if ps.is_a?(Prism::BlockParametersNode)
        q = ps.parameters
        return if q.nil? || ps.locals.any? || q.requireds.length != 1 || !q.requireds[0].is_a?(Prism::RequiredParameterNode) || q.slice != q.requireds[0].slice
        names = [q.requireds[0].name]
      end
      pure(block.body, names, of)
    end

    def pure_call(recv, name, args)
      PURE.find { |r, ns, as, _| (r == recv || r == :any) && ns.include?(name) && as.length == args.length && as.zip(args).all? { |a, b| b && (a == :any || a == b) } }&.last if recv
    end

    def pure(x, names, of)
      case x
      when Prism::StatementsNode then x.body.length == 1 ? pure(x.body[0], names, of) : nil
      when Prism::ParenthesesNode then x.body && pure(x.body, names, of)
      when Prism::LocalVariableReadNode then x.depth.zero? && names.include?(x.name) ? of : nil
      when Prism::ItLocalVariableReadNode then of
      when Prism::SymbolNode then :sym
      when Prism::StringNode then :str
      when Prism::IntegerNode then :int
      when Prism::NilNode, Prism::TrueNode, Prism::FalseNode then :any
      when Prism::RegularExpressionNode then @match_read ? nil : :regexp
      when Prism::AndNode, Prism::OrNode
        l, r = pure(x.left, names, of), pure(x.right, names, of)
        l && r && (l == r ? l : :any)
      when Prism::InterpolatedStringNode then x.parts.all? { |q| q.is_a?(Prism::StringNode) || (q.is_a?(Prism::EmbeddedStatementsNode) && q.statements && pure(q.statements, names, of)) } ? :str : nil
      when Prism::CallNode
        return if x.receiver.nil? || x.block
        args = (x.arguments&.arguments || []).map { |a| pure(a, names, of) }
        return args.length == 1 && args[0] && x.receiver.elements.all? { |e| pure(e, names, of) } ? :any : nil if x.name == :include? && x.receiver.is_a?(Prism::ArrayNode)
        pure_call(pure(x.receiver, names, of), x.name, args)
      end
    end

    def callnode(n)
      name = n.name
      r = n.receiver
      mark_order(n)
      if n.receiver.nil?
        e = special(n)
        return e if e
      end
      if [:Kernel, :"::Kernel"].include?(n.receiver&.slice&.to_sym) && %i[lambda proc].include?(name) && n.block.is_a?(Prism::BlockNode) && n.arguments.nil?
        return proc_(n.block, name == :lambda)
      end
      # 配列リテラルの max・min は、CRuby が `<=>` を逆の向きで呼ぶ
      # 配列では、引数が多くてもブロックがなければ Enumerator になり、ほかの値では例外になる
      no("#{name} with more arguments") if %i[find detect].include?(name) && n.arguments && n.arguments.arguments.length > 1 && n.block.nil? && n.location.start_line != @lead_line
      no("#{name} of an array literal beside <=>") if %i[max min minmax].include?(name) && literal_array?(n.receiver) && @defs.include?(:<=>) && n.location.start_line != @lead_line
      return env_call(n) if @env == :simple && n.receiver && @outside.constant?(n.receiver) && n.receiver.name == :ENV
      if n.receiver.is_a?(Prism::ConstantReadNode)
        e = module_call(n)
        return e if e
      end
      if n.receiver.is_a?(Prism::GlobalVariableReadNode) && n.receiver.name == :$stdout || (n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :STDOUT)
        return expr(n.arguments.arguments[0]) if name == :sync= && !shadowed?(:STDOUT)
        if name == :flush
          no("the value of $stdout.flush") unless @dropped.key?(n) && n.block.nil? && n.arguments.nil? && !shadowed?(:STDOUT)
          return nil_
        end
        no("$stdout.#{name}") unless %i[puts print].include?(name)
        args, sp, kw = arguments(n.arguments)
        return call(kernel, name, args, sp, kw, nil, bool(true))
      end
      f = if n.variable_call? then sym("v") else flag(n.receiver) end
      recv = n.receiver ? expr(n.receiver) : self_
      name = :getutc if fresh_time_utc?(n)
      return safe(n, recv, f) if n.safe_navigation?
      if n.attribute_write?
        t = tmp
        return seq(assign(t, recv), attribute_write(n, t, f))
      end
      args, sp, kw = arguments(n.arguments)
      # 並び順によらない使い方の一覧
      return w("sendany", recv, sym(name), f, nil_, nil_, *args) if @sorted&.key?(n) && listing(n) && !sp && kw == nil_ && n.block.nil?
      call(recv, name, args, sp, kw, block_of(n.block, name), f)
    end

    # `Time.at(0).utc`。受け手はほかから見えないので、書き換えるかわりに UTC の写しを作る
    def fresh_time_utc?(n)
      r = n.receiver
      %i[utc gmtime].include?(n.name) && n.arguments.nil? && n.block.nil? && r.is_a?(Prism::CallNode) && r.name == :at && r.receiver.is_a?(Prism::ConstantReadNode) &&
        r.receiver.name == :Time && !shadowed?(:Time) && !@defs.intersect?(%i[utc gmtime getutc at])
    end

    # 代入の式の値は、メソッドの戻り値ではなく右辺の値
    def attribute_write(n, t, f)
      args = plain_args(n.arguments)
      ts = args.map { tmp }
      seq(*args.each_with_index.map { |a, i| assign(ts[i], a) }, w("send", var(t), sym(n.name), f, nil_, nil_, *ts.map { |x| var(x) }), var(ts.last))
    end

    def safe(n, recv, f)
      t = tmp
      return ite(w("isnil", assign(t, recv)), nil_, attribute_write(n, t, f)) if n.attribute_write?
      args, sp, kw = arguments(n.arguments)
      ite(w("isnil", assign(t, recv)), nil_, call(var(t), n.name, args, sp, kw, block_of(n.block, n.name), f))
    end

    def kernel = { t: "send", recv: nil_, name: "%conv", args: [str("%class_const"), str("Kernel")] }

    QUIET = %w[set forwardable].freeze
    def special(n)
      as = n.arguments&.arguments || []
      if n.location.start_line == @lead_line && n.name == :raise
        args, sp, kw = arguments(n.arguments)
        return call(kernel, :raise, args, sp, kw, nil, bool(true))
      end
      return if @defs.include?(n.name) && !%i[raise warn printf].include?(n.name)
      case n.name
      when :__w_env then return { t: "const", name: "ENV" }
      when :__w_ruby then return { t: "const", name: "$%ruby" }
      when :__w_stop then return w("oom", *plain_args(n.arguments))
      when /\A(?:ffi_|native_)/, :attributes then no("Spinel's own #{n.name}") if n.receiver.nil?
      when :lambda, :proc
        return proc_(n.block, n.name == :lambda) if n.block.is_a?(Prism::BlockNode) && as.empty?
      when :block_given? then return not_(not_(hidden("%blk")))
      when :__method__ then return w("mename", hidden("%me"))
      when :require
        return bool(false) if as.length == 1 && as[0].is_a?(Prism::StringNode) && QUIET.include?(as[0].unescaped)
        no("require")
      when :require_relative, :load, :eval, :binding, :exit, :abort, :exit!, :at_exit, :gets, :sleep, :system, :spawn, :fork, :trap, :caller,
           :caller_locations, :autoload, :using, :refine, :callcc, :local_variables, :global_variables, :set_trace_func, :rand, :srand, :open, :select, :`
        no(n.name.to_s)
      when :raise then return no("raise without arguments beside a method raise") if as.empty? && @defs.include?(:raise)
        return { t: "raise_v", value: current_error } if as.empty? && n.block.nil?
      when :warn then return if @defs.include?(:warn)
        return seq(*plain_args(n.arguments).map { |a| w("tos", a) }, nil_) if as.none?(Prism::KeywordHashNode)
      when :printf
        no("printf beside a method of the file") if @defs.intersect?(%i[print format printf])
        args, sp, kw = arguments(n.arguments)
        return w("send", self_, sym("print"), bool(true), nil_, nil_, call(self_, :format, args, sp, kw, nil, bool(true)))
      end
      nil
    end

    # 前置きが Struct・Data のオブジェクトで呼ぶ名前
    RESERVED_MEMBERS = %i[class hash freeze frozen? members to_h to_a values length inspect is_a? equal? instance_variable_get instance_variable_set respond_to? dup].freeze
    MATH = %w[sqrt sin cos tan atan atan2 exp log log2 log10 hypot cbrt].freeze
    def literal_array?(n) = n.is_a?(Prism::ArrayNode) || (n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode) && literal_array?(n.body.body.last))

    def module_call(n)
      mod = n.receiver.name
      no("a #{mod} of the file") if %i[Math Proc GC].include?(mod) && shadowed?(mod)
      if mod == :Math && MATH.include?(n.name.to_s) then
        no("Math with a block") if n.block
        return raw(nil_, "%math", str(n.name.to_s), *plain_args(n.arguments))
      end
      if mod == :Proc && n.name == :new && n.block.is_a?(Prism::BlockNode)
        no("Proc.new with arguments") if n.arguments
        return proc_(n.block, false)
      end
      if mod == :GC && n.name == :start
        no("GC.start with arguments") if n.arguments || n.block
        return nil_
      end
      nil
    end

    CORE = Object.constants.to_h { |c| [c, true] }.freeze
    def core?(name) = name == :DATA ? no("DATA") : bool(CORE.key?(name) && !(@env && name == :ENV) && !(@ruby && WorldOutside::RUBY.include?(name)) && !ERRORS.key?(name.to_s) && !%i[Struct Data Forwardable Prism JSON Set__x WorldReader Open3 Reader].include?(name))

    FLOATS = { INFINITY: ["1", "400"], EPSILON: ["2220446049250313", "-31"], MAX: ["17976931348623157", "292"], MIN: ["22250738585072014", "-324"] }.freeze
    def path(n)
      if n.parent.is_a?(Prism::ConstantReadNode)
        no("a #{n.parent.name} of the file") if %i[Math Float Regexp].include?(n.parent.name) && shadowed?(n.parent.name, n.name)
        return { t: "float", m: FLOATS[n.name][0], e: FLOATS[n.name][1] } if n.parent.name == :Float && FLOATS.key?(n.name)
        return { t: "binop", op: "/", lhs: { t: "float", m: "0", e: "-1" }, rhs: { t: "float", m: "0", e: "-1" } } if n.parent.name == :Float && n.name == :NAN
        return int({ IGNORECASE: 1, EXTENDED: 2, MULTILINE: 4 }[n.name]) if n.parent.name == :Regexp && %i[IGNORECASE EXTENDED MULTILINE].include?(n.name)
        return { t: "float", m: "3141592653589793", e: "-15" } if n.parent.name == :Math && n.name == :PI
        return { t: "float", m: "2718281828459045", e: "-15" } if n.parent.name == :Math && n.name == :E
      end
      p = n.parent ? expr(n.parent) : { t: "send", recv: nil_, name: "%conv", args: [str("%class_const"), str("Object")] }
      w("constq", p, sym(n.name), core?(n.name))
    end

    def object_class = w("crefcls", nil_)

    def open_(cpath, is_mod, sup)
      parent, name = case cpath
                     when Prism::ConstantReadNode then [w("crefcls", hidden("%cref")), cpath.name]
                     else [cpath.parent ? expr(cpath.parent) : object_class, cpath.name]
                     end
      return w("openpath", parent, sym(name), bool(is_mod), sup ? expr(sup) : sym("%none")) if cpath.is_a?(Prism::ConstantPathNode)
      core = cpath.is_a?(Prism::ConstantReadNode) && !@scopes.last.then { |s| s.kind == :class } ? core?(name) : bool(false)
      w("open", parent, sym(name), bool(is_mod), sup ? expr(sup) : sym("%none"), core)
    end

    def class_body(value, node)
      return seq(value, nil_) if node.body.nil? && !node.is_a?(Prism::SingletonClassNode)
      name, = method_body(:class, node.locals, nil, node.body)
      w("body", value, hidden("%cref"), str(name))
    end

    def params_of_method = @scopes.reverse_each.find { |s| s.kind != :block }

    def zsuper(n)
      s = params_of_method
      no("super outside of a method") unless s.kind == :method
      depth = @scopes.reverse.index(s)
      ps = s.params
      names = ps ? [*ps.requireds, *ps.optionals, ps.rest, *ps.posts, *ps.keywords, ps.keyword_rest].compact.filter_map { |p| p.name.to_s if p.respond_to?(:name) } : []
      no("super in a block that hides a parameter") if @scopes.last(depth).any? { |b| b.names.map(&:to_s).intersect?(names) }
      rd = lambda { |x| cvar(local(x, depth)) }
      as = arr([])
      kw = nil_
      if ps
        no("super with a destructured parameter") if (ps.requireds + ps.posts).any?(Prism::MultiTargetNode)
        lead = (ps.requireds + ps.optionals).map { |p| rd.(p.name) }
        as = arr(lead)
        as = w("cat", as, rd.(ps.rest.name || "%rest")) if ps.rest
        as = w("cat", as, arr(ps.posts.map { |p| rd.(p.name) })) unless ps.posts.empty?
        unless ps.keywords.empty? && ps.keyword_rest.nil?
          # `**o` の分が先、名前のあるものが後
          kw = { t: "hash", elems: [nil_] + ps.keywords.flat_map { |k| [sym(k.name), rd.(k.name)] } }
          kw = w("kwcat", rd.(ps.keyword_rest.name || "%krest"), kw) if ps.keyword_rest
        end
      end
      blk = n.block ? [:lit, proc_(n.block, false)] : [:value, hidden("%blk")]
      call(nil, :super, as, true, kw, blk, nil, op: "super", head: [self_, hidden("%me")])
    end

    # --- 式 ---
    def expr(n)
      case n
      when nil then nil_
      when Prism::StatementsNode then body_of(n)
      when Prism::ParenthesesNode then body_of(n.body)
      when Prism::NilNode then nil_
      when Prism::TrueNode then bool(true)
      when Prism::FalseNode then bool(false)
      when Prism::SelfNode then self_
      when Prism::IntegerNode then int(n.value)
      when Prism::FloatNode then float(n)
      when Prism::RationalNode then { t: "new", class: "Rational", args: [int(n.value.numerator), int(n.value.denominator)] }
      when Prism::StringNode then str(text(n.unescaped))
      when Prism::SymbolNode then sym(text(n.unescaped))
      when Prism::InterpolatedStringNode then fresh(interp(n.parts))
      when Prism::InterpolatedSymbolNode then raw(interp(n.parts), "to_sym")
      when Prism::EmbeddedStatementsNode then n.statements ? w("tos", body_of(n.statements)) : str("")
      when Prism::EmbeddedVariableNode then w("tos", expr(n.variable))
      when Prism::RegularExpressionNode
        no("a regexp encoding flag") if n.options.anybits?(~7)
        raw(str(text(n.unescaped)), "%regexp", int(n.options))
      when Prism::InterpolatedRegularExpressionNode
        no("a regexp encoding flag") if n.options.anybits?(~7)
        no("a regexp made from parts")
      when Prism::ArrayNode
        # `[**h]` は、h が空なら要素にならない
        no("only ** in an array literal") if n.elements.last.is_a?(Prism::KeywordHashNode) && n.elements.last.elements.all?(Prism::AssocSplatNode)
        n.elements.any? { |e| e.is_a?(Prism::SplatNode) } ? splat(n.elements.map { |e| e }) : arr(n.elements.map { |e| e.is_a?(Prism::KeywordHashNode) ? hash_(e.elements) : expr(e) })
      when Prism::HashNode then hash_(n.elements)
      when Prism::RangeNode then { t: "range", lo: expr(n.left), hi: expr(n.right), excl: n.exclude_end? }
      when Prism::LocalVariableReadNode then cvar(local(n.name, n.depth))
      when Prism::ItLocalVariableReadNode then cvar("%it")
      when Prism::LocalVariableWriteNode then cassign(local(n.name, n.depth), expr(n.value))
      when Prism::InstanceVariableReadNode then w("ivget", self_, sym(n.name))
      when Prism::InstanceVariableWriteNode then w("ivset", self_, sym(n.name), expr(n.value))
      when Prism::ClassVariableReadNode then w("cvget", cvclass, sym(n.name))
      when Prism::ClassVariableWriteNode then w("cvset", cvclass, sym(n.name), expr(n.value))
      when Prism::GlobalVariableReadNode
        return current_error if n.name == :$!
        no("the global #{n.name}") if BADGLOBALS.include?(n.name.to_s) && n.name != :$0 && n.name != :$PROGRAM_NAME
        %i[$0 $PROGRAM_NAME].include?(n.name) ? started : w("gget", sym(n.name))
      when Prism::GlobalVariableWriteNode then gset(n.name, expr(n.value))
      when Prism::SourceFileNode then started
      when Prism::SourceLineNode then started && int(n.location.start_line - @lead.to_i)
      when Prism::ConstantReadNode, Prism::ConstantPathNode
        return ruby_value(n.name) if @ruby == :simple && WorldOutside::RUBY.include?(n.name) && @outside.constant?(n)
        n.is_a?(Prism::ConstantPathNode) ? path(n) : w("const", hidden("%cref"), sym(n.name), core?(n.name))
      when Prism::ConstantWriteNode then w("cset", w("crefcls", hidden("%cref")), sym(n.name), expr(n.value))
      when Prism::ConstantPathWriteNode then w("cset", n.target.parent ? expr(n.target.parent) : object_class, sym(n.target.name), expr(n.value))
      when Prism::MultiWriteNode
        t = tmp
        held = []
        hold_targets(n, held)
        seq(*held, assign(t, expr(n.value)), *destructure(n, var(t)), var(t))
      when Prism::AndNode then { t: "and", lhs: expr(n.left), rhs: expr(n.right) }
      when Prism::OrNode then { t: "or", lhs: expr(n.left), rhs: expr(n.right) }
      when Prism::IfNode then ite(expr(n.predicate), body_of(n.statements), expr(n.subsequent))
      when Prism::UnlessNode then ite(expr(n.predicate), expr(n.else_clause), body_of(n.statements))
      when Prism::ElseNode then body_of(n.statements)
      when Prism::WhileNode, Prism::UntilNode
        c = expr(n.predicate)
        c = not_(c) if n.is_a?(Prism::UntilNode)
        b = body_of(n.statements)
        n.begin_modifier? ? { t: "do_while", body: b, cond: c } : { t: "while", cond: c, body: b }
      when Prism::ForNode then for_(n)
      when Prism::CaseNode then case_(n)
      when Prism::CaseMatchNode then case_match(n)
      when Prism::MatchPredicateNode
        t = tmp
        seq(assign(t, expr(n.value)), pattern(n.pattern, var(t)))
      when Prism::BreakNode then { t: "break", value: jump(n) }
      when Prism::NextNode then { t: "next", value: jump(n) }
      when Prism::ReturnNode
        no("return outside of a method") if params_of_method.kind != :method
        { t: "return", value: jump(n) }
      when Prism::RetryNode then { t: "retry" }
      when Prism::BeginNode then begin_(n)
      when Prism::RescueModifierNode
        rescue_(expr(n.expression), [[["StandardError"], nil, -> { expr(n.rescue_expression) }]], nil)
      when Prism::YieldNode
        args, sp, kw = arguments(n.arguments)
        kw == nil_ ? (sp ? w("yield", hidden("%blk"), args) : w("yields", hidden("%blk"), *args)) : w("yieldk", hidden("%blk"), sp ? args : arr(args), kw)
      when Prism::LambdaNode then proc_(n, true)
      when Prism::SuperNode
        args, sp, kw = arguments(n.arguments)
        blk = n.block ? block_of(n.block) : [:value, hidden("%blk")]
        call(nil, :super, args, sp, kw, blk, nil, op: "super", head: [self_, hidden("%me")])
      when Prism::ForwardingSuperNode then zsuper(n)
      when Prism::CallNode then callnode(n)
      when Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexOperatorWriteNode then index_op(n)
      when Prism::CallOrWriteNode, Prism::CallAndWriteNode, Prism::CallOperatorWriteNode then call_op(n)
      when Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode, Prism::LocalVariableOperatorWriteNode
        x = local(n.name, n.depth)
        op_write(n, cvar(x)) { |v| cassign(x, v) }
      when Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableOperatorWriteNode
        op_write(n, w("ivget", self_, sym(n.name))) { |v| w("ivset", self_, sym(n.name), v) }
      when Prism::GlobalVariableOrWriteNode, Prism::GlobalVariableAndWriteNode, Prism::GlobalVariableOperatorWriteNode
        op_write(n, w("gget", sym(n.name))) { |v| gset(n.name, v) }
      when Prism::ClassVariableOrWriteNode
        ite(w("cvdef", cvclass, sym(n.name)), { t: "or", lhs: w("cvget", cvclass, sym(n.name)), rhs: w("cvset", cvclass, sym(n.name), expr(n.value)) },
            w("cvset", cvclass, sym(n.name), expr(n.value)))
      when Prism::ClassVariableAndWriteNode, Prism::ClassVariableOperatorWriteNode
        op_write(n, w("cvget", cvclass, sym(n.name))) { |v| w("cvset", cvclass, sym(n.name), v) }
      when Prism::ConstantOrWriteNode
        ite(w("constdef", hidden("%cref"), sym(n.name), core?(n.name)), expr_const(n.name), w("cset", w("crefcls", hidden("%cref")), sym(n.name), expr(n.value)))
      when Prism::DefNode then def_(n)
      when Prism::ClassNode then class_body(open_(n.constant_path, false, n.superclass), n)
      when Prism::ModuleNode then class_body(open_(n.constant_path, true, nil), n)
      when Prism::SingletonClassNode then class_body(w("sclass", expr(n.expression)), n)
      when Prism::AliasMethodNode
        no("alias of a computed name") unless n.new_name.is_a?(Prism::SymbolNode) && n.old_name.is_a?(Prism::SymbolNode)
        w("alias", definee, sym(n.new_name.unescaped), sym(n.old_name.unescaped))
      when Prism::UndefNode then seq(*n.names.map { |x| send_(definee, "undef_method", expr(x), flag: bool(true)) }, nil_)
      when Prism::DefinedNode then defined(n.value)
      when Prism::ImplicitNode then expr(n.value)
      else no(n.class.name.split("::").last)
      end
    end

    def expr_const(name) = w("const", hidden("%cref"), sym(name), core?(name))

    def cvclass = w("cvcls", hidden("%cref"))

    def float(n)
      s = n.slice.delete("_").downcase
      neg = s.start_with?("-")
      s = s.delete_prefix("-")
      m, e = s.split("e")
      i, f = m.split(".")
      f ||= ""
      f = f.sub(/0+\z/, "")
      e = { t: "float", m: (i + f).to_i.to_s, e: (e.to_i - f.length).to_s }
      neg ? { t: "neg", arg: e } : e
    end

    def interp(parts)
      { t: "interp", parts: parts.flat_map { |p| p.is_a?(Prism::InterpolatedStringNode) ? [interp(p.parts)] : [p.is_a?(Prism::StringNode) ? str(text(p.unescaped)) : expr(p)] } }
    end

    def jump(n)
      as = n.arguments&.arguments || []
      return nil_ if as.empty?
      as.length == 1 && !as[0].is_a?(Prism::SplatNode) ? expr(as[0]) : splat(as)
    end

    def op_write(n, read)
      case n.class.name
      when /OrWriteNode\z/ then { t: "or", lhs: read, rhs: yield(expr(n.value)) }
      when /AndWriteNode\z/ then { t: "and", lhs: read, rhs: yield(expr(n.value)) }
      else yield(send_(read, n.binary_operator, expr(n.value)))
      end
    end

    def index_op(n)
      no("a block in an index") if n.block
      t = tmp
      as = plain_args(n.arguments)
      ts = as.map { tmp }
      f = flag(n.receiver)
      v = tmp
      seq(assign(t, expr(n.receiver)), *as.each_with_index.map { |a, i| assign(ts[i], a) },
          op_write(n, send_(var(t), "[]", *ts.map { |x| var(x) }, flag: f)) do |e|
            seq(assign(v, e), send_(var(t), "[]=", *ts.map { |x| var(x) }, var(v), flag: f), var(v))
          end)
    end

    def call_op(n)
      t, v = tmp, tmp
      f = flag(n.receiver)
      e = op_write(n, send_(var(t), n.read_name, flag: f)) { |x| seq(assign(v, x), send_(var(t), n.write_name, var(v), flag: f), var(v)) }
      e = ite(raw(var(t), "nil?"), nil_, e) if n.safe_navigation?
      seq(assign(t, n.receiver ? expr(n.receiver) : self_), e)
    end

    def for_(n)
      x = tmp
      params = [x]
      scope = nil
      body = scoped(:block, []) do
        scope = @scopes.last
        # `for` は新しい範囲を作らない: Prism の深さはそのままなので、外の変数として1つずらす
        # 自作の `each` は、値をいくつか並べて渡すことがある。左辺がいくつかなら、全部を1つの配列として受ける
        many = n.index.is_a?(Prism::MultiTargetNode) && @defs.include?(:each)
        given = many ? ite(binop("==", raw(var("%xs"), "length"), int(1)), raw(var("%xs"), "[]", int(0)), var("%xs")) : var(x)
        params = ["*%xs"] if many
        shift { seq(write(n.index, given), body_of(n.statements)) }
      end
      call(expr(n.collection), :each, [], false, nil_, [:lit, { t: "proc", lambda: false, params: params, captures: scope.captures.keys, body: body }], bool(false))
    end

    # `for` の本体: 変数の深さを1つ増やして読む
    def shift
      old = @shift
      @shift = true
      no("a block in for") if old
      extend(Shifted)
      yield
    ensure
      @shift = old
    end

    module Shifted
      def local(name, depth) = super(name, @shift && @scopes.last.kind == :block && @scopes.last.names == [] ? depth + 1 : depth)
    end

    def match(pat, value)
      no("a splat in when") if pat.is_a?(Prism::SplatNode)
      send_(expr(pat), "===", value, flag: bool(true))
    end

    def any(es) = es.reverse.inject { |acc, e| { t: "or", lhs: e, rhs: acc } }

    def case_(n)
      els = n.else_clause ? expr(n.else_clause) : nil_
      t = tmp
      arms = n.conditions.reverse.inject(els) do |acc, c|
        ite(any(c.conditions.map { |x| n.predicate ? match(x, var(t)) : expr(x) }), body_of(c.statements), acc)
      end
      n.predicate ? seq(assign(t, expr(n.predicate)), arms) : arms
    end

    def case_match(n)
      t = tmp
      (@decon ||= {})[t] = d = tmp
      els = n.else_clause ? expr(n.else_clause) : w("oom", str("no pattern matched"))
      arms = n.conditions.reverse.inject(els) do |acc, c|
        guard = nil
        pat = c.pattern
        if pat.is_a?(Prism::IfNode) || pat.is_a?(Prism::UnlessNode)
          guard = pat
          pat = pat.statements.body[0]
        end
        cond = pattern(pat, var(t))
        if guard
          g = expr(guard.predicate)
          cond = { t: "and", lhs: cond, rhs: guard.is_a?(Prism::UnlessNode) ? not_(g) : g }
        end
        ite(cond, body_of(c.statements), acc)
      end
      seq(assign(t, expr(n.predicate)), assign(d, sym("%unset")), arms)
    end

    def all(es) = es.reverse.inject { |acc, e| { t: "and", lhs: e, rhs: acc } } || bool(true)

    # `deconstruct` は、1つの `case` の中で同じ値に1度だけ呼ぶ
    def deconstructed(v)
      d = (@decon ||= {})[v[:name]]
      return w("deconstruct", v) unless d
      ite(w("unset", var(d)), assign(d, w("deconstruct", v)), var(d))
    end

    def pattern(p, v)
      case p
      when Prism::LocalVariableTargetNode then seq(write(p, v), bool(true))
      when Prism::CapturePatternNode then { t: "and", lhs: pattern(p.value, v), rhs: seq(write(p.target, v), bool(true)) }
      when Prism::AlternationPatternNode then { t: "or", lhs: pattern(p.left, v), rhs: pattern(p.right, v) }
      when Prism::PinnedVariableNode then match(p.variable, v)
      when Prism::PinnedExpressionNode then match(p.expression, v)
      when Prism::ParenthesesNode then pattern(p.body.is_a?(Prism::StatementsNode) ? p.body.body[0] : p.body, v)
      when Prism::ArrayPatternNode
        t = tmp
        least = p.requireds.length + p.posts.length
        size = raw(var(t), "length")
        es = []
        es << match(p.constant, v) if p.constant
        es << assign(t, deconstructed(v))
        es << { t: "binop", op: p.rest ? ">=" : "==", lhs: size, rhs: int(least) }
        p.requireds.each_with_index { |x, i| es << pattern(x, raw(var(t), "[]", int(i))) }
        p.posts.each_with_index { |x, i| es << pattern(x, raw(var(t), "[]", int(i - p.posts.length))) }
        if p.rest.is_a?(Prism::SplatNode) && p.rest.expression
          es << seq(write(p.rest.expression, raw(var(t), "[]", int(p.requireds.length), { t: "binop", op: "-", lhs: size, rhs: int(least) })), bool(true))
        end
        all(es)
      when Prism::HashPatternNode
        t = tmp
        es = []
        es << match(p.constant, v) if p.constant
        keys = p.elements.grep(Prism::AssocNode).map { |a| a.key.unescaped }
        es << assign(t, w("deconstruct_keys", v, p.rest || keys.empty? ? nil_ : arr(keys.map { |k| sym(k) })))
        es << raw(var(t), "empty?") if p.elements.empty? && p.rest.nil?
        p.elements.each do |a|
          k = sym(a.key.unescaped)
          es << raw(var(t), "key?", k)
          val = raw(var(t), "[]", k)
          es << (a.value.is_a?(Prism::ImplicitNode) ? seq(write(a.value.value, val), bool(true)) : pattern(a.value, val))
        end
        if p.rest.is_a?(Prism::AssocSplatNode) && p.rest.value
          es << seq(write(p.rest.value, w("kwrest", var(t), str(keys.join(",")))), bool(true))
        elsif p.rest.is_a?(Prism::NoKeywordsParameterNode)
          es << raw(w("kwrest", var(t), str(keys.join(","))), "empty?")
        end
        all(es)
      when Prism::FindPatternNode then no("a find pattern")
      else match(p, v)
      end
    end

    def begin_(n)
      b = body_of(n.statements)
      if n.rescue_clause
        arms = []
        r = n.rescue_clause
        while r
          arms << arm(r)
          r = r.subsequent
        end
        b = rescue_(b, arms, n.else_clause && expr(n.else_clause))
      elsif n.else_clause
        b = seq(b, expr(n.else_clause))
      end
      n.ensure_clause ? { t: "ensure", body: b, ensure: body_of(n.ensure_clause.statements) } : b
    end

    # `rescue` の節の本体。`$!` と引数のない `raise` は、受けた例外 `x` を読む
    def handled(x)
      old = @err
      @err = [x, @scopes.last]
      yield
    ensure
      @err = old
    end

    def current_error
      no("$! outside of a rescue clause") unless @err && @err[1].equal?(@scopes.last)
      var(@err[0])
    end

    def arm(c) = [c.exceptions.empty? ? ["StandardError"] : c.exceptions, c.reference, -> { body_of(c.statements) }]

    # どの例外も1つの節で受け、クラスが合うかを `===` で調べる。合わなければ起こし直す
    def rescue_(body, arms, els)
      x = tmp
      handler = arms.reverse.inject({ t: "raise_v", value: var(x) }) do |acc, (classes, ref, code)|
        cond = any(classes.map do |c|
          k = c.is_a?(String) ? { t: "send", recv: nil_, name: "%conv", args: [str("%class_const"), str(c)] } : (c.is_a?(Prism::SplatNode) ? no("a splat in rescue") : expr(c))
          w("resc", k, var(x))
        end)
        ite(cond, ref ? seq(write(ref, var(x)), handled(x, &code)) : handled(x, &code), acc)
      end
      e = { t: "rescue_ex", body: body, arms: [{ classes: ["Exception"], var: { t: "var", name: x } }], handlers: [handler] }
      e[:else] = els if els
      e
    end

    def def_(n)
      name, spec = method_body(:method, n.locals, n.parameters, n.body)
      if n.receiver
        w("def", w("sclass", expr(n.receiver)), sym(n.name), str(name), str(spec), hidden("%cref"), bool(false))
      else
        w("def", definee, sym(n.name), str(name), str(spec), hidden("%cref"), in_block? && !in_body? ? sym("block") : bool(in_body? && !(in_block? && @eval_self)))
      end
    end

    def defined(n)
      case n
      when Prism::ParenthesesNode then defined(n.body.body[0])
      when Prism::LocalVariableReadNode then str("local-variable")
      when Prism::InstanceVariableReadNode then w("ivdef", self_, sym(n.name))
      when Prism::ClassVariableReadNode then w("cvdef", cvclass, sym(n.name))
      when Prism::ConstantReadNode then w("constdef", hidden("%cref"), sym(n.name), core?(n.name))
      when Prism::ConstantPathNode
        return w("constqdef", object_class, sym(n.name), core?(n.name)) if n.parent.nil?
        no("defined? of a constant of an expression") unless constant?(n.parent)
        ite(defined(n.parent), w("constqdef", expr(n.parent), sym(n.name), core?(n.name)), nil_)
      when Prism::SuperNode, Prism::ForwardingSuperNode then w("supq", self_, hidden("%me"))
      when Prism::YieldNode then ite(hidden("%blk"), str("yield"), nil_)
      when Prism::SelfNode then str("self")
      when Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::IntegerNode, Prism::StringNode then str("expression")
      when Prism::CallNode
        no("defined? of a call with arguments") if n.arguments || n.block
        no("defined? of a call on an expression") unless n.receiver.nil? || [Prism::SelfNode, Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode].any? { |c| n.receiver.is_a?(c) }
        w("respq", n.receiver ? expr(n.receiver) : self_, sym(n.name), flag(n.receiver))
      else no("defined? of #{n.class.name}")
      end
    end
  end
end
