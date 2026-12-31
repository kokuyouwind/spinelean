# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_procs"

# 配列・Hash・インスタンス変数などに入れて、呼ぶところが1つに決まらない Proc の、必須でない引数・`*r`・`&b`
# （docs/decisions/2026-12-25-packed-procs.md）。
module SourceRewrite
  # 呼び出しの受け手が、このファイルのクラスから直接作ったオブジェクトか
  module MadeHere
    private

    # `K.new(…)` の K
    def made_class(r)
      r = unwrap(r)
      r.receiver.name if r.is_a?(Prism::CallNode) && r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode)
    end

    # `K.new(…).f { … }` の f が、K かその上の、このファイルのクラスに書いた def か
    def made_here?(c)
      return false if c.receiver.nil? || !@defs.key?(c.name)

      r = unwrap(c.receiver)
      if r.is_a?(Prism::LocalVariableReadNode)
        ws = bindings(r) || []
        return false unless !ws.empty? && ws.all?(Prism::LocalVariableWriteNode) && ws.map { |w| made_class(w.value) }.uniq.size == 1

        r = unwrap(ws[0].value)
      end
      return false unless made_class(r) && r.receiver.is_a?(Prism::ConstantReadNode) && !code.match?(/\bdef self\.new\b|\b(?:const_set|remove_const|undef|undef_method|remove_method|prepend|extend|define_singleton_method)\b/n) && (@defs[c.name] || []).none? { |d| d.receiver && !d.receiver.is_a?(Prism::SelfNode) }

      k = r.receiver.name
      seen = []
      until seen.include?(k)
        seen << k
        ks = @nodes.grep(Prism::ClassNode).select { |x| x.name == k }
        return false if ks.empty? || CORE_NAMES.include?(k)
        return true if @defs[c.name].any? { |d| d.receiver.nil? && ks.any? { |x| @parent[@parent[d]].equal?(x) } }

        k = ks.filter_map(&:superclass).then { |us| us.size == 1 && us[0].is_a?(Prism::ConstantReadNode) ? us[0].name : k }
      end
      false
    end
  end

  # ProcPass は、Proc が通る道を文面からたどれるときに、呼ぶところごとに数を合わせる。たどれないときは、この段が、ファイルの中の
  # Proc を全部「値を1つの配列で受け取る」形にそろえ、呼ぶところも全部 `f.call([x, y])` にする。どの Proc がどこへ行っても、受け渡しが合う。
  #
  # - Proc か、自作の `call` を持つオブジェクトかわからない受け手は、動かすときに `is_a?(Proc)` で分ける
  # - 組み込みのメソッドに直接渡したブロックは、組み込みのメソッドだけが呼ぶので、そのままにする
  # - 文面に見えないところで Proc を呼ぶもの（curry・define_method など）があるファイルは、書き換えない
  class PackedProcPass < ProcPass
    include MadeHere
    include Prelude

    # Proc を文面に見えないところで呼ぶか、別の Proc を作るもの
    HIDDEN = /(?<![@$])\b(?:binding|local_variables|refine|ruby2_keywords|define_method|define_singleton_method|default_proc|set_trace_func|trace_var|TracePoint|ObjectSpace|trap|
                          to_enum|enum_for|eval|class_eval|module_eval|class_exec|module_exec|instance_method|method_missing|super_method|bind|bind_call|unbind|Marshal)\b/nx
    SENDS = %i[send __send__ public_send].freeze
    # 渡した値の `===` を呼ぶもの
    MATCHERS = %i[grep grep_v any? all? none? one? slice_before slice_after].freeze
    # どの組み込みのクラスでも、渡したブロックを使わないもの
    UNUSED = %i[first last size length empty? entries to_a keys values include? key? push append pop shift concat reverse join flatten compact take drop to_s inspect to_i odd? even? zero? succ upcase downcase b].freeze
    HELD = "#{PREFIX}held"
    BLOCK = "#{PREFIX}passed"
    CURRY = "#{PREFIX}curry"
    THEN = "#{PREFIX}then"
    ABOUT = "#{PREFIX}about"

    private

    def plan
      @literals = @nodes.of(Prism::BlockNode, Prism::LambdaNode).select { |n| n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode) }
      return if @literals.none? { complex?(_1) } || helpers_redefined? || own_to_a? || code.match?(HIDDEN) || core_defs?(%i[proc lambda])

      @defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      # Enumerable のメソッドは、自作の each に、組み込みのブロックを渡す
      raise GiveUp if @defs.key?(:to_proc) || (@defs.key?(:each) && code.match?(/\bEnumerable\b/n))

      @nodes.grep(Prism::AliasMethodNode).each { |a| raise GiveUp unless aliased(a) }
      @odd_receivers = code.match?(/\b(?:Enumerable|Enumerator|lazy)\b/n) || @nodes.grep(Prism::CallNode).any? { |n| n.block.nil? && MAKERS.include?(n.name) && n.receiver && !(@parent[n].is_a?(Prism::CallNode) && @parent[n].receiver.equal?(n)) }
      lits = @literals.filter_map { literal(_1) }
      return if lits.none? { needy?(_1) }

      @used = {}
      @lits = lits
      @takes_block = lits.any? { _1.shape&.block }
      check(lits)
      flow = Flow.new(nil, lits, @nodes.of(Prism::YieldNode, Prism::CallNode).filter_map { calling(_1) }, [], true, true)
      mode = flow.sites.any?(&:keywords) ? :pass : :none
      raise GiveUp if flow.sites.any? { |s| s.keywords && (uncopied?(s.node) || !splat_hash?(s.keywords.elements)) }
      @vague = flow.sites.any? { |s| miscounted?(s.node) || (s.keywords && s.args.any?(Prism::SplatNode)) }

      @blocks = blocks = @takes_block ? :pass : :none
      @mode = mode
      lits.each { |l| gather(l, blocks, flow, mode) }
      flow.sites.each { |s| @edits[s.node] = -> { packed_text(s, blocks, mode) } }
      @nodes.of(Prism::CallNode, Prism::SuperNode).each { |n| block_argument(n, blocks, mode, lits) if n.is_a?(Prism::CallNode) || n.is_a?(Prism::SuperNode) }
      (@held || []).each do |r|
        was = @edits[r]
        @edits[r] = -> { "#{HELD}(#{was ? instance_exec(&was) : inner(r)})" }
      end
      @used[BLOCK] = true if @nodes.grep(Prism::BlockArgumentNode).any? { |n| n.expression && !n.expression.is_a?(Prism::SymbolNode) && !method_value?(n.expression) && !seen_block?(n.expression) }
      prepend_definitions { helpers } unless @used.empty?
    end

    def aliased(a)
      return false unless a.new_name.is_a?(Prism::SymbolNode) && a.old_name.is_a?(Prism::SymbolNode)

      new, old = a.new_name.unescaped.to_sym, a.old_name.unescaped.to_sym
      return false if CALLS.include?(old) || BUILTIN[old] || !@defs.key?(old)

      (@defs[new] ||= []).concat(@defs[old])
      true
    end

    # Proc になるか、自作のメソッドに渡すブロック。組み込みのメソッドに直接渡したブロックは nil
    def literal(n)
      return Literal.new(n, true, true) if n.is_a?(Prism::LambdaNode)

      up = @parent[n]
      return Literal.new(n, up.name == :lambda, true) if proc_maker?(up)
      return Literal.new(n, false, true) unless up.is_a?(Prism::CallNode) && core?(up)

      nil
    end

    # 呼び出し c が、組み込みのメソッドだけに届くか（自作のメソッドだけに届くなら false）。どちらもありうるなら断る
    def core?(c)
      raise GiveUp if SENDS.include?(c.name)
      return false if CALLS.include?(c.name)

      if c.name == :new
        r = c.receiver
        raise GiveUp unless r.is_a?(Prism::ConstantReadNode)
        return CORE_NAMES.include?(r.name) && @nodes.grep(Prism::ClassNode).none? { |k| k.name == r.name }
      end
      return true if !@defs.key?(c.name) && BUILTIN[c.name]
      # `require` したライブラリのメソッドなど、ブロックの呼び方がこのファイルに書いていないもの
      raise GiveUp unless @defs.key?(c.name)
      return false unless BUILTIN[c.name]
      return false if c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode) || made_here?(c)
      # `class String; def run(a) = yield(a); end` のように開いた組み込みのクラスの def には、文字列や配列の受け手からも届く
      raise GiveUp if @defs[c.name].any? { |d| (k = enclosing(d, Prism::ClassNode, Prism::ModuleNode)) && CORE_NAMES.include?(k.name) }
      return true if @defs[c.name].all? { |d| private_top?(d) } || !kind_of(c.receiver).nil? || container?(c.receiver)

      raise GiveUp
    end

    def readers
      @readers ||= @nodes.grep(Prism::CallNode).select { |n| n.receiver.nil? && %i[attr_reader attr_accessor].include?(n.name) }.flat_map { |n| n.arguments&.arguments.to_a.grep(Prism::SymbolNode).map { |s| s.unescaped.to_sym } }
    end

    # 組み込みのメソッドにも自作のメソッドにもなりうる呼び出しで、自作のメソッドを定義しているクラスの名前。どちらかに決まるか、名前がわからなければ nil
    def owners_beside_core(c)
      return unless @defs.key?(c.name) && BUILTIN[c.name] && c.receiver && !c.receiver.is_a?(Prism::SelfNode) && !CALLS.include?(c.name) && c.name != :new && kind_of(c.receiver).nil?

      ds = @defs[c.name].reject { |d| private_top?(d) }
      ks = ds.map { |d| enclosing(d, Prism::ClassNode) if d.receiver.nil? }
      ks.map(&:name).uniq if ds.any? && ks.all? { |k| k && k.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(k.name) }
    end

    # r がクラス k の値かを調べる式。k を作る前にも動きうるなら、定数がまだないので、クラスの名前で調べる
    def owned_by(r, k)
      cs = @nodes.grep(Prism::ClassNode).select { |x| x.name == k }
      first = cs.map { |x| x.location.start_offset }.min
      return "#{r}.is_a?(#{k})" if @root.statements.body.take_while { |s| s.location.end_offset <= first }.all? { |s| quiet?(s) } && @parent[@parent[cs[0]]].is_a?(Prism::ProgramNode)

      names = [k]
      # 走査している配列に足して、孫までたどる
      names.each { |up| names.concat(@nodes.grep(Prism::ClassNode).select { |x| x.superclass&.slice == up.to_s }.map(&:name).uniq - names) }
      # `M::C` は、トップレベルの C と名前だけでは区別できない
      raise GiveUp if @nodes.grep(Prism::ClassNode).any? { |x| names.include?(x.name) && !(x.constant_path.is_a?(Prism::ConstantReadNode) && enclosing(x, Prism::ClassNode, Prism::ModuleNode).nil?) }
      raise GiveUp if @defs.key?(:class) || %i[to_s name].any? { |m| @defs[m]&.any? { |d| d.receiver || enclosing(d, Prism::SingletonClassNode) } }

      "[#{names.map { |n| n.to_s.inspect }.join(", ")}].include?(#{r}.class.to_s)"
    end

    # いちばん外側の def は private なので、受け手を書いた呼び出しは届かない
    def private_top?(d) = d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ProgramNode) && !code.match?(/\bpublic\b/n)

    # 文面に見えないところで、Proc が動くか、別の Proc ができる形
    def check(lits)
      raise GiveUp if lits.any? { |l| l.node.parameters && heredocs_in?(l.node.parameters) }

      @nodes.each do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode then raise GiveUp if %i[Proc Kernel Object BasicObject Symbol Hash Array NilClass].include?(n.name)
        when Prism::WhenNode then raise GiveUp unless n.conditions.all? { |c| still?(c) }
        when Prism::InNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode then raise GiveUp
        when Prism::SuperNode, Prism::ForwardingSuperNode
          d = enclosing(n, Prism::DefNode)
          raise GiveUp if d.nil? || (BUILTIN[d.name] && d.name != :initialize)
        when Prism::CallNode then call_check(n)
        end
      end
    end

    # `===` を呼ばれても、Proc ではないもの
    def still?(e)
      return e.is_a?(Prism::SplatNode) ? false : @nodes.grep(Prism::ConstantWriteNode).none? { |w| w.name == e.name } if e.is_a?(Prism::ConstantReadNode)

      constant?(e) || e.is_a?(Prism::RangeNode) || e.is_a?(Prism::RegularExpressionNode) || e.is_a?(Prism::InterpolatedStringNode) || e.is_a?(Prism::ConstantPathNode)
    end

    def call_check(n)
      as = n.arguments&.arguments || []
      # `Kernel.proc { … }`
      raise GiveUp if %i[proc lambda].include?(n.name) && n.receiver
      return ask(n, as) if n.receiver && INFOS.include?(n.name)
      return composed(n, as) if n.receiver && !counted?(n) && (n.name == :>> && !as[0].is_a?(Prism::IntegerNode) || n.name == :<< && callable?(n.receiver))
      return converted(n, as) if %i[curry to_proc].include?(n.name) && n.receiver
      raise GiveUp if %i[inject reduce].include?(n.name) && as.any? { |a| a.is_a?(Prism::SymbolNode) && asks_proc?(a.unescaped.to_sym) }
      # `find(f)` と `Enumerator.new(f)` は、f を引数なしで呼ぶ
      raise GiveUp if %i[find detect].include?(n.name) && as.any? || n.name == :new && as.any? && n.receiver&.slice&.delete_prefix("::") == "Enumerator"
      raise GiveUp if MATCHERS.include?(n.name) && !as.all? { still?(_1) }
      raise GiveUp if %i[alias_method method public_method singleton_method instance_exec instance_eval].include?(n.name) && !as.none? && !named_method?(n, as)

      if n.name == :<< && n.receiver && !as[0].then { |a| constant?(a) || a.is_a?(Prism::InterpolatedStringNode) } && !container?(n.receiver) then hold(n)
      elsif SENDS.include?(n.name)
        # `o.send(m, &b)` は block_argument が直す
        return if n.block.is_a?(Prism::BlockArgumentNode)
        raise GiveUp if as.empty? || n.block || as[0].is_a?(Prism::SplatNode)

        a = as[0]
        name = a.unescaped.to_sym if a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)
        raise GiveUp if name && (CALLS.include?(name) || INFOS.include?(name) || name == :>>)

        name ? nil : n.receiver && hold(n)
      end
    end

    # `f.to_proc`・`f.curry`。どの Proc かが文面からわかるものだけ
    def converted(n, as)
      raise GiveUp if n.safe_navigation? || n.block

      r = n.receiver
      if n.name == :to_proc
        raise GiveUp unless as.empty?
        return @edits[n] = -> { text(r) } if seen_block?(r) && !r.is_a?(Prism::NilNode)
        return @edits[n] = -> { method_text(r) } if method_value?(r)

        x = temp
        return @edits[n] = -> { "((#{x} = #{text(r)}).is_a?(Proc) ? #{x} : #{PREFIX}out_of_model(\"to_proc of a value that is not a Proc\"))" }
      end
      raise GiveUp if as.size > 1 || [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { as[0].is_a?(_1) }

      @used[CURRY] = @used[ABOUT] = true
      count = -> { as[0] ? text(as[0]) : "nil" }
      return @edits[n] = -> { "#{CURRY}(#{method_text(r, curried: true)}, #{instance_exec(&count)})" } if method_value?(r)

      @edits[n] = -> { asked(n) { |x| "#{CURRY}(#{x}, #{instance_exec(&count)})" } }
    end

    # `f.arity`・`f.lambda?`・`f.parameters`。Proc に目印の Symbol を渡して聞く
    def ask(n, as)
      return unless maybe_proc?(n.receiver)
      raise GiveUp if n.safe_navigation? || n.block || !known_question?(n, as)

      return @edits[n] = -> { info_text(known_proc(n.receiver), n.name) } if as.empty? && (r = unwrap(n.receiver)).is_a?(Prism::LocalVariableReadNode) && known_proc(r)

      @used[ABOUT] = true
      i = INFOS.index(n.name)
      i = as[0].elements[0].value.then { |v| v.is_a?(Prism::TrueNode) ? 3 : v.is_a?(Prism::FalseNode) ? 4 : i } if as.any?
      @edits[n] = -> { asked(n) { |x| "#{ABOUT}(#{x})[#{i}]" } }
    end

    # 受け手が Proc なら block の文面、ほかの値なら、書いたままの呼び出し
    def asked(n)
      x = temp
      other = if method_names.include?(n.name) || code.match?(/\b(?:method|public_method|singleton_method)\b/n) then "#{x}.#{n.name}#{"(#{text(n.arguments)})" if n.arguments}"
              else "#{x}.nil? ? raise(NoMethodError, \"undefined method '#{n.name}' for nil\") : #{PREFIX}out_of_model(\"#{n.name} of a value that is not a Proc\")"
              end
      "(#{x} = #{text(n.receiver)}; #{x}.is_a?(Proc) ? #{yield(x)} : #{other})"
    end

    # 引数は、parameters の `lambda: true` など、文面に書いた値だけ
    def known_question?(n, as)
      return true if as.empty?
      return false unless n.name == :parameters && as.size == 1 && as[0].is_a?(Prism::KeywordHashNode) && as[0].elements.size == 1

      e = as[0].elements[0]
      e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "lambda" && [Prism::TrueNode, Prism::FalseNode, Prism::NilNode].any? { e.value.is_a?(_1) }
    end

    # 目印を渡されたときに返す、Proc の形
    def about(l)
      strict = Literal.new(l.node, true, l.value)
      loose = Literal.new(l.node, false, l.value)
      "[#{[*INFOS.map { info_text(l, _1) }, info_text(strict, :parameters), info_text(loose, :parameters)].join(", ")}]"
    end

    def gather(l, blocks, flow, mode)
      super
      return unless @used[ABOUT]

      was = @edits[l.node]
      said = about(l)
      @edits[l.node] = -> { answering(l.node, instance_exec(&was), said) }
    end

    # FormatPass・PackPass が足した関数の中か（整数だけを `>>`・`<<` でずらす）
    def counted?(n)
      d = enclosing(n, Prism::DefNode)
      !d.nil? && d.name.match?(/\A#{PREFIX}(?:format|pack|unpack)/)
    end

    # Proc の文面の、本体の先頭に、目印への答えを足す
    def answering(n, text, said)
      m = text.match(n.is_a?(Prism::LambdaNode) ? /\A->\((\w+)[^)]*\) (?:\{|do\b)/n : /\A(?:\{|do) \|(\w+)[^|]*\|/n) or raise GiveUp
      "#{m[0]} next(#{said}) if #{m[1]}.is_a?(Symbol);".b + m.post_match
    end

    # `f >> g` と `f << g`。どちらも Proc か Method だとわかるものだけ
    def composed(n, as)
      raise GiveUp if as.size != 1 || n.block || n.safe_navigation? || !callable?(n.receiver) || !callable?(as[0])

      @used[THEN] = true
      a, b = [n.receiver, as[0]].map { |e| -> { method_value?(e) ? method_text(e) : text(e) } }
      return @edits[n] = -> { "#{THEN}(#{instance_exec(&a)}, #{instance_exec(&b)})" } if n.name == :>>

      raise GiveUp unless read_only?(n.receiver) && read_only?(as[0])
      @edits[n] = -> { "#{THEN}(#{instance_exec(&b)}, #{instance_exec(&a)})" }
    end

    def callable?(e) = !known_proc(e).nil? || method_value?(e)

    # 文面に書いた Proc か、1度だけ代入した変数の Proc
    def known_proc(e)
      e = unwrap(e)
      return Literal.new(e, true, true) if e.is_a?(Prism::LambdaNode)
      return Literal.new(e.block, e.name == :lambda, true) if proc_maker?(e)

      fixed_proc(e)
    end

    # `method(:f)`・`o.method(:f)` か、1度だけそれを代入した変数
    def method_value?(e)
      e = unwrap(e)
      return e.name == :method && e.block.nil? && !e.safe_navigation? if e.is_a?(Prism::CallNode)
      return false unless e.is_a?(Prism::LocalVariableReadNode)

      ws = variables[scope_of(e)][e.name].grep_v(Prism::LocalVariableReadNode)
      ws.size == 1 && ws[0].is_a?(Prism::LocalVariableWriteNode) && ws[0].location.start_offset < e.location.start_offset && @parent[@parent[ws[0]]].equal?(scope_of(ws[0])) &&
        unwrap(ws[0].value).is_a?(Prism::CallNode) && method_value?(ws[0].value)
    end

    # Method の値を呼ぶ、値を1つの配列で受け取る Proc。curry はキーワードを最後の値にするので、curry が呼ぶなら、キーワードは来ない
    def method_text(e, curried: false)
      raise GiveUp if @mode == :pass && !curried

      m, t, b = temp, temp, temp
      said = "next([#{m}.arity, true, #{m}.parameters, #{m}.parameters, #{m}.parameters]) if #{t}.is_a?(Symbol); " if @used[ABOUT]
      "(#{m} = #{text(e)}; ->(#{t}#{", #{temp}" if @mode == :pass}#{", #{b}" if @takes_block}) { #{said}#{m}.call(*#{t}#{", &#{b}" if @takes_block}) })"
    end

    # `method(:f)` の f が、このファイルのメソッドか。instance_exec は block_argument が見る
    def named_method?(n, as)
      return true if %i[instance_exec instance_eval].include?(n.name)

      as.size == 1 && as[0].is_a?(Prism::SymbolNode) && n.name != :alias_method && @defs.key?(as[0].unescaped.to_sym) && !BUILTIN[as[0].unescaped.to_sym]
    end

    # 受け手が、いつも配列か文字列だと文面から言えるか
    def container?(r)
      r = unwrap(r)
      return true if kind_of(r) || r.is_a?(Prism::SelfNode)
      return true if r.is_a?(Prism::CallNode) && r.name == :<< && r.receiver && container?(r.receiver)

      writes = case r
               when Prism::InstanceVariableReadNode then /::InstanceVariable\w*(?:Write|Target)Node\z/
               when Prism::ConstantReadNode then /::Constant\w*(?:Write|Target)Node\z/
               when Prism::GlobalVariableReadNode then /::GlobalVariable\w*(?:Write|Target)Node\z/
               else return false
               end
      return false if code.match?(/\battr_(?:writer|accessor)\b|\binstance_variable_set\b/n)

      ws = @nodes.select { |w| w.class.name.match?(writes) && w.name == r.name }
      !ws.empty? && ws.all? { |w| w.respond_to?(:value) && (w.value.is_a?(Prism::ArrayNode) || w.value.is_a?(Prism::StringNode)) }
    end

    # 受け手が Proc なら、意味論の対象外で止める。Symbol も、名前が to_proc なら配列で受け取らない Proc ができるので、止める
    def hold(n)
      raise GiveUp if n.safe_navigation?

      @used[HELD] = true
      (@held ||= []) << n.receiver
    end

    # Proc を呼びうるところ
    def calling(n)
      case n
      when Prism::YieldNode then site(:yield, n)
      when Prism::CallNode
        return nil unless CALLS.include?(n.name) && n.receiver && !n.attribute_write?
        return nil if %i[[] === yield ()].include?(n.name) && (kind_of(n.receiver) || !maybe_proc?(n.receiver))

        site(:call, n)
      end
    end

    # 受け手が Proc かもしれないか
    def maybe_proc?(r)
      r = unwrap(r)
      return false if r.is_a?(Prism::SelfNode) || constant?(r) || r.is_a?(Prism::RangeNode) || r.is_a?(Prism::RegularExpressionNode) || r.is_a?(Prism::InterpolatedStringNode)
      return @nodes.grep(Prism::ConstantWriteNode).any? { |w| w.name == r.name } && !container?(r) if r.is_a?(Prism::ConstantReadNode)

      !container?(r)
    end

    # 自作のメソッドに渡す `&f` と、組み込みのメソッドに渡す `&f`
    def block_argument(c, blocks, mode, lits)
      return unless c.block.is_a?(Prism::BlockArgumentNode)

      e = c.block.expression or raise GiveUp
      return if c.is_a?(Prism::CallNode) && CALLS.include?(c.name) && @edits[c]

      # SendPass が名前ごとに分けた残り。どのメソッドに届くかわからない
      return @edits[c] = -> { "#{PREFIX}out_of_model(\"a send with & of a name that is not in the source\")" } if c.is_a?(Prism::CallNode) && SENDS.include?(c.name)

      # attr_reader のメソッドは、ブロックを使わない
      return @edits[c.block] = -> { "" } if c.is_a?(Prism::CallNode) && c.receiver && c.arguments.nil? && c.closing_loc && !@defs.key?(c.name) && !BUILTIN[c.name] && readers.include?(c.name) && seen_block?(e)

      owners = c.is_a?(Prism::CallNode) && owners_beside_core(c)
      own = c.is_a?(Prism::SuperNode) || (!owners && !core?(c))
      @used[BLOCK] = true if own && !e.is_a?(Prism::SymbolNode) && !seen_block?(e)
      return @edits[c.block] = -> { "&#{passed_text(e)}" } if own
      # 自作のメソッドに届くと、Symbol から作った、配列で受け取らない Proc が渡る
      raise GiveUp if owners && e.is_a?(Prism::SymbolNode)
      return called_symbol(c, e) if e.is_a?(Prism::SymbolNode)
      return @edits[c] = -> { passed_text(e) } if %i[proc].include?(c.name) && c.receiver.nil?
      raise GiveUp if heredocs_in?(c) || c.safe_navigation?

      if c.name == :instance_exec
        # 自作の instance_exec に届くと、まとめた配列がそのまま渡る
        raise GiveUp if @defs.key?(:instance_exec)

        *as, kh = c.arguments&.arguments || []
        as, kh = [*as, kh].compact, nil unless kh.is_a?(Prism::KeywordHashNode)
        raise GiveUp if as.any?(Prism::ForwardingArgumentsNode) || (kh && (mode != :pass || !splat_hash?(kh.elements)))

        return @edits[c] = lambda do
          extra = "#{", #{kh ? some_or_nil(hash_text(kh.elements)) : "nil"}" if mode == :pass}#{", nil" if blocks == :pass}"
          "#{"#{text(c.receiver)}." if c.receiver}instance_exec(#{as.any?(Prism::SplatNode) ? splat_array_text(as) : "[#{as.map { text(_1) }.join(", ")}]"}#{extra}, &#{passed_text(e)})"
        end
      end

      unused = UNUSED.include?(c.name) && c.receiver && !@odd_receivers
      n = unused ? 0 : core_count(c)
      raise GiveUp unless n.is_a?(Integer) || (n == :hash && c.receiver)
      # Hash のメソッドは、渡された lambda の引数の数を見て、値の渡し方を変えることがある。変わるのは2つ以上のときで、SendPass が Symbol と Hash から作る lambda の -2 と 1 では変わらない
      unsure = !unused && lits.any? { |l| l.lambda && !%W[#{PREFIX}symbol_proc #{PREFIX}to_proc].include?(enclosing(l.node, Prism::DefNode)&.name.to_s) } && c.receiver && kind_of(c.receiver) != :array && !%i[each_key each_value transform_values transform_keys].include?(c.name)

      tail = "#{", nil" if mode == :pass}#{", nil" if blocks == :pass}"
      block = lambda do |f, k|
        xs = Array.new(k) { temp }
        "{ #{"|#{xs.join(", ")}| " unless xs.empty?}#{f}.call([#{xs.join(", ")}]#{tail}) }"
      end
      @edits[c] = lambda do
        as = c.arguments&.arguments || []
        # 受け手・引数・ブロックの順に読む。ここでは受け手とブロックを先に読むので、引数は読むだけのもの
        raise GiveUp unless as.all? { read_only?(_1) }

        f, r = temp, temp
        args = as.empty? ? "" : "(#{render(as[0].location.start_offset, c.arguments.location.end_offset, as)})"
        head = "#{"#{r}." if c.receiver}#{c.name}#{args}"
        given = if unused then head
                elsif n == :hash then "(#{r}.is_a?(Hash) ? #{head} #{block.(f, 2)} : #{head} #{block.(f, 1)})"
                else "#{head} #{block.(f, n)}"
                end
        given = "(#{r}.is_a?(Hash) && #{f}.is_a?(Proc) ? #{PREFIX}out_of_model(\"a lambda given to a Hash\") : #{given})" if unsure
        # ブロックなしの then・tap は、書き換えの後の形がない
        bare = %i[then yield_self tap].include?(c.name) ? "#{PREFIX}out_of_model(\"#{c.name} without a block\")" : head
        given = "(#{f}.nil? ? #{bare} : #{given})" unless never_nil?(e)
        given = "(#{owners.map { |k| owned_by(r, k) }.join(" || ")} ? #{r}.#{c.name}(#{[args[1..-2], "&#{f}"].reject { _1.to_s.empty? }.join(", ")}) : #{given})" if owners
        "(#{"#{r} = #{text(c.receiver)}; " if c.receiver}#{f} = #{passed_text(e)}; #{given})"
      end
    end

    # 1度だけ代入した、Proc の変数か
    def never_nil?(e) = !fixed_proc(e).nil?

    # `&` で渡す値。nil と、このファイルの Proc だけ。Symbol や Method は、別の Proc になる
    def passed_text(e)
      raise GiveUp if e.is_a?(Prism::SymbolNode)

      seen_block?(e) ? text(e) : "#{BLOCK}(#{text(e)})"
    end

    # Proc に届くと、引数を配列にまとめて呼ぶことになる名前
    def asks_proc?(name) = CALLS.include?(name) || INFOS.include?(name) || %i[>> << curry to_proc].include?(name)

    # 組み込みのメソッドに渡した `&:call`。要素の Proc は、引数を配列で受け取る形になっている
    def called_symbol(c, e)
      return unless asks_proc?(e.unescaped.to_sym)
      raise GiveUp unless %w[call yield].include?(e.unescaped) && core_count(c) == 1

      @edits[c.block] = lambda do
        f = temp
        "{ |#{f}| #{f}.is_a?(Proc) ? #{f}.call([]#{", nil" if @mode == :pass}#{", nil" if @takes_block}) : #{f}.#{e.unescaped} }"
      end
    end

    # `&:odd?` の Proc
    def symbol_text(e)
      raise GiveUp if !e.unescaped.match?(/\A[a-z_]\w*[?!]?\z/) || asks_proc?(e.unescaped.to_sym)

      t = temp
      said = "next([-2, true, [[:req], [:rest]], [[:req], [:rest]], [[:req], [:rest]]]) if #{t}.is_a?(Symbol); " if @used[ABOUT]
      "->(#{t}#{", #{temp}" if @mode == :pass}#{", #{temp}" if @takes_block}) { #{said}#{PREFIX}out_of_model(\"Symbol#to_proc with other than one argument\") if #{t}.size != 1; #{t}[0].#{e.unescaped} }"
    end

    # 文面から、nil か、このファイルの Proc だとわかるもの
    def seen_block?(e) = e.is_a?(Prism::NilNode) || e.is_a?(Prism::LambdaNode) || proc_maker?(unwrap(e)) || never_nil?(e) || block_parameter?(e)

    # 代入し直さない `&b` の b
    def block_parameter?(e)
      e.is_a?(Prism::LocalVariableReadNode) && variables[scope_of(e)][e.name].grep_v(Prism::LocalVariableReadNode).then { |ws| ws.size == 1 && ws[0].is_a?(Prism::BlockParameterNode) }
    end

    # Proc でない受け手にも、同じ名前のメソッドがありうるか
    def other_calls?
      return @other_calls unless @other_calls.nil?

      @other_calls = @defs.key?(:call) || @defs.key?(:yield) || code.match?(/\b(?:method|public_method|singleton_method)\b|:call\b|["']call["']/n)
    end

    def packed_text(s, blocks, mode)
      c = s.node
      raise GiveUp if heredocs_in?(c) && s.kind != :yield && !c.block.is_a?(Prism::BlockNode)
      raise GiveUp if s.args.any?(Prism::ForwardingArgumentsNode)

      hash = s.keywords ? hash_text(s.keywords.elements) : nil
      packed = lambda do |values, h, b|
        [values, *(h || "nil" if mode == :pass), *(b || "nil" if blocks == :pass)].join(", ")
      end
      if s.kind == :yield
        values = s.n.nil? ? splat_array_text(s.args) : "[#{s.args.map { text(_1) }.join(", ")}]"
        return "yield(#{packed.(values, hash, nil)})"
      end

      b = c.block
      raise GiveUp if b.is_a?(Prism::BlockNode) && jumps?(b.body, Prism::BreakNode, Prism::RedoNode)
      block = b.nil? ? nil : b.is_a?(Prism::BlockNode) ? "proc #{text(b)}" : passed_text(b.expression)
      if !other_calls? && %i[call yield ()].include?(c.name) && (block.nil? || blocks == :pass || b.is_a?(Prism::BlockNode))
        values = s.n.nil? ? splat_array_text(s.args) : "[#{s.args.map { text(_1) }.join(", ")}]"
        return "#{text(c.receiver)}#{c.call_operator || "."}call(#{packed.(values, hash, block)})"
      end
      if c.safe_navigation?
        raise GiveUp unless read_only?(c.receiver)

        safe = "#{text(c.receiver)}.nil? ? nil : "
      end
      pre = []
      hold = lambda do |node, t|
        next t if read_only?(node)

        x = temp
        pre << "#{x} = #{t}"
        x
      end
      # 後ろの引数を読む間に、受け手の変数が変わりうる
      still = s.args.all? { read_only?(_1) } && (hash.nil? || s.keywords.elements.all? { |e| read_only?(e.value) }) && (block.nil? || b.is_a?(Prism::BlockNode) || read_only?(b.expression))
      r = still && read_only?(c.receiver) ? text(c.receiver) : (x = temp; pre << "#{x} = #{text(c.receiver)}"; x)
      if s.n.nil?
        x = temp
        pre << "#{x} = #{splat_array_text(s.args)}"
        values, plain = x, ["*#{x}"]
      else
        plain = s.args.map { |a| still ? text(a) : hold.(a, text(a)).then { |t| read_only?(a) && !constant?(a) ? (y = temp; pre << "#{y} = #{t}"; y) : t } }
        values = "[#{plain.join(", ")}]"
      end
      if hash
        x = temp
        pre << "#{x} = #{hash}"
        hash = x
      end
      if block
        x = temp
        pre << "#{x} = #{block}"
        block = x
      end
      name = c.name == :"()" || c.name == :yield && c.opening.nil? && c.message != "yield" ? "call" : c.name.to_s
      # キーワードを受け取る自作のメソッドがなければ、最後の引数の Hash にする
      accepts = code.match?(/\b(?:method|public_method|singleton_method)\b/n) || @defs.fetch(name.to_sym, []).any? { |d| keywords?(d) }
      also = accepts ? ["**#{hash}"] : s.surely_keyed? ? [hash] : nil if hash
      by_name = lambda do |more|
        case name
        when "[]" then block ? raise(GiveUp) : "#{r}[#{[*plain, *more].join(", ")}]"
        when "===" then plain.size == 1 && s.n && more.empty? && block.nil? ? "#{r} === #{plain[0]}" : "#{r}.===(#{[*plain, *more, *("&#{block}" if block)].join(", ")})"
        else "#{r}.#{name}(#{[*plain, *more, *("&#{block}" if block)].join(", ")})"
        end
      end
      other = if hash.nil? then by_name.([])
              elsif also then by_name.(also)
              else "(#{hash}.empty? ? #{by_name.([])} : #{by_name.([hash])})"
              end
      "(#{safe}#{"(" if safe}#{pre.map { "#{_1}; " }.join}#{r}.is_a?(Proc) ? #{r}.call(#{packed.(values, hash, block)}) : #{other})#{")" if safe}"
    end

    def keywords?(d) = !d.parameters.nil? && (!d.parameters.keywords.empty? || !d.parameters.keyword_rest.nil?)

    def helpers
      out = +""
      out << "def #{HELD}(x); #{PREFIX}out_of_model(\"a Proc called where the rewriting does not see it\") if x.is_a?(Proc) || x.is_a?(Symbol); x; end; " if @used[HELD]
      out << "def #{BLOCK}(f); return(f) if f.nil? || f.is_a?(Proc); #{"return(#{PREFIX}to_proc(f)) if f.is_a?(Symbol); " if code.include?("def #{PREFIX}to_proc(v);")}" \
             "raise(TypeError, \"no implicit conversion of \#{f.class} into Proc\") unless f.is_a?(Symbol) || f.is_a?(Hash) || f.is_a?(Method); #{PREFIX}out_of_model(\"& on a value that is not a Proc\"); end; " if @used[BLOCK]
      more = "#{", nil" if @mode == :pass}#{", b" if @takes_block}"
      ps = "#{", h" if @mode == :pass}#{", b" if @takes_block}"
      stop = "#{PREFIX}out_of_model(\"arity of a composed or curried Proc\") if t.is_a?(Symbol); " if @used[ABOUT]
      nils = "#{", nil" if @mode == :pass}#{", nil" if @takes_block}"
      out << "def #{ABOUT}(f); f.call(:#{ABOUT}#{nils}); end; " if @used[ABOUT]
      if @used[CURRY]
        # 数が合わない lambda の curry は、引数の並びから作った文面の例外になる。キーワード引数は、合わせて1つに数える。
        # curry した Proc に渡したキーワードは、Hash にして最後の値にする
        out << "def #{CURRY}(f, n); about = #{ABOUT}(f); kinds = about[2].map { |x| x[0] }; least = kinds.count { |k| k == :req }; most = least + kinds.count { |k| k == :opt }; " \
               "least += 1 if kinds.include?(:keyreq); most += 1 if [:keyreq, :key, :keyrest].any? { |k| kinds.include?(k) }; more = kinds.include?(:rest); n = #{CURRY}_count(n) unless n.nil?; n = (about[0] < 0 ? -about[0] - 1 : about[0]) if n.nil?; " \
               "raise(ArgumentError, \"wrong number of arguments (given \#{n}, expected \#{more ? \"\#{least}+\" : least == most ? least.to_s : \"\#{least}..\#{most}\"})\") if about[1] && (n < least || (!more && n > most)); " \
               "#{CURRY}_step(f, n, [], about[1]); end; " \
               "def #{CURRY}_count(n); raise(TypeError, \"no implicit conversion of \#{true == n || false == n ? n.inspect : n.class} into Integer\") if true == n || false == n || n.is_a?(String) || n.is_a?(Symbol) || n.is_a?(Array) || n.is_a?(Hash); " \
               "#{PREFIX}out_of_model(\"curry with a count that is not a small Integer\") unless (n.is_a?(Integer) || n.is_a?(Float)) && n.abs < 1000000; n.to_i; end; " \
               "def #{CURRY}_step(f, n, got, strict); ->(t#{ps}) { next([-1, strict, [[:rest]], [[:rest]], [[:rest]]]) if t.is_a?(Symbol); " \
               "a = got + t#{"; a = a + [h] unless h.nil? || h.empty?" if @mode == :pass}; a.size >= n ? f.call(a#{more}) : #{CURRY}_step(f, n, a, strict) }; end; "
      end
      out << "def #{THEN}(f, g); ->(t#{ps}) { #{stop}g.call([f.call(t#{ps})]#{", nil" if @mode == :pass}#{", nil" if @takes_block}) }; end; " if @used[THEN]
      out.b
    end
  end
end
