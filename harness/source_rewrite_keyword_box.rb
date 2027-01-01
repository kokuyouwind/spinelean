# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_builtin_keywords"
require_relative "source_rewrite_record_keywords"

# 呼び先が文面から決まらないキーワード引数（docs/decisions/2026-12-24-keyword-box.md・2026-12-27-argument-forms.md）。
module SourceRewrite
  # KeywordPass は、同じ名前の def がどれも同じキーワードを取り、呼ぶ側が全部見えているときに、キーワードをふつうの引数に並べ直す。そうでないとき
  # （名前を値にして呼ぶ、def ごとにキーワードが違う、組み込みのメソッドと同じ名前など）は、この段が読む。
  #
  # 呼ぶ側は、キーワードをまとめた目印のオブジェクトを最後の引数で渡す（`f(x, k: 1)` を `f(x, Keywords__sr_box.new({k: 1}))`）。その名前の def は、
  # キーワードを取らないものも、引数を `*a` で受け取り、目印があれば外してから、数とキーワードを CRuby と同じ順で確かめて、変数に入れる。
  class KeywordBoxPass < Pass
    include Prelude

    BOX = "Keywords#{PREFIX}box"
    LATE_HERE = "#{PREFIX}late_helpers; ".b
    # 文面が見えない呼び出しと、メソッドの引数の並びを調べるもの
    SEEN = /\b(?:ruby2_keywords|refine|eval|BasicObject|super_method|TracePoint|ObjectSpace)\b/n
    SHAPE = /\b(?:parameters|arity|curry|inspect|p)\b/n

    # キーワードがなくなると読めるようになる形があるので、書き換えたファイルだけ、前の段をもう一度使う
    def run
      out = super
      return out if out.b == @src

      # まだ定義されていないクラスと比べる手続きは、本体を書き終えて、使うとわかってから足す
      out = out.b.sub(LATE_HERE) { @late ? late_helpers : "" }
      [SuperPass, OperandPass, RestPass, SplatPass, BlockPass, ExplicitBlockPass].reduce(out) { |src, pass| pass.new(src, Prism.parse(src).value, @counter).run }
    end

    # 渡したキーワードが、ほかのメソッドにそのまま渡るもの
    HIDING = %i[call yield [] === >> << bind_call instance_exec class_exec module_exec define_method define_singleton_method curry enum_for to_enum
                raise fail exception clone each new then tap public_send send __send__].freeze

    # Ruby が、引数の数を調べてから呼ぶか、キーワードをつけて呼ぶもの
    CALLED = %i[respond_to? respond_to_missing? initialize_clone to_json].freeze

    # 組み込みのクラス・モジュールの関数の名前（`Time.now` など）。同じ名前の def があっても、受け手がそのクラスなら、目印を受け取れない
    CORE_FUNCTIONS = (CORE_NAMES & Object.constants).flat_map { |k| (c = Object.const_get(k)).is_a?(Module) ? c.singleton_methods(false) : [] }.uniq.to_h { [_1, true] }.freeze

    ACTING = [Prism::RescueModifierNode, Prism::BeginNode, Prism::BlockNode, Prism::LambdaNode, Prism::BlockArgumentNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::YieldNode].freeze

    private

    def direct_method?(a) = a.is_a?(Prism::LocalVariableWriteNode) && a.name == :"#{PREFIX}own"

    # 上の形の `K.instance_method(__sr_own = :f).bind_call(o, …)` の f
    def direct_name(n)
      return unless n.is_a?(Prism::CallNode) && n.name == :bind_call && (r = n.receiver).is_a?(Prism::CallNode) && r.name == :instance_method

      a = r.arguments&.arguments&.first
      a.value.unescaped.to_sym if direct_method?(a)
    end

    def plan
      defs = @nodes.grep(Prism::DefNode)
      return if defs.none? { keywords?(_1) || acting_default?(_1) } && splatted.empty? || helpers_redefined? || code.match?(SEEN)
      # MethodPass が書く `K.instance_method(__sr_own = :f)` は、`K#f` を直接呼ぶ形
      return if code.match?(SHAPE) && @nodes.grep(Prism::CallNode).any? { |n| %i[method instance_method public_method].include?(n.name) && !direct_method?(n.arguments&.arguments&.first) }

      @names = defs.select { keywords?(_1) || acting_default?(_1) }.map(&:name).uniq | splatted
      aliases
      return if @names.intersect?(CALLED) || (@names.include?(:write) && code.match?(/\$std(?:out|err)\s*=[^=]/n)) || (@names.include?(:deconstruct_keys) && @nodes.any?(Prism::InNode))
      return if redefined?
      @defs = defs.select { @names.include?(_1.name) }
      return unless @defs.all? { simple?(_1) } && @defs.all? { |d| d.name != :initialize || made_plainly?(d) }

      calls = @nodes.select { |n| boxed_call?(n) }
      return if calls.any? { heredocs_in?(_1) } || hidden_keywords?(calls)

      @defs.each { |d| @edits[d] = -> { def_text(d) } }
      calls.each { |c| @edits[c] = -> { call_text(c) } }
      # 目印にしない呼び出しに渡す、名前のない `**`
      @nodes.grep(Prism::AssocSplatNode).each { |e| @edits[e] = -> { "**#{PREFIX}kwrest" } if e.value.nil? && @defs.include?(enclosing(e, Prism::DefNode)) }
      # `super` だけの super は、キーワードも渡す
      @defs.each { |d| descendants(d).grep(Prism::ForwardingSuperNode).each { |s| @edits[s] = -> { forward_text(s, d) } if enclosing(s, Prism::DefNode).equal?(d) } }
      prepend_definitions { helpers }
    end

    # 既定値の式が、意味論の既定値には書けないことをするか（rescue・ブロック・lambda・インスタンス変数への代入・raise）。本体で値を入れる形なら書ける
    def acting_default?(d)
      (d.parameters&.optionals || []).any? do |o|
        [o.value, *descendants(o.value)].any? do |n|
          ACTING.any? { n.is_a?(_1) } || (n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[raise fail].include?(n.name))
        end
      end
    end

    # キーワードを取らない def のうち、`f(**h)` で呼ぶ名前。h が空なら何も渡さず、空でなければ Hash を1つ渡す
    def splatted
      @splatted ||= begin
        names = @nodes.grep(Prism::DefNode).map(&:name)
        @nodes.grep(Prism::CallNode).select { |n| (kh = n.arguments&.arguments&.last).is_a?(Prism::KeywordHashNode) && kh.elements.any?(Prism::AssocSplatNode) }
              .filter_map { |n| called_name(n) }.uniq & names
      end
    end

    def called_name(n)
      return n.name == :new && plain_new?(n) ? :initialize : n.name unless %i[send __send__ public_send].include?(n.name)

      a = n.arguments.arguments[0]
      a.unescaped.to_sym if a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)
    end

    def plain_new?(n) = !n.receiver.is_a?(Prism::ConstantReadNode) || plain_initialize?(n.receiver.name)

    def keywords?(d) = d.parameters && (!d.parameters.keywords.empty? || !d.parameters.keyword_rest.nil?)

    # `alias g f` の g も、同じ def を呼ぶ
    def aliases
      pairs = @nodes.grep(Prism::AliasMethodNode).filter_map { |a| [a.new_name.unescaped.to_sym, a.old_name.unescaped.to_sym] if a.new_name.is_a?(Prism::SymbolNode) && a.old_name.is_a?(Prism::SymbolNode) }
      pairs += @nodes.grep(Prism::CallNode).select { |n| n.name == :alias_method }.filter_map do |n|
        as = n.arguments&.arguments || []
        as.map { _1.unescaped.to_sym } if as.size == 2 && as.all? { _1.is_a?(Prism::SymbolNode) || _1.is_a?(Prism::StringNode) }
      end
      changed = true
      raise GiveUp if pairs.any? { |a, b| BUILTIN[b] && (@names.include?(a) || @names.include?(b)) }
      while changed
        more = pairs.select { |a, b| @names.include?(a) != @names.include?(b) }.flatten.uniq - @names
        @names += more
        changed = !more.empty?
      end
    end

    def simple?(d)
      p = d.parameters
      return true if p.nil?

      return false if descendants(d).any? { |x| x.is_a?(Prism::CallNode) && %i[binding local_variables].include?(x.name) }

      names = [*p.requireds, *p.optionals, p.rest, *p.posts, *p.keywords, p.keyword_rest].compact
      (p.requireds + p.posts).all?(Prism::RequiredParameterNode) && (p.rest.nil? || p.rest.is_a?(Prism::RestParameterNode)) &&
        !heredocs_in?(p) &&
        names.reject { _1.is_a?(Prism::ForwardingParameterNode) || _1.is_a?(Prism::NoKeywordsParameterNode) }.filter_map(&:name).then { _1.uniq.size == _1.size } && p.keywords.none? { KeywordPass::RESERVED.include?(_1.name) }
    end

    # 同じ名前を define_method で定義するか、メソッドの値で定義するか
    def redefined?
      @nodes.grep(Prism::CallNode).any? do |n|
        next false unless n.is_a?(Prism::CallNode) && %i[define_method define_singleton_method].include?(n.name)

        as = n.arguments&.arguments || []
        as.size != 1 || n.block.is_a?(Prism::BlockArgumentNode) || !as[0].respond_to?(:unescaped) || @names.include?(as[0].unescaped.to_sym)
      end
    end

    # attr_reader・Struct のメンバーなど、`def` のほかの作り方で定義した名前（空の目印を渡すと、数が合わなくなる）
    def reader_names
      @reader_names ||= @nodes.grep(Prism::CallNode).select { |n| (%i[attr attr_reader attr_accessor].include?(n.name) || (n.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data].include?(n.receiver.name))) }
                              .flat_map { _1.arguments&.arguments || [] }.select { _1.is_a?(Prism::SymbolNode) || _1.is_a?(Prism::StringNode) }.to_h { [_1.unescaped.to_sym, true] }
    end

    # initialize を持つクラスの new が、引数をそのまま渡すか（Struct と Data は、引数を並べ直す）
    def made_plainly?(d)
      name = owner_class(d)&.name
      seen = []
      while classes[name] && !seen.include?(name)
        seen << name
        s = classes[name][0].superclass
        return true if s.nil?
        return false unless s.is_a?(Prism::ConstantReadNode)

        name = s.name
      end
      CORE_NAMES.include?(name) && !%i[Struct Data].include?(name)
    end

    # 目印で渡す呼び出しか。キーワードがなければ、書いたままで同じ
    def boxed_call?(n)
      as = n.arguments&.arguments if n.is_a?(Prism::CallNode) || n.is_a?(Prism::SuperNode)
      return true if as && as.last.is_a?(Prism::ForwardingArgumentsNode)
      return false unless as && as.last.is_a?(Prism::KeywordHashNode)
      return @names.include?(enclosing(n, Prism::DefNode)&.name) if n.is_a?(Prism::SuperNode)
      return true if @names.include?(n.name) || @names.include?(direct_name(n))
      return @names.include?(:initialize) && !record_call?(n, as) if n.name == :new
      return false unless %i[send __send__ public_send].include?(n.name)

      a = as[0]
      !(a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) || @names.include?(a.unescaped.to_sym)
    end

    # キーワードを、文面から呼び先のわからない呼び方で渡すもの。目印にしないと、書き換えた def に届いたときに読み違える
    def hidden_keywords?(calls)
      @nodes.of(Prism::YieldNode, Prism::SuperNode, Prism::CallNode).any? do |n|
        next false unless n.arguments&.arguments&.last.is_a?(Prism::KeywordHashNode) && calls.none? { _1.equal?(n) }

        case n
        when Prism::YieldNode then method_values?
        when Prism::SuperNode then enclosing(n, Prism::DefNode).nil?
        else hidden_call?(n)
        end
      end
    end

    def hidden_call?(n)
      return true if @names.include?(:each) && Enumerable.method_defined?(n.name)

      case n.name
      # Proc の本体は def でないので、Method の値か、名前から作った Proc でなければ、書き換えた def に届かない
      when :call, :yield, :[], :===, :>>, :<<, :curry, :then, :tap, :instance_exec, :class_exec, :module_exec, :define_method, :define_singleton_method then method_values?
      when :new, :raise, :fail, :exception then @names.intersect?(%i[initialize new exception]) && !(n.name == :new && record_call?(n, n.arguments.arguments))
      when :clone, :each then false
      when :send, :__send__, :public_send, :to_enum, :enum_for
        a = n.arguments.arguments[0]
        !(a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) || @names.include?(a.unescaped.to_sym)
      else HIDING.include?(n.name)
      end
    end

    # メソッドを値にするか、その名前の Symbol を値にする（Proc にして呼べば、その def が動く）
    def method_values?
      return @method_values unless @method_values.nil?

      @method_values = code.match?(/\b(?:method|instance_method|public_method|public_instance_method|singleton_method|to_proc|method_missing|to_sym|intern|define_method)\b/n) ||
                       @nodes.any?(Prism::InterpolatedSymbolNode) ||
                       @nodes.grep(Prism::SymbolNode).any? { |s| @names.include?(s.unescaped.to_sym) && !@parent[s].is_a?(Prism::AssocNode) }
    end

    # super の行き先が、このファイルの def だと決まるか。上のクラスか、入れたモジュールに、同じ名前の def がある
    def super_in_file?(n)
      d = enclosing(n, Prism::DefNode)
      c = d && owner_class(d)
      return false if c.nil?

      own = singleton_def?(d)
      seen = []
      name = c.name
      while classes[name] && !seen.include?(name)
        seen << name
        return true if name != c.name && defined_in?(name, d.name, own)
        return true if !own && included(name).any? { |m| defined_in?(m, d.name, false) }

        s = classes[name][0].superclass
        name = s.is_a?(Prism::ConstantReadNode) ? s.name : nil
      end
      false
    end

    # super の行き先は、このファイルの def か、なければ NoMethodError だと決まる名前か
    def lost_super?(name) = !name.nil? && !BUILTIN[name] && !reader_names[name] && @nodes.grep(Prism::DefNode).none? { _1.name == :method_missing }

    def defined_in?(name, method, own)
      @defs.any? { |d| d.name == method && singleton_def?(d) == own && enclosing(d, Prism::ClassNode, Prism::ModuleNode)&.name == name && unconditional?(d) }
    end

    # クラス name の本体の `include M`
    def included(name)
      @nodes.grep(Prism::CallNode).select { |n| n.name == :include && n.receiver.nil? && enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.name == name }
            .flat_map { _1.arguments&.arguments || [] }.grep(Prism::ConstantReadNode).map(&:name)
    end

    def call_text(c)
      as = c.arguments.arguments
      front = as[0..-2].map { text(_1) }
      # `**o` だけなら、組がないことがある（受け取る側が、空の目印を何も渡さないのと同じに扱う）
      if as.last.is_a?(Prism::ForwardingArgumentsNode)
        front << "*#{PREFIX}rest"
        hash, some = "#{PREFIX}kwrest", false
      else
        hash, some = hash_text(as.last.elements), as.last.elements.any?(Prism::AssocNode)
      end
      boxed = [*front, "#{BOX}.new(#{hash})"]
      unless c.is_a?(Prism::CallNode)
        raise GiveUp unless super_in_file?(c) || lost_super?(enclosing(c, Prism::DefNode)&.name)

        return call(c, nil, boxed)
      end

      return call(c, text(c.receiver), boxed) if direct_name(c)

      dynamic = %i[send __send__ public_send].include?(c.name)
      raise GiveUp if dynamic && (as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::ForwardingArgumentsNode))
      raise GiveUp if c.attribute_write? || (c.message_loc.nil? && c.name != :call)
      return call(c, c.receiver && text(c.receiver), boxed) if @names.include?(c.name) && !BUILTIN[c.name] && !CORE_FUNCTIONS[c.name] && !reader_names[c.name]

      pre = []
      recv = if c.receiver.nil? then nil
             elsif c.receiver.is_a?(Prism::SelfNode) || c.receiver.is_a?(Prism::ConstantReadNode) || c.receiver.is_a?(Prism::LocalVariableReadNode) then text(c.receiver)
             else
               t = temp
               pre << "#{t} = #{text(c.receiver)}"
               t
             end
      # 引数を2か所に書くか、Hash を先に読むので、読むだけでないものは先に変数へ入れる
      bound = as.any? { |a| !a.is_a?(Prism::ForwardingArgumentsNode) && !(a.is_a?(Prism::KeywordHashNode) ? a.elements.all? { read_only?(_1.value) } : read_only?(a.is_a?(Prism::SplatNode) ? a.expression : a)) }
      if bound && c.receiver.is_a?(Prism::LocalVariableReadNode) && rebound?(c.receiver.name, c)
        t = temp
        pre << "#{t} = #{recv}"
        recv = t
      end
      name = nil
      if dynamic && !read_only?(as[0])
        name = temp
        pre << "#{name} = #{front[0]}"
        front[0] = name
        boxed[0] = name
      end
      known = if c.name != :new && !dynamic && !@names.include?(c.name) then "false"
              elsif c.name == :new then new_known(c, recv)
              else own_receiver(c, dynamic ? as[0] : c.name, recv, name)
              end
      raise GiveUp if c.safe_navigation? && known != "true"
      # `&o` の o.to_proc は、Hash を作る前に動く。`k: v` の値はもう読んであるので、`**h` の h を変えるときだけ違って見える
      raise GiveUp if known != "true" && (as.last.is_a?(Prism::ForwardingArgumentsNode) || as.last.elements.any?(Prism::AssocSplatNode)) && c.block.is_a?(Prism::BlockArgumentNode) && (code.include?("to_proc") || !(c.block.expression.is_a?(Prism::SymbolNode) || read_only?(c.block.expression)))
      return pre.empty? ? call(c, recv, boxed) : "(#{pre.join("; ")}; #{call(c, recv, boxed)})" if known == "true"

      if bound
        front = front.map do |a|
          t = temp
          star = a.start_with?("*")
          pre << "#{t} = #{star ? "[#{a}]" : a}"
          "#{"*" if star}#{t}"
        end
        if some
          t = temp
          pre << "#{t} = #{hash}"
          hash = t
        end
        boxed = [*front, "#{BOX}.new(#{hash})"]
      end
      body = builtin_call(c, recv, front, hash, some)
      body = "(#{known} ? #{call(c, recv, boxed)} : #{body})" unless known == "false"
      pre.empty? ? body : "(#{pre.join("; ")}; #{body})"
    end

    # 引数を先に読む間に、変数 name が変わりうるか
    def rebound?(name, c)
      @nodes.any? do |x|
        x.class.name.match?(/LocalVariable\w*(?:Write|Target)/) && x.name == name &&
          (enclosing(x, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode).then { |s| s && !s.is_a?(Prism::DefNode) } || descendants(c).any? { |d| d.equal?(x) })
      end
    end

    # 受け手がこのファイルのクラスの値でないとき。呼び先が、キーワードを最後の引数の Hash として受け取るなら、そう書く
    def builtin_call(c, recv, front, hash, some)
      takes = BuiltinKeywordPass.own_target?(c.name) && (BUILTIN[c.name] || @nodes.grep(Prism::DefNode).any? { _1.name == c.name }) && !(c.name == :merge && code.match?(/\bSet\b|\bto_set\b/n)) &&
              !core_function?(c.receiver, c.name)
      return new_call(c, recv, front, hash, some) if c.name == :new

      refused = "#{PREFIX}out_of_model(\"keyword arguments to #{c.name} of another class\")"
      if some
        return call(c, recv, [*front, hash]) if takes

        r = temp
        missing = missing_on_core(c.name, r) unless c.receiver.nil? || !quiet_block?(c.block)
        core = core_arm(c, recv, front, t = temp)
        return "(#{r} = #{recv}; #{[*front.map { |a| a.start_with?("*") ? "[#{a}]" : a }, "#{t} = #{hash}"].join("; ")}; #{missing}#{core || refused})" if missing

        return core ? "(#{t} = #{hash}; #{core})" : refused
      end
      h = temp
      refused = core_arm(c, recv, front, h) || refused
      # `**h` が空でも、必須でない引数を持つ Proc は、1つの配列を分けない
      t = temp if %i[call yield === []].include?(c.name) && recv && unsplit_procs?
      whole = "#{t} = [#{front.join(", ")}]; #{PREFIX}out_of_model(\"an empty **h and one array given to a proc\") if #{t}.size == 1 && #{t}[0].is_a?(Array) && #{recv}.is_a?(Proc); " if t
      plain = call(c, recv, front)
      "((#{h} = #{hash}).empty? ? #{whole ? "(#{whole}#{plain})" : plain} : #{takes ? call(c, recv, [*front, h]) : refused})"
    end

    # キーワードを取る組み込みのメソッドで、キーワードを並べた Hash h を見て呼べるもの。`xs.pack(f, buffer: b)` と、数の `step(by: s, to: e)`
    def core_arm(c, recv, front, h)
      return if recv.nil? || front.any? { _1.start_with?("*") }

      other = "#{PREFIX}out_of_model(\"keyword arguments to #{c.name} of another class\")"
      case c.name
      when :step
        return if front.any? || c.block.is_a?(Prism::BlockArgumentNode)

        go = ->(*ks) { call(c, recv, ks.flat_map { |k| [":#{k}", "#{h}[:#{k}]"] }).sub(".step(", ".#{BuiltinKeywordPass::STEP}(") }
        x = temp
        "(#{recv}.is_a?(Numeric) ? ((#{x} = #{h}.keys - [:to, :by]).any? ? raise(ArgumentError, \"unknown keyword\#{\"s\" if #{x}.size > 1}: \#{#{x}.map { |k| k.inspect }.join(\", \")}\") : " \
          "#{h}.size == 2 ? #{go.(:to, :by)} : #{h}.key?(:to) ? #{go.(:to)} : #{go.(:by)}) : #{other})"
      end
    end

    # 必須の引数だけでない、lambda でないブロックがあるか
    def unsplit_procs?
      @nodes.grep(Prism::BlockNode).any? do |b|
        b.parameters.is_a?(Prism::BlockParametersNode) && (p = b.parameters.parameters) && !p.compact_child_nodes.all? { |x| x.is_a?(Prism::RequiredParameterNode) || x.is_a?(Prism::MultiTargetNode) || x.is_a?(Prism::ImplicitRestNode) }
      end
    end

    # キーワードを取る initialize に届かない `k.new(…, k: v)`。キーワードを取らない initialize と、値を順に取る Struct は、Hash を最後の引数で受け取る
    def new_call(c, recv, front, hash, some)
      takes = hash_takers(c, recv, front)
      refused = "#{PREFIX}out_of_model(\"keyword arguments to new of another class\")"
      arms = lambda do |h|
        c.receiver.is_a?(Prism::ConstantReadNode) || c.block || recv.nil? || front.any? { _1.start_with?("*") } ? "" : RecordKeywords.arms(@root, @nodes, recv, front, h, c)
      end
      given = ->(h) { takes == "true" ? call(c, recv, [*front, h]) : takes == "false" ? "(#{arms.(h)}#{refused})" : "(#{takes} ? #{call(c, recv, [*front, h])} : #{arms.(h)}#{refused})" }
      if some
        return given.(hash) if arms.("h").empty?

        t = temp
        return "(#{t} = #{hash}; #{given.(t)})"
      end
      h = temp
      "((#{h} = #{hash}).empty? ? #{call(c, recv, front)} : #{given.(h)})"
    end

    # new に渡したキーワードを、Hash として受け取るクラスか。クラスが文面から決まらなければ、動かすときに調べる式
    def hash_takers(c, recv, front)
      r = c.receiver
      return (plain_initialize?(r.name) || (listed_struct?(r.name) && front.any? && front.none? { _1.start_with?("*") })).to_s if r.is_a?(Prism::ConstantReadNode)

      ks = classes.keys.select { |k| plain_initialize?(k) && !own_initialize?(k) }
      ks += records(:Struct).keys.select { |k| listed_struct?(k) } if front.any? && front.none? { _1.start_with?("*") }
      class_test(ks, recv || "self", c) || "false"
    end

    # トップレベルで1度だけ `K = Struct.new(…)`・`K = Data.define(…)` としたクラスの、名前と代入。base は :Struct か :Data
    def records(base)
      (@records ||= {})[base] ||= begin
        made = @root.statements.body.grep(Prism::ConstantWriteNode).select { |w| (v = w.value).is_a?(Prism::CallNode) && v.receiver.is_a?(Prism::ConstantReadNode) && v.receiver.name == base && v.name == (base == :Struct ? :new : :define) }
        made.select { |w| @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode).one? { |n| (n.is_a?(Prism::ConstantWriteNode) || n.is_a?(Prism::ClassNode)) && n.name == w.name } }.to_h { [_1.name, _1] }
      end
    end

    # メンバーの名前だけを並べた Struct（キーワードだけを渡すとメンバーの値になるので、ほかの引数があるときに使う）
    def listed_struct?(name) = (v = records(:Struct)[name]&.value) && v.block.nil? && (v.arguments&.arguments || []).then { |as| as.any? && as.all?(Prism::SymbolNode) }

    # Data の `K.new(a: 1)` と、`**h` のない Struct の `K.new(…, a: 1)`。このファイルの initialize には届かない
    def record_call?(n, as)
      r = n.receiver
      r.is_a?(Prism::ConstantReadNode) && !!(records(:Data)[r.name]&.then { _1.value.block.nil? } || (listed_struct?(r.name) && as.last.elements.none?(Prism::AssocSplatNode)))
    end

    # 値 r が、そのメソッドのない組み込みのクラスの値なら NoMethodError にする `条件 ? raise(…) : `
    def missing_on_core(name, r)
      return nil if Object.method_defined?(name) || Object.private_method_defined?(name) || !LacksPass.tells?(@src)
      return nil if @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == name && !(o = owner_class(d)) || o && CORE_NAMES.include?(o.name) }

      kinds = %i[Integer Float String Symbol Array Hash NilClass].reject { |k| Object.const_get(k).method_defined?(name) || classes.key?(k) }
      return nil if kinds.empty?

      "#{kinds.map { |k| "#{r}.instance_of?(#{k})" }.join(" || ")} ? raise(NoMethodError, \"undefined method '#{name}' for \#{#{r}.nil? ? \"nil\" : \"an instance of \#{#{r}.class}\"}\") : "
    end

    # クラス name の new が、このファイルの、キーワードを取らない initialize を呼ぶか
    def plain_initialize?(name)
      while classes[name]
        return false if @defs&.any? { |d| d.name == :initialize && keywords?(d) && owner_class(d)&.name == name }
        return true if @nodes.grep(Prism::DefNode).any? { |d| d.name == :initialize && d.receiver.nil? && owner_class(d)&.name == name }

        s = classes[name][0].superclass
        name = s.respond_to?(:name) ? s.name : nil
      end
      false
    end

    def call(c, recv, args)
      b = c.block
      args += [text(b)] if b.is_a?(Prism::BlockArgumentNode)
      args += ["&#{PREFIX}blk"] if c.arguments&.arguments&.last.is_a?(Prism::ForwardingArgumentsNode)
      return "#{recv || raise(GiveUp)}[#{args.join(", ")}]".b if c.is_a?(Prism::CallNode) && c.name == :[] && c.call_operator_loc.nil? && b.nil?

      head = c.is_a?(Prism::SuperNode) ? "super" : "#{"#{recv}#{c.call_operator_loc.slice}" if recv}#{c.message_loc&.slice}"
      "#{head}(#{args.join(", ")})#{" #{text(b)}" if b.is_a?(Prism::BlockNode)}".b
    end

    # 受け手 recv の `new` が、このファイルの initialize を呼ぶか
    def new_known(c, recv)
      made = classes.keys.select { |k| own_initialize?(k) }
      if c.receiver.is_a?(Prism::ConstantReadNode)
        return "true" if made.include?(c.receiver.name)
        return "false" if classes.key?(c.receiver.name) || CORE_NAMES.include?(c.receiver.name)
      end
      class_test(made, recv || "self", c) || "false"
    end

    def classes = @class_nodes ||= @nodes.grep(Prism::ClassNode).select { _1.constant_path.is_a?(Prism::ConstantReadNode) }.group_by(&:name)

    def own_initialize?(name, seen = [])
      return false if seen.include?(name) || !classes[name]
      return true if @defs.any? { |d| d.name == :initialize && owner_class(d)&.name == name }

      # モジュールの initialize は、どのクラスに入るかを決めない
      raise GiveUp if @defs.any? { |d| d.name == :initialize && owner_class(d).nil? }

      classes[name].any? { |c| c.superclass.respond_to?(:name) && own_initialize?(c.superclass.name, seen + [name]) }
    end

    # 受け手が、この名前の def を持つクラスの値か。name がノードなら、実行時に決まる名前
    # bound は、その名前を先に入れる変数
    def own_receiver(c, name, recv, bound = nil)
      one = name.is_a?(Symbol) ? name : name.is_a?(Prism::SymbolNode) || name.is_a?(Prism::StringNode) ? name.unescaped.to_sym : nil
      targets = one ? [one] : @names
      tests = targets.flat_map { |m| @defs.select { _1.name == m }.map { |d| owner_test(c, d, recv || "self") } }.compact.uniq
      # `M.f(k: 1)` の M の関数
      return "true" if one && tests.include?(:own)
      return "false" if one && core_function?(c.receiver, one)

      # いちばん外側の def は、組み込みのクラスの同じ名前のメソッドに隠れる
      if tests.delete("true")
        return one ? "true" : "[#{@names.map(&:inspect).join(", ")}].include?(#{bound || text(name)}.to_sym)" if recv.nil? || recv == "self" || targets.none? { BUILTIN[_1] }
      end
      return "false" if tests.empty?

      test = tests.join(" || ")
      one ? "(#{test})" : "([#{@names.map(&:inspect).join(", ")}].include?(#{bound || text(name)}.to_sym) && (#{test}))"
    end

    # r が、このファイルで開き直さない組み込みのクラス・モジュールで、その関数 name を持つか
    def core_function?(r, name)
      r.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(r.name) && Object.const_defined?(r.name) && Object.const_get(r.name).singleton_methods(false).include?(name) &&
        @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).none? { _1.name == r.name } && !redefined_function?(r.name, name)
    end

    # `def Math.sqrt` のように、組み込みの関数を定義し直すか
    def redefined_function?(owner, name) = @nodes.grep(Prism::DefNode).any? { |d| d.name == name && d.receiver.is_a?(Prism::ConstantReadNode) && d.receiver.name == owner }

    def owner_test(call, d, recv)
      raise GiveUp if d.receiver && !d.receiver.is_a?(Prism::SelfNode)

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::SingletonClassNode, Prism::DefNode)
      return "true" if c.nil?
      raise GiveUp unless (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.constant_path.is_a?(Prism::ConstantReadNode)
      return nil if d.receiver.nil? && unrelated?(call, c)
      return object_test(c, recv, call) if d.receiver.nil?

      below = subclasses(c.name)
      return below.include?(call.receiver.name) ? :own : nil if call.receiver.is_a?(Prism::ConstantReadNode) && classes_and_modules.include?(call.receiver.name) && recv == call.receiver.name.to_s

      class_test(below, recv, call)
    end

    # name のクラスと、それを継承したクラス
    def subclasses(name)
      classes.each_with_object([name]) { |(k, ns), below| below << k if ns.any? { |x| x.superclass.respond_to?(:name) && below.include?(x.superclass.name) } }
    end

    # self を呼ぶ call が、クラス c と親子でないクラスのメソッドの中にあるか
    def unrelated?(call, c)
      return false unless c.is_a?(Prism::ClassNode) && call.is_a?(Prism::CallNode) && (call.receiver.nil? || call.receiver.is_a?(Prism::SelfNode))

      scope = enclosing(call, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      return false unless scope.is_a?(Prism::DefNode) && scope.receiver.nil?

      here = enclosing(scope, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      here.is_a?(Prism::ClassNode) && [here.name, c.name].all? { classes_and_modules.include?(_1) } && !subclasses(c.name).include?(here.name) && !subclasses(here.name).include?(c.name)
    end

    # トップレベルで定義し、ほかの値を代入しない名前
    def classes_and_modules
      @classes_and_modules ||= @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| @parent[@parent[n]].is_a?(Prism::ProgramNode) }.map(&:name) -
                               @nodes.of(Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode).map(&:name)
    end

    # 値 recv が、names のどれかのクラスそのものか。call が動くときに1つも定義されていなければ nil。まだ定義されていないかもしれない
    # クラスは、定数を読めないので名前で比べる
    def class_test(names, recv, call)
      early, late = visible(names, call)
      return if early.empty? && late.empty?
      return "[#{early.join(", ")}].include?(#{recv})" if late.empty?

      own_shape?
      @late = true
      "#{PREFIX}box_class(#{recv}, [#{(early + late).map { |k| "\"#{k}\"" }.join(", ")}])"
    end

    # 値 recv が、クラス（モジュール）c のオブジェクトか
    def object_test(c, recv, call)
      early, late = visible([c.name], call)
      return if early.empty? && late.empty?
      return "#{recv}.is_a?(#{c.name})" if late.empty?

      own_shape?
      # 後から足すモジュールは、どのクラスに入るかを数えない
      raise GiveUp if c.is_a?(Prism::ModuleNode) || code.match?(/\bClass\.new\b/n)

      @late = true
      "#{PREFIX}box_object(#{recv}, [#{subclasses(c.name).map { |k| "\"#{k}\"" }.join(", ")}])"
    end

    # クラスの名前を、このファイルが変えるか
    def own_shape?
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| d.name == :class || (d.name == :to_s && singleton_def?(d)) }
    end

    # names を、call が動くときにもう定義されているものと、まだかもしれないものに分ける。決して定義されていないものは除く
    def visible(names, call)
      at = names.to_h { |k| [k, defined_at(k)] }
      early = names.select { at[_1] < call.location.start_offset }
      late = names - early
      here = enclosing(call, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      return [early, []] if late.empty? || here.nil?

      # メソッドの中の呼び出しは、最後のクラスの定義より前には動かないことがある
      last = late.map { at[_1] }.max
      settled = here.is_a?(Prism::DefNode) && @root.statements.body.take_while { _1.location.start_offset < last }.all? { defines_only?(_1) }
      settled ? [names, []] : [early, late]
    end

    # トップレベルで name を定義するところ
    def defined_at(name)
      ns = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { _1.name == name }
      raise GiveUp if ns.any? { !@parent[@parent[_1]].is_a?(Prism::ProgramNode) }

      [*ns, *records(:Struct)[name]].map { _1.location.start_offset }.min
    end

    # `super` だけの super は、引数の変数のいまの値を渡す
    def forward_text(s, d)
      p = d.parameters
      args = p ? [*(p.requireds + p.optionals).map { _1.name.to_s }, *("*#{rest_name(p)}" if rest?(p)), *p.posts.map { _1.name.to_s }] : []
      if keywords?(d)
        raise GiveUp unless super_in_file?(s) || lost_super?(d.name)

        pairs = "{#{p.keywords.map { "#{_1.name}: #{_1.name}" }.join(", ")}}"
        args << "#{BOX}.new(#{pairs}#{".merge(#{kwrest_name(p)})" if kwrest?(p)})"
      end
      "super(#{args.join(", ")})#{" #{text(s.block)}" if s.block}".b
    end

    # `...` は、`*r, **o, &b` と同じ
    def all?(p) = p&.keyword_rest.is_a?(Prism::ForwardingParameterNode)
    def rest?(p) = !p.nil? && (!p.rest.nil? || all?(p))
    def kwrest?(p) = !p.nil? && (p.keyword_rest.is_a?(Prism::KeywordRestParameterNode) || all?(p))
    def rest_name(p) = p.rest&.name || "#{PREFIX}rest"
    def kwrest_name(p) = (p.keyword_rest.name unless all?(p)) || "#{PREFIX}kwrest"

    def def_text(d)
      p = d.parameters
      # `method_missing(name, …)` の name は、いつもある
      first = d.name == :method_missing && p&.requireds&.any? ? p.requireds.first.name.to_s : nil
      a, k = "#{PREFIX}args", "#{PREFIX}keys"
      req = (p&.requireds || []).drop(first ? 1 : 0).map(&:name)
      opt = p&.optionals || []
      posts = (p&.posts || []).map(&:name)
      kws = p&.keywords || []
      min = req.size + posts.size
      max = rest?(p) ? -1 : min + opt.size
      pre = []
      pre << (keywords?(d) ? "#{k} = #{PREFIX}keywords(#{a})" : "#{PREFIX}positional(#{a})")
      pre << "raise(ArgumentError, \"no keywords accepted\") unless #{k}.empty?" if p&.keyword_rest.is_a?(Prism::NoKeywordsParameterNode)
      needed = kws.grep(Prism::RequiredKeywordParameterNode).map(&:name)
      extra = first ? 1 : 0
      pre << "#{PREFIX}arity(#{a}.size + #{extra}, #{min + extra}, #{max.negative? ? -1 : max + extra}, #{needed.empty? ? "\"\"" : "\"; required keyword#{"s" if needed.size > 1}: #{needed.join(", ")}\""})".sub(".size + 0", ".size")
      if keywords?(d)
        pre << "#{PREFIX}missing([#{needed.map(&:inspect).join(", ")}] - #{k}.keys, \"missing\")" unless needed.empty?
        pre << "#{PREFIX}missing(#{k}.keys - [#{kws.map { _1.name.inspect }.join(", ")}], \"unknown\")" unless kwrest?(p) || p.keyword_rest
      end
      req.each_with_index { |n, i| pre << "#{n} = #{a}[#{i}]" }
      posts.each_with_index { |n, i| pre << "#{n} = #{a}[#{a}.size - #{posts.size - i}]" }
      opt.each_with_index { |o, i| pre << "#{o.name} = #{a}.size > #{min + i} ? #{a}[#{req.size + i}] : (#{text(o.value)})" }
      pre << "#{rest_name(p)} = #{a}.size > #{min + opt.size} ? #{a}[#{req.size + opt.size}, #{a}.size - #{min + opt.size}] : []" if rest?(p)
      kws.each do |w|
        n = w.name
        pre << "#{n} = #{w.is_a?(Prism::RequiredKeywordParameterNode) ? "#{k}[:#{n}]" : "#{k}.key?(:#{n}) ? #{k}[:#{n}] : (#{text(w.value)})"}"
      end
      pre << "#{kwrest_name(p)} = #{kws.empty? ? k : "#{k}.reject { |k, _| [#{kws.map { _1.name.inspect }.join(", ")}].include?(k) }"}" if kwrest?(p)
      list = [first, "*#{a}", (text(p.block) if p&.block), ("&#{PREFIX}blk" if all?(p))].compact
      p ? rebuilt_def(d, list, pre) : bare_def(d, list, pre)
    end

    # 引数を書いていない def
    def bare_def(d, list, pre)
      at = (d.rparen_loc || d.name_loc).end_offset
      head = @src.byteslice(d.location.start_offset, d.name_loc.end_offset - d.location.start_offset) + "(#{list.join(", ")})".b
      tail = render(at, d.location.end_offset, [d.body].compact)
      return head + "; #{pre.join("; ")}; begin; ".b + tail + "; end".b if d.body.is_a?(Prism::BeginNode) && d.body.begin_keyword_loc.nil?
      return head + "; #{pre.join("; ")}; ".b + tail unless d.equal_loc

      head + " = (#{pre.join("; ")}; ".b + render(d.body.location.start_offset, d.location.end_offset, [d.body]) + ")".b
    end

    def helpers
      x = PREFIX
      "class #{BOX}; def initialize(pairs); @pairs = pairs; end; def pairs; @pairs; end; end; " \
        "def #{x}keywords(a); return({}) unless !a.empty? && a[a.size - 1].is_a?(#{BOX}); a.pop.pairs; end; " \
        "def #{x}positional(a); return(nil) unless !a.empty? && a[a.size - 1].is_a?(#{BOX}); h = a.pop.pairs; a.push(h) unless h.empty?; nil; end; " \
        "def #{x}arity(n, min, max, more); return(nil) if n >= min && (max == -1 || n <= max); raise(ArgumentError, \"wrong number of arguments (given \#{n}, expected \#{max == -1 ? \"\#{min}+\" : (min == max ? min.to_s : \"\#{min}..\#{max}\")}\#{more})\"); end; " \
        "def #{x}missing(ks, kind); return(nil) if ks.empty?; raise(ArgumentError, \"\#{kind} keyword\#{ks.size > 1 ? \"s\" : \"\"}: \#{ks.map { |k| k.inspect }.join(\", \")}\"); end; #{LATE_HERE}".b
    end

    def late_helpers = "def #{PREFIX}box_class(k, names) = [\"Class\", \"Module\"].include?(k.class.to_s) && names.include?(k.to_s); def #{PREFIX}box_object(v, names) = names.include?(v.class.to_s); ".b
  end
end
