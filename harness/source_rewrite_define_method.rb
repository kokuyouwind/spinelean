# frozen_string_literal: true

require_relative "source_rewrite"

module SourceRewrite
  # 名前が文面から決まる `define_method`・`define_singleton_method` を、その場の `def` にする
  # （docs/decisions/2026-12-24-define-method.md）。
  #
  #   define_method(:f) { |x| next 0 if x < 0; x }        def f(x); return 0 if x < 0; x; end
  #   %i[a b].each { |n| define_method(n) { n } }         def a; :a; end; def b; :b; end
  #   attribute :title                                    def title; :title.to_s; end
  #     （def self.attribute(n) = define_method(n) { n.to_s }）
  #
  # 本体が1度しか動かないクラスの本体では、`each` は回数だけ並べ、クラスの関数の呼び出しは関数の本体を並べる。そのとき、ブロックの引数と
  # ローカル変数は、並べた場所ごとのグローバル変数にする。ブロックが変数を覚えていて書き換える形も、同じ変数を読み書きする。
  # 並べた後に関数に残る `define_method` は、並べられなかった所から呼ばれたときだけ動くので、対象外で止める。
  class DefineMethodPass < Pass
    # 呼び出しの並びやローカル変数を見せるもの
    HIDDEN = /\b(?:binding|local_variables|eval|global_variables|caller|caller_locations|set_trace_func|TracePoint|Ractor)\b/n
    MAKERS = %i[define_method define_singleton_method].freeze
    # 名前を引数にとって、メソッドを作る・見え方を決めるもの
    NAMERS = %i[attr_reader attr_writer attr_accessor alias_method private public protected private_class_method public_class_method].freeze
    SCOPES = [Prism::BlockNode, Prism::LambdaNode, Prism::ProgramNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].freeze
    NAME = /\A(?:[A-Za-z_]\w*[?!=]?|\[\]=?|[+\-~!]@?|\*\*?|[\/%&|^]|<<|>>|<=>|<=?|>=?|===?|=~|!=|!~)\z/
    # 名前の計算に使える、値の決まったメソッド
    PURE = %i[to_s to_sym upcase downcase capitalize +].freeze
    # 配列・Hash を変えず、ほかに渡さない呼び出し
    READS = %i[each include? size length join any? empty? key? frozen? inspect to_s].freeze
    # 並べる本体に書けないもの。どの呼び出しかで意味が変わる
    FRAME = [Prism::ReturnNode, Prism::YieldNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::RedoNode, Prism::ClassVariableReadNode, Prism::ClassVariableWriteNode, Prism::ClassVariableOrWriteNode,
             Prism::ClassVariableAndWriteNode, Prism::ClassVariableOperatorWriteNode, Prism::ClassVariableTargetNode].freeze
    FRAME_CALLS = %i[block_given? __method__ __callee__ binding private protected public module_function].freeze

    # 変数の値。known は値が文面から決まるか、code はそれを読む文面、elements は配列・Hash の要素
    Val = Struct.new(:known, :value, :code, :elements)

    def run
      super
    rescue GiveUp
      @src.dup.force_encoding(@enc)
    end

    private

    def plan
      @env = {}.compare_by_identity
      @makers = @nodes.grep(Prism::CallNode).select { |n| maker?(n) }
      @namers = @nodes.grep(Prism::CallNode).select { |n| namer?(n) }
      @texts = @nodes.grep(Prism::CallNode).select { |n| text_maker?(n) }
      return if (@makers + @namers + @texts).empty? && !@src.include?("define_method") || code.match?(HIDDEN) || redefined?

      @makers.each { |m| @edits[m] = -> { maker_text(m) } }
      @namers.each { |m| @edits[m] = -> { namer_text(m) } }
      @texts.each { |m| @edits[m] = -> { eval_text(m) } }
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode)

        if n.name == :define_method && (t = copied(n))
          @edits[n] = -> { t }
        elsif n.name == :each && n.block.is_a?(Prism::BlockNode) && makes?(n.block)
          @edits[n] = -> { each_text(n) }
        elsif (d = function(n))
          @edits[n] = -> { call_text(n, d) }
        end
      end
      variables
      @nodes.grep(Prism::DefNode).each { |d| @edits[d] = -> { refusing(d) } if keyworded?(d) && class_function?(d) && surely_makes?(d) }
    end

    # 呼ぶと必ず define_method などに着く関数か
    def surely_makes?(d)
      d.body.is_a?(Prism::StatementsNode) && d.body.body.any? { |s| @makers.include?(s) || @namers.include?(s) } && descendants(d.body).none? { |n| n.is_a?(Prism::ReturnNode) || n.is_a?(Prism::YieldNode) }
    end

    def keyworded?(d) = (ps = d.parameters) && (ps.keywords.any? || ps.keyword_rest || ps.block)

    # 並べられなかった所から呼ばれたら、対象外で止まる関数。引数の並びを、後の段が扱える形にする
    def refusing(d)
      return inner(d) if @env.key?(d)

      out = "def #{"self." if d.receiver}#{d.name}(*#{PREFIX}args) = #{PREFIX}out_of_model(\"define_method\")".b
      out + "\n".b * d.slice.b.count("\n")
    end

    CORE_TARGETS = %i[Array Hash String Symbol Integer NilClass Object Kernel Comparable Enumerable BasicObject Module Class].freeze

    # 並べるときに計算する組み込みのメソッドや、define_method そのものを、このファイルが変えるかもしれないか
    def redefined?
      return true if code.match?(/\brefine\b|\b(?:#{CORE_TARGETS.join("|")})\.(?:prepend|include|define_method|alias_method|send|__send__|public_send|class_eval|module_eval|class_exec)\b/n)

      @nodes.any? do |n|
        next true if n.is_a?(Prism::DefNode) && (MAKERS + NAMERS).include?(n.name)
        next CORE_TARGETS.include?(last_name(n.constant_path)) && descendants(n).any? { |x| changes_core?(x) } if n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)
        next false unless n.is_a?(Prism::DefNode) && (PURE + READS).include?(n.name)

        c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)
        c.nil? || CORE_TARGETS.include?(last_name(c.constant_path))
      end
    end

    # 組み込みのクラスの本体で、並べるときに使うメソッドを変えるかもしれない文か
    def changes_core?(x)
      return !x.arguments&.arguments&.all? { |a| harmless_module?(a) } if x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[prepend include].include?(x.name)

      name = if x.is_a?(Prism::AliasMethodNode) then x.new_name
             elsif x.is_a?(Prism::CallNode) && %i[define_method alias_method].include?(x.name) then x.arguments&.arguments&.first
             else return false
             end
      names = listed_names(name) || [name]
      !names.all?(Prism::SymbolNode) || names.any? { |v| (PURE + READS + MAKERS + NAMERS).include?(v.unescaped.to_sym) }
    end

    # `%i[a b].each { |n| define_method(n) { … } }` の n がとる値のノード
    def listed_names(n)
      return nil unless n.is_a?(Prism::LocalVariableReadNode)

      b = enclosing(n, *SCOPES)
      c = b.is_a?(Prism::BlockNode) && @parent[b]
      ps = b.parameters&.parameters if c && b.parameters.is_a?(Prism::BlockParametersNode)
      c.receiver.elements if ps && c.name == :each && c.receiver.is_a?(Prism::ArrayNode) && ps.compact_child_nodes.size == 1 && ps.requireds[0].is_a?(Prism::RequiredParameterNode) && ps.requireds[0].name == n.name
    end

    # このファイルに1度だけ書いた、並べるときに使うメソッドを持たないモジュールの名前か
    def harmless_module?(a)
      ms = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |m| (m.is_a?(Prism::ClassNode) || m.is_a?(Prism::ModuleNode)) && a.is_a?(Prism::ConstantReadNode) && m.name == a.name }
      ms.size == 1 && ms[0].is_a?(Prism::ModuleNode) && !CORE_NAMES.include?(a.name) && (ms[0].body.nil? || ms[0].body.is_a?(Prism::StatementsNode) && ms[0].body.body.all? { |d| d.is_a?(Prism::DefNode) && (!d.receiver.nil? || !(PURE + READS + MAKERS + NAMERS).include?(d.name)) })
    end

    # --- define_method ---

    def maker?(n)
      n.is_a?(Prism::CallNode) && MAKERS.include?(n.name) && !literal(n).nil? &&
        (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || (n.name == :define_singleton_method && n.receiver.is_a?(Prism::ConstantReadNode)))
    end

    # `define_method(:g, instance_method(:f))` の f。前に、同じクラスに1度だけ書いた def に限る
    def copied(n)
      as = n.arguments&.arguments || []
      return nil unless n.name == :define_method && n.block.nil? && as.size == 2 && (c = as[1]).is_a?(Prism::CallNode) && c.name == :instance_method && c.receiver.nil? && c.block.nil? && c.arguments&.arguments&.size == 1

      f = c.arguments.arguments[0]
      k = @parent[@parent[n]]
      return nil unless f.is_a?(Prism::SymbolNode) && k.is_a?(Prism::ClassNode) && as[0].is_a?(Prism::SymbolNode)

      ds = @nodes.grep(Prism::DefNode).select { |d| d.name == f.unescaped.to_sym && d.receiver.nil? }
      return nil unless ds.size == 1 && @parent[@parent[ds[0]]].equal?(k) && ds[0].location.end_offset <= n.location.start_offset
      return nil if direct(k).any? { |s| s.is_a?(Prism::CallNode) && %i[private protected].include?(s.name) } || descendants(ds[0]).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || (x.is_a?(Prism::CallNode) && %i[__method__ __callee__].include?(x.name)) }

      "alias_method #{as[0].slice}, #{f.slice}"
    end

    # `attr_accessor name` など。クラスの本体に直接書いたものは、そのまま読める
    def namer?(n)
      n.is_a?(Prism::CallNode) && NAMERS.include?(n.name) && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && n.arguments && n.block.nil? &&
        enclosing(n, *SCOPES).then { |s| s.is_a?(Prism::BlockNode) || (s.is_a?(Prism::DefNode) && class_function?(s)) } && n.arguments.arguments.none? { @makers.include?(_1) || _1.is_a?(Prism::DefNode) }
    end

    # クラスの関数か、extend するかもしれないモジュールのメソッドか
    def class_function?(d) = !d.receiver.nil? || !enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).then { |c| c.nil? || c.is_a?(Prism::ClassNode) }

    # 並べられなかった所の、名前がリテラルのものは、そのままにする（フックの中の class_eval など、後の段か読む側が扱う）
    def namer_text(n)
      if place(n).nil?
        return inner(n) if n.arguments.arguments.all? { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) }

        return "#{PREFIX}out_of_model(\"#{n.name}\")"
      end

      names = n.arguments.arguments.flat_map do |a|
        vs = a.is_a?(Prism::SplatNode) && a.expression ? elements(a.expression, []) : [static(a)]
        vs&.all? { |v| v&.known && (v.value.is_a?(Symbol) || v.value.is_a?(String)) && v.value.to_s.match?(NAME) } or raise GiveUp
        vs.map { |v| v.value.to_sym.inspect }
      end
      names.empty? ? "nil" : "#{n.name} #{names.join(", ")}"
    end

    # `class_eval "def #{n} = 1"`（source_rewrite_eval_bodies.rb が、1行の文字列にしたもの）
    def text_maker?(n)
      n.is_a?(Prism::CallNode) && %i[class_eval module_eval].include?(n.name) && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && n.block.nil? && (n.arguments&.arguments || []).then do |as|
        as.size == 1 && (as[0].is_a?(Prism::StringNode) || as[0].is_a?(Prism::InterpolatedStringNode)) && !heredoc?(as[0])
      end
    end

    # 式展開の値を入れた文字列を読んで、ブロックにする。ブロックは EvalBlockPass が本体の文にする
    def eval_text(m)
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| %i[class_eval module_eval].include?(n.name) }
      # 例外の name が、文面に同じ名前があるかで変わる（EvalTextPass と同じ）
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| %i[remove_method undef_method].include?(n.name) && n.arguments&.arguments&.any?(Prism::StringNode) }
      return "#{PREFIX}out_of_model(\"a class body in a string\")" if place(m).nil?

      t = m.arguments.arguments[0]
      source = (t.is_a?(Prism::StringNode) ? [t] : t.parts).map do |x|
        next x.unescaped if x.is_a?(Prism::StringNode)

        e = x.is_a?(Prism::EmbeddedStatementsNode) && x.statements&.body&.size == 1 ? static(x.statements.body[0]) : nil
        e&.known ? e.value.to_s : raise(GiveUp)
      end.join
      names = @env.keys.flat_map(&:locals) | enclosing(m, *SCOPES).locals
      r = Prism.parse(source, scopes: [names])
      raise GiveUp if !r.success? || source.match?(/__FILE__|__LINE__|__END__|^=begin/) || descendants(r.value).any? { |x| x.class.name.include?("::LocalVariable") && names.include?(x.name) }
      raise GiveUp if r.value.statements.body.any? { |x| [Prism::ReturnNode, Prism::NextNode, Prism::BreakNode, Prism::YieldNode].any? { |k| x.is_a?(k) } }

      placed(m, "class_eval do; #{one_line(source.dup.force_encoding(@enc))}; end")
    end

    # 渡しているブロック・proc・lambda のリテラル
    def literal(n) = (@literals ||= {}.compare_by_identity).fetch(n) { @literals[n] = find_literal(n) }

    def find_literal(n)
      as = n.arguments&.arguments || []
      b = n.block
      b = b.expression if b.is_a?(Prism::BlockArgumentNode)
      return nil unless as.size == (n.block ? 1 : 2) && !as[0].is_a?(Prism::SplatNode)

      b ||= as[1]
      b = written_once(b, n) if b.is_a?(Prism::ConstantReadNode) || b.is_a?(Prism::GlobalVariableReadNode)
      b = b.block if proc_call?(b)
      b if b.is_a?(Prism::BlockNode) || b.is_a?(Prism::LambdaNode)
    end

    def proc_call?(b)
      b.is_a?(Prism::CallNode) && b.arguments.nil? && ((%i[proc lambda].include?(b.name) && b.receiver.nil?) || (b.name == :new && b.receiver.is_a?(Prism::ConstantReadNode) && b.receiver.name == :Proc))
    end

    # 同じ本体で前に1度だけ書いた定数・変数の値
    def written_once(r, n)
      ws = @nodes.select { |w| w.class.name.match?(/(?:Constant|GlobalVariable)\w*(?:Write|Target)Node/) && (!w.respond_to?(:name) || w.name == r.name) }
      return nil unless ws.size == 1 && (ws[0].is_a?(Prism::ConstantWriteNode) || (ws[0].is_a?(Prism::GlobalVariableWriteNode) && ws[0].name.start_with?("$#{PREFIX}")))

      ws[0].value if ws[0].location.end_offset <= n.location.start_offset && @parent[ws[0]].equal?(@parent[n])
    end

    # 本体に define_method を書いた関数か（中の def は別）
    def makes?(scope) = (@makers + @namers + @texts).any? { |m| inside?(m, scope) }

    def inside?(n, scope)
      n = @parent[n] until n.nil? || n.equal?(scope) || n.is_a?(Prism::DefNode)
      n.equal?(scope)
    end

    def maker_text(m)
      home = place(m)
      return "#{PREFIX}out_of_model(\"define_method\")" if home.nil?

      v = static(m.arguments.arguments[0])
      raise GiveUp unless v&.known && (v.value.is_a?(Symbol) || v.value.is_a?(String)) && v.value.to_s.match?(NAME)

      # トップレベルの define_method は、だれからでも呼べるメソッドを作る。def は private
      raise GiveUp if home.is_a?(Prism::ProgramNode) && m.receiver.nil? && called_on_value?(v.value.to_sym)

      b = literal(m)
      check_body(b)
      recv = m.name == :define_method ? "" : "#{m.receiver.is_a?(Prism::ConstantReadNode) ? m.receiver.name : "self"}."
      list, from = parameters(b)
      head = "def #{recv}#{v.value}(#{list})".b
      return placed(m, head + ";".b + render(from, b.closing_loc.start_offset, [b.body].compact) + "\nend".b) unless m.location.start_offset <= from && from <= m.location.end_offset

      gap = @src.byteslice(m.location.start_offset, from - m.location.start_offset).count("\n") - head.count("\n")
      out = head + "\n" * [gap, 0].max + ";".b + render(from, b.closing_loc.start_offset, [b.body].compact) + "; end".b
      out + "\n" * [m.slice.b.count("\n") - out.count("\n"), 0].max
    end

    # m が動く本体。クラスの本体か、並べている途中の関数・ブロック。並べていない関数の中なら nil
    def place(m)
      up = enclosing(m, *SCOPES)
      return up if @env.key?(up) || !SCOPES.first(4).any? { up.is_a?(_1) } || up.is_a?(Prism::ProgramNode)
      return up if up.is_a?(Prism::BlockNode) && class_block?(up)

      up = enclosing(up, *SCOPES) until up.nil? || up.is_a?(Prism::DefNode)
      up.nil? || @env.key?(up) ? raise(GiveUp) : nil
    end

    # `Class.new do … end` など、本体がクラスの本体になるブロック
    def class_block?(b)
      c = @parent[b]
      c.is_a?(Prism::CallNode) && c.receiver.is_a?(Prism::ConstantReadNode) && { new: %i[Class Module Struct], define: %i[Data] }[c.name]&.include?(c.receiver.name)
    end

    # def の本体にすると意味が変わるもの
    def check_body(b)
      names = b.parameters.is_a?(Prism::BlockParametersNode) ? b.parameters.locals : []
      raise GiveUp unless names.empty?

      descendants(b.body || b).each do |n|
        next if n.equal?(b)

        case n
        when Prism::ForwardingSuperNode, Prism::YieldNode, Prism::RedoNode then raise GiveUp
        when Prism::CallNode then raise GiveUp if n.receiver.nil? && %i[block_given? binding].include?(n.name)
        when Prism::ReturnNode then raise GiveUp if b.is_a?(Prism::BlockNode) && %i[proc new].include?(@parent[b].name)
        when Prism::DefinedNode, Prism::MatchWriteNode then raise GiveUp if descendants(n).any? { _1.class.name.include?("::LocalVariable") }
        when Prism::NextNode, Prism::BreakNode
          @edits[n] ||= -> { "return".b + render(n.keyword_loc.end_offset, n.location.end_offset, [n.arguments].compact) } if jump_target(n).equal?(b)
        end
      end
    end

    def frame(n) = enclosing(n, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)

    # next・break で抜けるもの
    def jump_target(n)
      child = n
      while (up = @parent[child])
        return up if up.is_a?(Prism::BlockNode) || up.is_a?(Prism::LambdaNode) || up.is_a?(Prism::DefNode)
        return up if (up.is_a?(Prism::WhileNode) || up.is_a?(Prism::UntilNode) || up.is_a?(Prism::ForNode)) && child.equal?(up.statements)
        raise GiveUp if up.is_a?(Prism::WhileNode) || up.is_a?(Prism::UntilNode)

        child = up
      end
    end

    # 名前 f のメソッドを、レシーバをつけて呼ぶか、あるかどうかを尋ねるかもしれないか
    def called_on_value?(f)
      code.match?(/\b(?:respond_to\?|public_send|public_method|\w*methods|method_defined\?|public_method_defined\?|private_method_defined\?|private|public)(?!\w)/n) ||
        @nodes.grep(Prism::CallNode).any? { |n| n.name == f && n.receiver && !n.receiver.is_a?(Prism::SelfNode) }
    end

    # 引数の並びの文面と、本体の始まる位置
    def parameters(b)
      ps = b.parameters
      at = b.opening_loc.end_offset
      case ps
      when nil then ["", at]
      when Prism::BlockParametersNode
        raise GiveUp if ps.parameters&.rest.is_a?(Prism::ImplicitRestNode)

        # 同じ名前の引数（`|_a, _a|`）は、ブロックと def で、読むと違う値になる
        names = descendants(ps).select { |x| x.class.name.match?(/::\w*ParameterNode/) && x.respond_to?(:name) }.filter_map(&:name)
        raise GiveUp if names.uniq.size != names.size

        [ps.parameters ? render(ps.parameters.location.start_offset, ps.parameters.location.end_offset, [ps.parameters]) : "", b.is_a?(Prism::LambdaNode) ? at : ps.location.end_offset]
      when Prism::NumberedParametersNode
        names = (1..ps.maximum).to_h { [:"_#{_1}", "#{PREFIX}p#{_1}"] }
        descendants(b.body).each { |x| @edits[x] = -> { names[x.name] } if x.is_a?(Prism::LocalVariableReadNode) && names.key?(x.name) }
        [names.values.join(", "), at]
      when Prism::ItParametersNode
        descendants(b.body).each { |x| @edits[x] = -> { "#{PREFIX}p1" } if x.is_a?(Prism::ItLocalVariableReadNode) && frame(x).equal?(b) }
        ["#{PREFIX}p1", at]
      else raise GiveUp
      end
    end

    # --- 並べる所 ---

    # 値を使わない文か
    def statement?(n)
      up = @parent[n]
      return false unless up.is_a?(Prism::StatementsNode)

      up = @parent[up]
      up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode) || up.is_a?(Prism::ProgramNode) || @env.key?(up)
    end

    # トップレベルから、クラス・モジュールの本体だけをたどって着くか（1度しか動かない）
    def once?(k)
      up = @parent[@parent[k]]
      up.is_a?(Prism::ProgramNode) || ((up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode)) && once?(up))
    end

    # 並べる所に着くまでに通る本体。並べられなければ nil
    def site(n)
      return nil unless statement?(n)

      up = @parent[@parent[n]]
      up if @env.key?(up) || up.is_a?(Prism::ProgramNode) || once?(up)
    end

    # 文 n を、1行にした文面 out に置き換える
    def placed(n, out)
      out = one_line(out)
      out + "\n".b * n.slice.b.count("\n")
    end

    def enter(scope, vals)
      raise GiveUp if @env.key?(scope)

      @env[scope] = vals
      yield
    ensure
      @env.delete(scope)
    end

    # 並べる本体。next・break や、呼び出しごとに違うものがあれば諦める
    def check_scope(scope, body)
      descendants(body).each do |n|
        next if inside_maker?(n, scope)

        raise GiveUp if FRAME.any? { n.is_a?(_1) } || (n.is_a?(Prism::CallNode) && n.receiver.nil? && n.arguments.nil? && FRAME_CALLS.include?(n.name))
        raise GiveUp if (n.is_a?(Prism::DefinedNode) || n.is_a?(Prism::MatchWriteNode)) && descendants(n).any? { _1.class.name.include?("::LocalVariable") }
        raise GiveUp if (n.is_a?(Prism::NextNode) || n.is_a?(Prism::BreakNode)) && jump_target(n).equal?(scope)
        raise GiveUp if heredoc?(n) || n.is_a?(Prism::DefNode)
      end
      raise GiveUp if heredocs_in?(body)
    end

    def inside_maker?(n, scope)
      up = n
      while up && !up.equal?(scope)
        return true if @makers.any? { |m| literal(m).equal?(up) }

        up = @parent[up]
      end
      false
    end

    # --- each ---

    def each_text(n)
      return inner(n) if site(n).nil?
      raise GiveUp if site(n).is_a?(Prism::ProgramNode)

      b = n.block
      raise GiveUp unless n.arguments.nil? && !n.safe_navigation? && b.body.is_a?(Prism::StatementsNode) && b.parameters.is_a?(Prism::BlockParametersNode) && b.parameters.locals.empty?

      ps = b.parameters.parameters
      raise GiveUp unless ps.optionals.empty? && ps.rest.nil? && ps.posts.empty? && ps.keywords.empty? && ps.keyword_rest.nil? && ps.block.nil? && ps.requireds.all?(Prism::RequiredParameterNode)

      check_scope(b, b.body)
      out = []
      list = elements(n.receiver, out) or raise GiveUp
      list.each do |v|
        vals = ps.requireds.size == 1 ? [v] : v.elements
        raise GiveUp unless vals && vals.size == ps.requireds.size

        enter(b, {}) do
          ps.requireds.zip(vals) { |p, x| bind(b, p.name, x, out) }
          out << inner(b.body)
        end
      end
      placed(n, out.empty? ? "nil" : out.join("; ".b))
    end

    # 並べる配列・Hash の要素。値の決まらない要素は、先に変数に入れる文を out に足す
    def elements(r, out)
      case r
      when Prism::ArrayNode, Prism::HashNode then listed(r, out)
      when Prism::ParenthesesNode then r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1 ? elements(r.body.body[0], out) : nil
      when Prism::LocalVariableReadNode then value_of(r)&.elements
      when Prism::ConstantReadNode then constant_elements(r)
      end
    end

    def listed(r, out)
      r.elements.map do |e|
        case e
        when Prism::AssocNode
          raise GiveUp if r.elements.size != r.elements.map { |x| x.is_a?(Prism::AssocNode) ? static(x.key)&.value : x }.uniq.size

          Val.new(false, nil, nil, [held(e.key, out), held(e.value, out)])
        when Prism::SplatNode, Prism::AssocSplatNode, Prism::KeywordHashNode then raise GiveUp
        when Prism::ArrayNode then Val.new(false, nil, nil, listed(e, out))
        else held(e, out)
        end
      end
    end

    # 式 e の値。Symbol・Integer など、いつ読んでも同じものはそのまま、ほかは変数に入れる
    def held(e, out)
      raise GiveUp if e.is_a?(Prism::ImplicitNode)

      v = static(e)
      return v if v && !v.value.is_a?(String)

      g = "$#{temp}"
      out << "#{g} = ".b + (e.is_a?(Prism::StringNode) ? v.code : text(e))
      list = e.is_a?(Prism::ArrayNode) && e.elements.all? { constant?(_1) } ? e.elements.each_with_index.map { |x, i| (s = static(x)) && Val.new(true, s.value, s.value.is_a?(String) ? "#{g}[#{i}]" : s.code) } : nil
      Val.new(!v.nil?, v&.value, g, list&.all? ? list : nil)
    end

    # 1度だけ書いた定数の配列。凍っているか、変える呼び出しがどこにもないもの
    def constant_elements(r)
      ws = @nodes.select { |n| (n.is_a?(Prism::ConstantWriteNode) || n.class.name.match?(/Constant(?:Or|And|Operator|Path)\w*Write|ConstantTarget/)) && (!n.respond_to?(:name) || n.name == r.name) }
      return nil unless ws.size == 1 && ws[0].is_a?(Prism::ConstantWriteNode) && ws[0].location.end_offset <= r.location.start_offset && place_of(ws[0]).equal?(place_of(r))

      a = ws[0].value
      frozen = a.is_a?(Prism::CallNode) && a.name == :freeze && a.arguments.nil?
      a = a.receiver if frozen
      return nil unless a.is_a?(Prism::ArrayNode) && a.elements.all? { static(_1) }
      return nil unless frozen || @nodes.all? { |n| !(n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) || n.name != r.name || (@parent[n].is_a?(Prism::CallNode) && @parent[n].receiver.equal?(n) && READS.include?(@parent[n].name)) }

      a.elements.each_with_index.map { |e, i| static(e).then { |v| Val.new(true, v.value, v.value.is_a?(String) ? "#{r.name}[#{i}]" : v.code) } }
    end

    def place_of(n) = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::ProgramNode, Prism::DefNode, Prism::BlockNode, Prism::SingletonClassNode)

    # --- クラスの関数 ---

    def last_name(p) = p.respond_to?(:name) && (p.is_a?(Prism::ConstantReadNode) || p.is_a?(Prism::ConstantPathNode)) ? p.name : nil

    def spaces = @spaces ||= @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) }.group_by { last_name(_1.constant_path) }

    # クラス・モジュール name の関数 f の定義（自分・extend したモジュール・上のクラス）で、at より前に書いたもの
    def functions(name, f, at, seen = [])
      return [] if seen.include?(name)

      seen << name
      ns = spaces[name] || []
      own = ns.flat_map { |k| singleton_defs(k).select { _1.name == f } }
      mixed = ns.flat_map { |k| extended(k, at) }.flat_map { |m| (spaces[m] || []).flat_map { |k| direct(k).grep(Prism::DefNode).select { |d| d.receiver.nil? && d.name == f } } }
      sup = ns.filter_map { |k| k.is_a?(Prism::ClassNode) && k.superclass }.map { last_name(_1) }.uniq
      own + mixed + sup.flat_map { |s| functions(s, f, at, seen) }
    end

    # 外側から並べた名前
    def path(k) = k.nil? ? [] : path(enclosing(k, Prism::ClassNode, Prism::ModuleNode)) + [k.constant_path.slice]

    def direct(k) = k.body.is_a?(Prism::StatementsNode) ? k.body.body : []

    def singleton_defs(k)
      direct(k).flat_map do |s|
        if s.is_a?(Prism::DefNode) && s.receiver.is_a?(Prism::SelfNode) then [s]
        elsif s.is_a?(Prism::SingletonClassNode) && s.expression.is_a?(Prism::SelfNode) then direct(s).grep(Prism::DefNode).select { _1.receiver.nil? }
        else []
        end
      end
    end

    def extended(k, at)
      direct(k).select { |s| s.is_a?(Prism::CallNode) && s.name == :extend && s.receiver.nil? && s.location.end_offset <= at }.flat_map { |s| (s.arguments&.arguments || []).filter_map { last_name(_1) } }
    end

    # 呼び出し n で動く、define_method を持つ関数の候補があるか（どれかは、並べるときに決める）
    def function(n)
      return nil unless (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || n.receiver.is_a?(Prism::ConstantReadNode)) && !(MAKERS + NAMERS).include?(n.name)

      reaching.include?(n.name) || nil
    end

    # define_method に着く関数の名前
    def reaching
      @reaching ||= begin
        defs = @nodes.grep(Prism::DefNode).select { class_function?(_1) }
        names = defs.select { makes?(_1) }.map(&:name)
        loop do
          more = defs.reject { names.include?(_1.name) }.select { |d| descendants(d).any? { |c| c.is_a?(Prism::CallNode) && (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode)) && names.include?(c.name) } }.map(&:name)
          break names.uniq if more.empty?

          names += more
        end
      end
    end

    def call_text(n, _)
      at = site(n)
      return inner(n) if at.nil?

      if at.is_a?(Prism::ProgramNode)
        k = spaces[last_name(n.receiver)]&.first
        return inner(n) if k.nil? || !@parent[@parent[k]].is_a?(Prism::ProgramNode)
      else
        k = @class || enclosing(n, Prism::ClassNode, Prism::ModuleNode)
        return inner(n) if n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name != last_name(k.constant_path)
      end
      name = last_name(k.constant_path)
      raise GiveUp unless spaces[name].map { path(_1) }.uniq.size == 1

      start = (@outer || n).location.start_offset
      ds = functions(name, n.name, start)
      return inner(n) if ds.empty?
      raise GiveUp unless ds.size == 1 && ds[0].location.end_offset <= start

      # 関数の中の define_method は、`private` の後でも public なメソッドを作る
      raise GiveUp if @class.nil? && !at.is_a?(Prism::ProgramNode) && direct(k).take_while { _1.location.start_offset < n.location.start_offset }.any? { |s| s.is_a?(Prism::CallNode) && s.receiver.nil? && s.arguments.nil? && %i[private protected module_function].include?(s.name) }

      kept = [@class, @outer]
      @class = k
      @outer ||= n
      out = expanded(n, ds[0], k)
      @class, @outer = kept
      out = "#{k.is_a?(Prism::ClassNode) ? "class" : "module"} #{name}; ".b + out + "; end".b if at.is_a?(Prism::ProgramNode)
      placed(n, out)
    end

    def expanded(n, d, k)
      raise GiveUp if n.block || n.safe_navigation? || !(d.body.nil? || d.body.is_a?(Prism::StatementsNode))

      check_scope(d, d.body) if d.body
      same_constants(d, k)
      out = []
      vals = arguments(n, d, out)
      enter(d, {}) do
        vals.each { |name, v| bind(d, name, v || held_default(d, name, out), out) }
        out << inner(d.body) if d.body
      end
      out.join("; ".b)
    end

    # 仮引数の名前と値。渡されなかったものは nil
    def arguments(n, d, out)
      ps = d.parameters
      as = (n.arguments&.arguments || []).dup
      keys = as.last.is_a?(Prism::KeywordHashNode) ? as.pop.elements : []
      return (as.empty? && keys.empty? ? {} : raise(GiveUp)) if ps.nil?
      raise GiveUp unless ps.posts.empty? && ps.keyword_rest.nil? && ps.block.nil? && ps.requireds.all?(Prism::RequiredParameterNode) && as.none?(Prism::SplatNode) && (ps.rest.nil? || ps.rest.is_a?(Prism::RestParameterNode) && ps.rest.name)
      raise GiveUp unless keys.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) } && (keys.empty? || ps.keywords.any?)

      vs = as.map { held(_1, out) }
      ks = keys.to_h { |e| [e.key.unescaped.to_sym, held(e.value, out)] }
      firsts = ps.requireds + ps.optionals
      raise GiveUp if vs.size < ps.requireds.size || (ps.rest.nil? && vs.size > firsts.size) || ks.size != keys.size || !(ks.keys - ps.keywords.map(&:name)).empty?
      raise GiveUp if ps.keywords.any? { |w| w.is_a?(Prism::RequiredKeywordParameterNode) && !ks.key?(w.name) }

      out2 = firsts.each_with_index.to_h { |p, i| [p.name, vs[i]] }
      out2[ps.rest.name] = Val.new(false, nil, "[#{(vs.drop(firsts.size)).map(&:code).join(", ")}]", vs.drop(firsts.size)) if ps.rest
      ps.keywords.each { |w| out2[w.name] = ks[w.name] }
      out2
    end

    def held_default(d, name, out) = held((d.parameters.optionals + d.parameters.keywords).find { _1.name == name }.value, out)

    # 関数の本体の定数が、クラス k の本体に置いても同じものか
    def same_constants(d, k)
      return if place_of(d).then { |c| (c.is_a?(Prism::SingletonClassNode) ? place_of(c) : c).equal?(k) }

      descendants(d).grep(Prism::ConstantReadNode).map(&:name).uniq.each do |c|
        tops = @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode).select { |n| (n.is_a?(Prism::ConstantWriteNode) && n.name == c) || ((n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && last_name(n.constant_path) == c) }
        raise GiveUp unless tops.all? { @parent[@parent[_1]].is_a?(Prism::ProgramNode) } && (tops.any? || CORE_NAMES.include?(c))
      end
    end

    # --- 変数 ---

    def variables
      @nodes.each do |n|
        next if @edits[n]

        case n
        when Prism::LocalVariableReadNode then @edits[n] = -> { read_text(n) }
        when Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode, Prism::LocalVariableTargetNode
          @edits[n] = -> { write_text(n) }
        when Prism::ImplicitNode
          @edits[n] = -> { n.value.is_a?(Prism::LocalVariableReadNode) && home(n.value) ? " #{read_text(n.value)}" : inner(n) }
        end
      end
    end

    # 並べている途中の本体か、def の外の変数なら、その持ち主。ふつうの変数なら nil
    def home(x)
      s = enclosing(x, *SCOPES)
      x.depth.times { s = enclosing(s, *SCOPES) }
      return s if @env.key?(s)

      # ブロックを def にすると、外の変数は見えない
      up = enclosing(x, *SCOPES)
      until up.nil? || up.equal?(s)
        raise GiveUp if @makers.any? { |m| literal(m).equal?(up) } && !stuck?(up)

        up = enclosing(up, *SCOPES)
      end
      nil
    end

    # def に残す（動かさない）文面の中か
    def stuck?(b) = place(@makers.find { |m| literal(m).equal?(b) }).nil?

    def value_of(x) = (s = home(x)) && @env[s][x.name]

    def writes(scope, name)
      (@writes ||= {}.compare_by_identity)[scope] ||= descendants(scope).select { |n| n.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) }.group_by(&:name)
      (@writes[scope][name] || []).select { |n| scope.equal?(owner_of(n)) }
    end

    def owner_of(x)
      s = enclosing(x, *SCOPES)
      x.depth.times { s = enclosing(s, *SCOPES) }
      s
    end

    # 引数 name を値 v にする。後で書き換えるものは、並べた場所の変数に入れる
    def bind(scope, name, v, out)
      if writes(scope, name).any?
        g = "$#{temp}"
        out << "#{g} = #{v.code || raise(GiveUp)}".b
        v = Val.new(false, nil, g, nil)
      elsif v.elements && v.code && !v.code.start_with?("$") && !v.known && reads(scope, name).any? { |r| !(@parent[r].is_a?(Prism::CallNode) && @edits[@parent[r]] && @parent[r].name == :each) }
        g = "$#{temp}"
        out << "#{g} = #{v.code}".b
        v = Val.new(false, nil, g, unchanged?(scope, name) ? v.elements : nil)
      end
      @env[scope][name] = v
    end

    def reads(scope, name) = descendants(scope).select { |n| n.is_a?(Prism::LocalVariableReadNode) && n.name == name && owner_of(n).equal?(scope) }

    # 配列・文字列の変数を、読むだけの呼び出しにしか使わないか
    def unchanged?(scope, name)
      reads(scope, name).all? do |r|
        up = @parent[r]
        (up.is_a?(Prism::CallNode) && up.receiver.equal?(r) && (READS + PURE).include?(up.name)) || inside_maker?(r, scope) || up.is_a?(Prism::StatementsNode) && @parent[up].is_a?(Prism::EmbeddedStatementsNode) ||
          (up.is_a?(Prism::ArgumentsNode) && (@makers + @namers).include?(@parent[up]))
      end
    end

    def read_text(n)
      s = home(n)
      return inner(n) if s.nil?

      v = @env[s][n.name] ||= Val.new(false, nil, "$#{temp}", nil)
      raise GiveUp if v.code.nil?

      v.code.start_with?("-") ? "(#{v.code})" : v.code
    end

    def write_text(n)
      s = home(n)
      return inner(n) if s.nil?

      old = @env[s][n.name]
      once = n.is_a?(Prism::LocalVariableWriteNode) && writes(s, n.name).size == 1 && @parent[@parent[n]].equal?(s) && !old
      v = once ? static(n.value) : nil
      rest = render(n.location.start_offset + n.name.to_s.bytesize, n.location.end_offset, n.compact_child_nodes)
      code = old&.code || "$#{temp}"
      raise GiveUp unless code.start_with?("$")

      @env[s][n.name] = Val.new(!v.nil?, v&.value, code, nil)
      code.b + rest
    end

    # --- 値の決まった式 ---

    def static(n)
      v = static_value(n)
      return nil if v.nil?

      code = v[0].inspect.b
      raise GiveUp unless code.ascii_only?

      Val.new(true, v[0], code, nil)
    end

    # [値] か nil
    def static_value(n)
      case n
      when Prism::SymbolNode then n.value_loc ? [n.unescaped.to_sym] : nil
      when Prism::StringNode then heredoc?(n) ? nil : [n.unescaped]
      when Prism::IntegerNode then [n.value]
      when Prism::NilNode then [nil]
      when Prism::TrueNode then [true]
      when Prism::FalseNode then [false]
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1 ? static_value(n.body.body[0]) : nil
      when Prism::LocalVariableReadNode
        s = home(n)
        v = s && @env[s][n.name]
        return nil unless v&.known
        raise GiveUp if v.value.is_a?(String) && !unchanged?(s, n.name)

        [v.value]
      when Prism::InterpolatedStringNode, Prism::InterpolatedSymbolNode
        parts = n.parts.map do |p|
          p.is_a?(Prism::StringNode) ? [p.unescaped] : p.is_a?(Prism::EmbeddedStatementsNode) && p.statements&.body&.size == 1 ? static_value(p.statements.body[0]) : nil
        end
        return nil unless parts.all? && !heredoc?(n)

        s = parts.map { _1[0].to_s }.join
        [n.is_a?(Prism::InterpolatedSymbolNode) ? s.to_sym : s]
      when Prism::CallNode
        return nil unless n.receiver && PURE.include?(n.name) && n.block.nil? && !n.safe_navigation?

        r = static_value(n.receiver)
        as = (n.arguments&.arguments || []).map { static_value(_1) }
        return nil unless r && as.all? && (r[0].is_a?(String) || r[0].is_a?(Symbol) || r[0].is_a?(Integer)) && r[0].respond_to?(n.name)
        return nil unless n.name == :+ ? as.size == 1 && as[0][0].instance_of?(r[0].class) : as.empty?

        [r[0].public_send(n.name, *as.map(&:first))]
      end
    end
  end
end
