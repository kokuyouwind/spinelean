# frozen_string_literal: true

require_relative "core_methods"
require_relative "source_rewrite_lazy"

module SourceRewrite
  # `defined?(e)` を、文面から決まる値（か、動かして確かめる式）に書き換える（docs/decisions/2026-12-25-fixed-code.md）。
  #
  #   defined?(X) ? X : 0        0                                   X をどこでも定義していないとき
  #   defined?(puts)             "method".freeze
  #   defined?(o.f)              (o.respond_to?(:f) ? "method".freeze : nil)
  #
  # 値が決まった条件では、動かない側の枝も文面から外す（枝の中に、ない定数の名前があることが多い）。
  # どちらとも言えないものは、そのまま残す。
  class DefinedPass < Pass
    include DefinedNames

    # CRuby にはあるが、固定した Spinel にはない定数
    ONLY_CRUBY = %w[ARGF Binding CROSS_COMPILING DidYouMean ErrorHighlight Pathname RUBYGEMS_ACTIVATION_MONITOR Ractor Refinement Ruby RubyVM SyntaxSuggest TOPLEVEL_BINDING TracePoint
                    UnicodeNormalize].freeze
    CORE = (CoreMethods::CONSTANTS - ONLY_CRUBY).freeze
    # main か、クラスの本体の self だけが持つメソッド
    MODULE_ONLY = %w[private public protected include define_method using ruby2_keywords attr_reader attr_writer attr_accessor alias_method].freeze
    # 名前が文面に出ない定数・メソッドを作りうるもの
    OPEN = /\b(?:const_set|remove_const|const_missing|autoload|private_constant|public_constant|undef|undef_method|remove_method|respond_to_missing\?|method_missing|BasicObject|refine|using|binding|local_variable_set|OpenStruct|load|(?:class_|module_|instance_)?eval|class_exec|module_exec|class_variable_set|remove_instance_variable)(?!\w)/n
    SPACES = [Prism::ClassNode, Prism::ModuleNode].freeze
    # `require "date"` などが、組み込みのクラスに C で足すメソッド
    EXTENSIONS = %i[to_date to_time to_datetime pathconf].freeze
    LATER = [Prism::DefNode, Prism::BlockNode, Prism::LambdaNode].freeze

    # `defined?` の値の文面。凍結した文字列
    WORD = /("[a-z-]+")\.freeze/
    ALWAYS = /\A#{WORD}\z/

    # 値が決まらない
    class Unknown < StandardError; end

    private

    def plan
      asks = @nodes.grep(Prism::DefinedNode).reject { |d| d.value.is_a?(Prism::InstanceVariableReadNode) && (f = enclosing(d, Prism::DefNode)) && !singleton_def?(f) }
      constants = method_names.include?(:const_defined?) ? [] : @nodes.select { |n| constant_question?(n) }
      return if asks.empty? && constants.empty? || code.match?(OPEN) || open_definitions? || @nodes.any?(Prism::PreExecutionNode) || @nodes.grep(Prism::CallNode).any? { |n| n.receiver.nil? && %i[require require_relative].include?(n.name) && n.arguments }

      @values = {}.compare_by_identity
      @found = {}.compare_by_identity
      @flags = {}.compare_by_identity
      asks.each do |d|
        @values[d] = value(d.value) || nil
      rescue Unknown
        nil
      end
      @values.each { |d, v| @edits[d] = -> { "(#{v.nil? ? "nil" : looked_at?(d) ? v.gsub(WORD) { $1 } : v})" } }
      constants.each do |n|
        @found[n] = checked { top_constant(n, n.arguments.arguments[0].unescaped.to_sym) }
        @edits[n] = -> { @found[n].is_a?(String) ? "(#{@found[n]} ? true : false)" : "(#{@found[n]})" }
      rescue Unknown
        nil
      end
      [*@values.keys, *@found.keys].each { |d| fold(d) }
    end

    # `Object.const_defined?(:X)`
    def constant_question?(n)
      a = n.arguments&.arguments&.first if n.is_a?(Prism::CallNode) && n.name == :const_defined?
      return false unless a && n.arguments.arguments.size == 1 && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Object

      (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped.match?(/\A[A-Z]\w*\z/)
    end

    # 名前を実行時に決めてメソッドを定義するところがあるか
    def open_definitions?
      @nodes.grep(Prism::CallNode).any? do |n|
        next false unless n.is_a?(Prism::CallNode)

        as = n.arguments&.arguments || []
        case n.name
        when :define_method, :define_singleton_method, :alias_method then !as[0].is_a?(Prism::SymbolNode) && !as[0].is_a?(Prism::StringNode)
        when :attr, :attr_reader, :attr_writer, :attr_accessor, :def_delegator, :def_delegators then as.any? { |a| !a.is_a?(Prism::SymbolNode) && !a.is_a?(Prism::StringNode) }
        when :class_eval, :module_eval, :instance_eval, :class_exec, :module_exec, :instance_exec then true
        else false
        end
      end
    end

    # d の値を、中身を読むだけのところで使うか。凍結しているかどうかは見えない
    def looked_at?(d)
      n = d
      up = @parent[n]
      n, up = up, @parent[up] while up.is_a?(Prism::ParenthesesNode) || up.is_a?(Prism::StatementsNode) && @parent[up].is_a?(Prism::ParenthesesNode) || up.is_a?(Prism::ArrayNode) && @parent[up].is_a?(Prism::ArgumentsNode)
      case up
      when Prism::IfNode, Prism::UnlessNode then up.predicate.equal?(n)
      when Prism::AndNode then up.left.equal?(n)
      when Prism::CallNode then %i[== != ! nil? inspect].include?(up.name)
      when Prism::ArgumentsNode then @parent[up].is_a?(Prism::CallNode) && @parent[up].receiver.nil? && %i[p puts print].include?(@parent[up].name) && !defined_names.include?(@parent[up].name) && prints?(@parent[up])
      when Prism::StatementsNode then @parent[up].is_a?(Prism::EmbeddedStatementsNode)
      end
    end

    # `p x` の値（x そのもの）を使わないか
    def prints?(c) = c.name != :p || @parent[c].is_a?(Prism::StatementsNode) && @parent[@parent[c]].is_a?(Prism::ProgramNode)

    # --- `defined?(n)` の値 ---

    def str(s) = "#{s.dump}.freeze"

    # n の `defined?` の値の文面。nil なら定義がない。決まらなければ Unknown
    def value(n)
      case n
      when Prism::NilNode then str("nil")
      when Prism::TrueNode then str("true")
      when Prism::FalseNode then str("false")
      when Prism::SelfNode then str("self")
      when Prism::ParenthesesNode
        return str("nil") if n.body.nil?
        raise Unknown unless n.body.is_a?(Prism::StatementsNode)

        n.body.body.size == 1 ? value(n.body.body[0]) : str("expression")
      when Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::RegularExpressionNode, Prism::RangeNode, Prism::RationalNode, Prism::ImaginaryNode,
           Prism::InterpolatedStringNode, Prism::InterpolatedSymbolNode, Prism::InterpolatedRegularExpressionNode,
           Prism::AndNode, Prism::OrNode, Prism::IfNode, Prism::UnlessNode, Prism::LambdaNode, Prism::CaseNode, Prism::SourceFileNode, Prism::SourceLineNode
        str("expression")
      when Prism::ArrayNode then all(n.elements, "expression")
      when Prism::LocalVariableReadNode, Prism::ItLocalVariableReadNode then str("local-variable")
      when Prism::GlobalVariableReadNode then global(n)
      when Prism::NumberedReferenceReadNode then "$#{n.number}.nil? ? nil : #{str("global-variable")}"
      when Prism::BackReferenceReadNode
        # `$+` は、最後の括弧が何にも合わなければ定義がない
        raise Unknown if n.name == :$+

        "$~.nil? ? nil : #{str("global-variable")}"
      when Prism::InstanceVariableReadNode then ivar(n)
      when Prism::ClassVariableReadNode
        writes = @nodes.select { |x| x.class.name.match?(/::ClassVariable\w*(?:Write|Target)/) && x.name == n.name }
        # 値を入れるところが、どれも n と同じクラスの中にあるときだけ
        raise Unknown if writes.any? { |x| !enclosing(x, *SPACES, Prism::SingletonClassNode).equal?(enclosing(n, *SPACES, Prism::SingletonClassNode)) }

        writes.empty? ? nil : known(written(writes, n), "class variable")
      when Prism::SuperNode, Prism::ForwardingSuperNode then above(n)
      when Prism::ConstantReadNode, Prism::ConstantPathNode then known(constant(n), "constant")
      when Prism::YieldNode then yields(n)
      when Prism::CallNode then call(n)
      else
        raise Unknown unless n.class.name.match?(/(?:Write)Node\z/) && !n.is_a?(Prism::MatchWriteNode)

        # 書いてある左辺の変数は、値が入らなくても、後では変数として読まれる
        named = descendants(n).filter_map { |x| x.name if local_write?(x) }
        named -= @nodes.select { |x| local_write?(x) && x.location.start_offset < n.location.start_offset && enclosing(x, Prism::DefNode).equal?(enclosing(n, Prism::DefNode)) }.map(&:name)
        raise Unknown if @nodes.any? { |x| x.is_a?(Prism::LocalVariableReadNode) && named.include?(x.name) && x.location.start_offset > n.location.end_offset }

        str("assignment")
      end
    end

    def local_write?(x) = x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/)

    # どれも定義されていれば s
    def all(nodes, s)
      raise Unknown if nodes.any? { |x| x.is_a?(Prism::SplatNode) || x.is_a?(Prism::KeywordHashNode) || x.is_a?(Prism::BlockArgumentNode) }

      cs = conditions(nodes) or return nil
      cs.empty? ? str(s) : "#{cs.join(" && ")} ? #{str(s)} : nil"
    end

    # nodes がどれも定義されている条件の並び。いつも成り立つものは入れない。定義がないと決まれば nil
    def conditions(nodes)
      # 前のものを確かめる間に動く呼び出しがあれば、定義がないとわかっても、それは動く
      nodes.each_with_index.map { |x, i| value(x) || (nodes.first(i).any? { |b| descendants(b).any?(Prism::CallNode) } ? raise(Unknown) : (return nil)) }.reject { _1.match?(ALWAYS) }.map { "!(#{_1}).nil?" }
    end

    # `super` の行き先があるか。上のクラスをたどって、ファイルの def と組み込みのメソッドから決める
    def above(n)
      raise Unknown if n.block

      d = enclosing(n, Prism::DefNode)
      c = d && owner(d)
      raise Unknown unless c.is_a?(Prism::ClassNode) && d.receiver.nil? && symbols_defined.none?(d.name) && scope(c).empty? && !CORE.include?(c.name.to_s)
      raise Unknown if @nodes.grep(Prism::CallNode).any? { |x| %i[include extend prepend].include?(x.name) && (x.arguments&.arguments || []).any? { |m| !names_method?(m, d.name).equal?(false) } }

      seen = []
      while (c = parent_class(c))
        return builtin_above(Object.const_get(c), d.name) if c.is_a?(Symbol)
        raise Unknown if seen.include?(c.name) || !sure?(c) || !before?(c, n)

        seen << c.name
        return str("super") if @nodes.grep(Prism::DefNode).any? { |x| x.name == d.name && x.receiver.nil? && owner(x).equal?(c) }
      end
    end

    # クラス c の上のクラスの文か、組み込みのクラスの名前
    def parent_class(c)
      return :Object if c.superclass.nil? && (all = classes_named(c.name)).all? { _1.superclass.nil? } && all.size == 1
      raise Unknown unless c.superclass.is_a?(Prism::ConstantReadNode) && classes_named(c.name).size == 1

      name = c.superclass.name
      found = classes_named(name)
      return found[0] if found.size == 1 && !CORE.include?(name.to_s)
      raise Unknown unless found.empty? && CORE.include?(name.to_s) && definitions.none? { |_, p| p&.last == name } && Object.const_get(name).is_a?(Class)

      name
    end

    def classes_named(name) = definitions.select { |x, p| p == [name] && x.is_a?(Prism::ClassNode) }.map(&:first)

    def builtin_above(klass, name)
      # トップレベルの def は Object の private のメソッドになる。Object や Kernel を開き直して足した def も届く
      raise Unknown if @nodes.grep(Prism::DefNode).any? { |x| x.name == name && (owner(x).nil? || CORE.include?(owner(x).name.to_s)) } || EXTENSIONS.include?(name)

      builtin?(klass, name) ? str("super") : nil
    end

    # CRuby を起動しただけで、組み込みのクラス klass にメソッド name があるか。この処理系が読み込んだライブラリや、harness の関数は数えない
    def builtin?(klass, name)
      return false unless klass.method_defined?(name) || klass.private_method_defined?(name)

      m = klass.instance_method(name)
      shipped = !m.owner.to_s.include?("JSON") && (m.source_location.nil? || m.source_location[0].start_with?("<internal:"))
      # CoreMethods の表には、大文字で始まる名前がない
      return shipped unless [Object, Kernel].include?(m.owner) && !name.match?(/\A[A-Z]/)

      CoreMethods::OBJECT.include?(name.to_s)
    end

    # include するモジュール m が、メソッド name を持つか。わからなければ nil
    def names_method?(m, name)
      return nil unless m.is_a?(Prism::ConstantReadNode)
      return Object.const_get(m.name).method_defined?(name) if %i[Comparable Enumerable Kernel].include?(m.name) && definitions.none? { |_, p| p&.last == m.name }

      found = definitions.select { |x, p| p&.last == m.name && x.is_a?(Prism::ModuleNode) }.map(&:first)
      found.empty? || found.any? { |x| descendants(x).any?(Prism::CallNode) } ? nil : found.any? { |x| descendants(x).any? { |y| y.is_a?(Prism::DefNode) && y.name == name } }
    end

    def yields(n)
      d = enclosing(n, *LATER.take(1), *SPACES)
      return nil unless d.is_a?(Prism::DefNode)
      raise Unknown if method_names.include?(:block_given?)

      "block_given? ? #{str("yield")} : nil"
    end

    def global(n)
      return str("global-variable") if %i[$~ $! $@ $_ $, $; $/ $stdin $stdout $stderr $0 $$ $PROGRAM_NAME].include?(n.name)
      raise Unknown if !n.name.match?(/\A\$[a-z_]\w*\z/) || defined_builtin?(n.name) || @nodes.any?(Prism::AliasGlobalVariableNode)

      written(@nodes.select { |x| x.class.name.match?(/::GlobalVariable\w*(?:Write|Target)/) && x.name == n.name }, n).then { known(_1, "global-variable") }
    end

    def defined_builtin?(name) = %i[$stdin $stdout $stderr $program_name].include?(name)

    # トップレベルの `@x`。クラスの本体のものは決めない
    def ivar(n)
      return class_ivar(n) if (d = enclosing(n, Prism::DefNode)) && singleton_def?(d)
      raise Unknown if enclosing(n, Prism::DefNode, *SPACES, Prism::BlockNode, Prism::LambdaNode) || code.match?(/\binstance_variable_set\b/n)

      # クラスの本体に直接書いた代入は、クラスの @x
      writes = @nodes.select { |x| x.class.name.match?(/::InstanceVariable\w*(?:Write|Target)/) && x.name == n.name }
      writes.reject! { |x| (SPACES + [Prism::SingletonClassNode]).include?(enclosing(x, *LATER, *SPACES, Prism::SingletonClassNode).class) }
      written(writes, n).then { known(_1, "instance-variable") }
    end

    # クラスの関数の中の `@x`（クラス自身の変数）。代入が動いたかどうかを、グローバル変数に覚える
    def class_ivar(n)
      k = enclosing(n, *SPACES)
      raise Unknown if @strict || k.nil? || enclosing(n, Prism::DefNode).receiver.then { |r| r && !r.is_a?(Prism::SelfNode) } || code.match?(/\b(?:instance_variable_set|remove_instance_variable|instance_eval|instance_exec|class_eval|class_exec|module_eval|module_exec|define_singleton_method|dup|clone|Class\.new)\b/n)
      raise Unknown if @nodes.of(*SPACES).any? { |c| c.name == k.name && (c.is_a?(Prism::ModuleNode) || !c.equal?(k) && scope(c) != scope(k)) || (c.is_a?(Prism::ClassNode) && c.superclass.respond_to?(:name) && c.superclass.name == k.name) }

      same = @nodes.select { |x| x.class.name.match?(/::InstanceVariable\w*(?:Write|Target)/) && x.name == n.name }
      # `attr_writer` などは、クラスの関数にも、上のクラスや extend したモジュールにもなりうる
      raise Unknown if @nodes.grep(Prism::CallNode).any? { |c| %i[attr attr_writer attr_accessor].include?(c.name) && (c.arguments&.arguments || []).any? { |a| !literal_text?(a) || "@#{a.unescaped}" == n.name.to_s } }
      # モジュールのメソッドは、extend したクラスを self にして動きうる
      raise Unknown if code.match?(/\bextend\b/n) && same.any? { |x| enclosing(x, *SPACES).is_a?(Prism::ModuleNode) }

      writes = same.select { |x| (d = enclosing(x, Prism::DefNode, *SPACES, Prism::SingletonClassNode)) && enclosing(x, *SPACES)&.name == k.name && (d.is_a?(Prism::DefNode) ? singleton_def?(d) : !d.is_a?(Prism::SingletonClassNode)) }
      # クラスの外に書いた `def C.f` や、上のクラスの関数も、このクラスの変数に値を入れる
      raise Unknown if (same - writes).any? do |x|
        d = enclosing(x, Prism::DefNode)
        d && (d.receiver || enclosing(d, Prism::SingletonClassNode)) && (enclosing(x, *SPACES).nil? || k.is_a?(Prism::ClassNode) && k.superclass)
      end
      # `@x &&= v` は、ないものを作らない
      writes.reject! { |x| x.is_a?(Prism::InstanceVariableAndWriteNode) }
      return nil if writes.empty?
      raise Unknown if writes.any? { |w| w.class.name.end_with?("TargetNode") || heredocs_in?(w) }

      @class_flags ||= {}
      x = @class_flags[[k.name, n.name]] ||= begin
        g = "$#{temp}"
        writes.each { |w| @edits[w] = -> { (t = temp) && "(#{t} = (".b + inner(w) + "); #{g} = true; #{t})".b } }
        g
      end
      known(x, "instance-variable")
    end

    # writes のどれかが、n の前に必ず動いているか。どれも動いていないなら false
    def written(writes, n)
      # `x &&= v` は、ないものを作らない
      writes = writes.reject { _1.class.name.end_with?("AndWriteNode") }
      return false if writes.empty?
      return true if writes.any? { |w| sure?(w) && (before?(w, n) || quiet_until?(n, w)) }
      return false if not_yet?(writes, n)

      flag(writes)
    end

    # 定義の文が動いたかどうかを、グローバル変数に覚える。その変数の名前を返す
    def flag(writes)
      raise Unknown if @strict || !writes.all? { |w| flaggable?(w) }

      @flags[writes[0]] ||= begin
        x = "$#{temp}"
        writes.each do |w|
          # クラスの文と、最後の文は、前で覚える
          early = SPACES.include?(w.class) || @parent[w].body.last.equal?(w)
          plain = @parent[@parent[w]].is_a?(Prism::ProgramNode) || SPACES.include?(@parent[@parent[w]].class)
          @edits[w] = lambda do
            t = early ? "#{x} = true; ".b + inner(w) : inner(w) + "; #{x} = true".b
            plain ? t : "(".b + t + ")".b
          end
        end
        x
      end
    end

    def flaggable?(w)
      return false unless @parent[w].is_a?(Prism::StatementsNode) && !@edits.key?(w) && !heredocs_in?(w) || @flags.key?(w)
      return true if w.is_a?(Prism::ClassNode) && w.superclass.nil? || w.is_a?(Prism::ModuleNode)

      (w.is_a?(Prism::ConstantWriteNode) || w.is_a?(Prism::GlobalVariableWriteNode)) && (constant?(w.value) || !@parent[w].body.last.equal?(w))
    end

    # ある・ない（true・false）か、覚えた変数の名前から、`defined?` の値
    def known(found, word) = found.is_a?(String) ? "#{found} ? #{str(word)} : nil" : found && str(word)

    # n が上から読むときに動き、writes がどれもその後にあるか。`X = 1 unless defined?(X)` の代入も後
    def not_yet?(writes, n) = now?(n) && writes.all? { |w| w.location.start_offset > n.location.start_offset || guarded?(w, n) }

    def guarded?(w, n)
      up = @parent[n]
      up = @parent[up] until up.nil? || (up.is_a?(Prism::IfNode) || up.is_a?(Prism::UnlessNode)) && within?(w, up.statements)
      !up.nil? && within?(n, up.predicate)
    end

    def within?(n, outer)
      n = @parent[n] until n.nil? || n.equal?(outer)
      !n.nil?
    end

    # def の中の n が、文 w より前には動かないか（n を囲む文から w まで、定義しかない）
    def quiet_until?(n, w)
      return false if enclosing(n, Prism::DefNode).nil?

      top = @root.statements.body
      from, to = [n, w].map { |x| top.index { |s| within?(x, s) } }
      from < to && top[from...to].all? { quiet?(_1) } && defines_only?(top[to])
    end

    # クラスの名前は、本体に入る前に決まる
    def before?(a, b) = (SPACES.include?(a.class) ? a.constant_path : a).location.end_offset <= b.location.start_offset

    # トップレベルとクラスの本体の文だけをたどって着くか（ファイルを上から読むときに1度だけ、必ず動く）
    def sure?(n)
      up = @parent[n]
      up = @parent[up] while up.is_a?(Prism::StatementsNode) || SPACES.include?(up.class) || up.is_a?(Prism::ConstantWriteNode)
      up.is_a?(Prism::ProgramNode)
    end

    # ファイルを上から読むときに、書いた場所で動くか
    def now?(n) = enclosing(n, *LATER, Prism::WhileNode, Prism::UntilNode, Prism::ForNode).nil?

    # --- 定数 ---

    # 定数を作るノードと、その名前の並び
    def definitions
      @definitions ||= @nodes.filter_map do |n|
        c = nil
        path = case n
               when *SPACES, Prism::ConstantPathWriteNode, Prism::ConstantPathTargetNode, Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode
                 c = n.respond_to?(:constant_path) ? n.constant_path : n.respond_to?(:target) ? n.target : n
                 names(c)
               when Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode then [n.name]
               end
        [n, path && scope(n) + path] if path || c
      end
    end

    # `A::B` の名前の並び。`::A` や、名前だけでないものは nil
    def names(c)
      return [c.name] if c.is_a?(Prism::ConstantReadNode)
      return nil unless c.is_a?(Prism::ConstantPathNode) && c.parent

      up = names(c.parent)
      up && up + [c.name]
    end

    # n を囲むクラス・モジュールの名前の並び
    def scope(n)
      c = enclosing(n, *SPACES)
      return [] if c.nil?
      raise Unknown if enclosing(n, Prism::SingletonClassNode)

      scope(c) + (names(c.constant_path) || raise(Unknown))
    end

    def constant(n) = checked { look_up(n) }

    def checked
      raise Unknown if definitions.any? { _1[1].nil? }

      found = yield
      # このファイルにないモジュールやクラスから、名前の見えない定数を受け継ぐことがある
      raise Unknown if false == found && foreign?

      found
    end

    def foreign?
      return @foreign unless @foreign.nil?

      @foreign = @nodes.of(Prism::CallNode, Prism::ClassNode).any? do |n|
        case n
        when Prism::CallNode then %i[include extend prepend].include?(n.name) && (n.arguments&.arguments || []).any? { !plain_module?(_1) }
        when Prism::ClassNode then n.superclass && !own_superclass?(n) && !n.superclass.slice.b.match?(/\A(?:Object|\w*(?:Error|Exception))\z/n)
        end
      end
    end

    # 定数を持たない組み込みのモジュールか、このファイルのモジュール
    def plain_module?(m)
      %w[Comparable Enumerable Kernel].include?(m.slice) || !(path = names(m)).nil? && !CORE.include?(path[0].to_s) && definitions.any? { |d, p| p&.last == path.last && d.is_a?(Prism::ModuleNode) }
    end

    def look_up(n)
      rooted = n.is_a?(Prism::ConstantPathNode) && n.parent.nil?
      return top_constant(n, n.name) if rooted || n.is_a?(Prism::ConstantReadNode) && definitions.none? { |_, p| p.size > 1 && p.last == n.name }
      return inner_constant(n) if n.is_a?(Prism::ConstantReadNode)

      raise Unknown unless n.parent.is_a?(Prism::ConstantReadNode) || n.parent.is_a?(Prism::ConstantPathNode)
      return false unless settled(n.parent)

      path = names(n) || (n.parent.is_a?(Prism::ConstantPathNode) && n.parent.parent.nil? ? [n.parent.name, n.name] : raise(Unknown))
      found = definitions.select { |_, p| p.last == n.name }
      # 頭の名前がトップレベルのものだと言えるときだけ
      raise Unknown if CORE.include?(path[0].to_s) || definitions.any? { |_, p| p.size > 1 && p.last == path[0] }

      # 途中の名前に別のものを代入し直していれば、書いたとおりの場所を指すとは限らない
      raise Unknown if (1...path.size).any? { |k| definitions.any? { |d, p| p == path[0, k] && !SPACES.include?(d.class) } && definitions.any? { |d, p| p == path[0, k] && SPACES.include?(d.class) } }

      exact = found.select { |_, p| p == path }
      return written(exact.map(&:first), n) if exact.any?
      # 継承や include があれば、別の場所の定数が見えることがある。`A::String` は Object の定数を見ない
      raise Unknown if found.any? { |_, p| p.size > 1 } || CORE.include?(n.name.to_s)

      parent = definitions.select { |_, p| p == path[0..-2] }.map(&:first)
      raise Unknown unless parent.all? { |c| c.is_a?(Prism::ModuleNode) || c.is_a?(Prism::ClassNode) && own_superclass?(c) }

      false
    end

    # 上のクラスが、ないか、このファイルのクラス
    def own_superclass?(c) = c.superclass.nil? || (c.superclass.is_a?(Prism::ConstantReadNode) && !CORE.include?(c.superclass.name.to_s))

    # 定数があるかどうかが、動かさなくても決まるときだけ
    def settled(n)
      before, @strict = @strict, true
      constant(n)
    ensure
      @strict = before
    end

    def top_constant(n, name)
      raise Unknown if ONLY_CRUBY.include?(name.to_s)
      return true if CORE.include?(name.to_s)
      return false if not_yet?(definitions.filter_map { |d, p| d if p.last == name }, n)

      written(definitions.select { |_, p| p == [name] }.map(&:first), n)
    end

    # クラスの中の定数の名前。書いた場所の外側のどれかに、必ず先に作ったものがあるときだけ
    def inner_constant(n)
      here = scope(n)
      return false if !CORE.include?(n.name.to_s) && !ONLY_CRUBY.include?(n.name.to_s) && not_yet?(definitions.filter_map { |d, p| d if p.last == n.name }, n)

      hit = definitions.any? { |d, p| p.last == n.name && p.size - 1 <= here.size && here.take(p.size - 1) == p[0..-2] && sure?(d) && before?(d, n) }
      hit || raise(Unknown)
    end

    # --- 呼び出し ---

    def call(n)
      return str("expression") if n.block.is_a?(Prism::BlockNode)
      raise Unknown if n.block || n.safe_navigation?

      cs = conditions(plain_arguments(n)) or return nil
      return finish(cs, own?(n) && str("method")) if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
      return finish(cs, class_method(n)) if n.receiver.is_a?(Prism::ConstantReadNode)

      # 下で `respond_to?` を呼ぶので、自作の `respond_to?` があるファイルでは読まない（CRuby の `defined?` は、先にメソッドを直に探す）
      raise Unknown if code.match?(/\bprotected\b|(?:\bdef\s[^\n;(]*?|[:"']|\balias\s+)respond_to\?/n)
      more, subject = chain(n.receiver)
      return nil if more.nil?
      if %i[! == != equal? __id__ __send__].include?(n.name) || (n.name.start_with?("instance_variable") && Object.public_method_defined?(n.name) && !defined_names.include?(n.name))
        raise Unknown if code.match?(/\bprivate\b/n)

        # 受け手の呼び出しは動かす。例外が出れば nil
        risky = risky?(n.receiver)
        return finish(cs + more + (risky ? ["[#{subject}].size == 1"] : []), str("method"), risky)
      end

      finish(cs + more + ["(#{subject}).respond_to?(#{symbol(n.name)})"], str("method"), risky?(n.receiver))
    end

    def plain_arguments(n)
      as = n.arguments&.arguments || []
      # キーワード引数は、書いたキーと値が全部定義されていれば、あることになる
      as = as.flat_map { |x| x.is_a?(Prism::KeywordHashNode) ? x.elements.flat_map { |e| e.is_a?(Prism::AssocNode) && !e.value.is_a?(Prism::ImplicitNode) ? [e.key, e.value] : e.is_a?(Prism::AssocSplatNode) && e.value ? [e.value] : raise(Unknown) } : [x] }
      raise Unknown if as.any? { |x| x.is_a?(Prism::SplatNode) || x.is_a?(Prism::ForwardingArgumentsNode) }

      as
    end

    def finish(conditions, value, risky = false)
      return nil unless value
      return value if conditions.empty?

      test = conditions.join(" && ")
      # 確かめる間に例外が起きれば、定義がないことになる
      risky ? "(begin; #{test}; rescue Exception; false; end) ? #{value} : nil" : "#{test} ? #{value} : nil"
    end

    def symbol(name) = name.match?(/\A[A-Za-z_]\w*[?!]?\z/) ? ":#{name}" : ":#{name.to_s.dump}"

    # 受け手 r を確かめる条件の並びと、その値の文面。`a.b.c` では、a を1度だけ動かし、その値をそのまま使う
    def chain(r)
      v = value(r) or return nil
      if r.is_a?(Prism::CallNode) && r.receiver && !r.receiver.is_a?(Prism::SelfNode) && !r.receiver.is_a?(Prism::ConstantReadNode)
        # ブロックつきの受け手は、ブロックも動かす
        raise Unknown if r.block

        cs = conditions(plain_arguments(r)) or return nil
        more, subject = chain(r.receiver)
        x = temp
        raise Unknown if r.arguments&.arguments&.any?(Prism::KeywordHashNode)

        as = plain_arguments(r).map { text(_1) }.join(", ")
        raise Unknown unless r.name.match?(/\A[A-Za-z_]\w*[?!]?\z/)

        [cs + more + ["(#{x} = #{subject}).respond_to?(#{symbol(r.name)})"], "#{x}.#{r.name}#{"(#{as})" unless as.empty?}"]
      else
        [v.match?(ALWAYS) ? [] : ["!(#{v}).nil?"], text(r)]
      end
    end

    def risky?(r) = descendants(r).any?(Prism::CallNode)

    # 受け手のない（か self への）呼び出しの名前が、いつもあるか。決まらなければ Unknown
    def own?(n)
      name = n.name
      # `self.f` では、private のメソッドはないことになる
      shown = n.receiver.nil?
      raise Unknown if !shown && code.match?(/\b(?:private|public|module_function)\b/n)
      d = enclosing(n, Prism::DefNode)
      c = enclosing(n, *SPACES)
      raise Unknown if enclosing(n, Prism::SingletonClassNode) || d&.receiver && !d.receiver.is_a?(Prism::SelfNode)
      if MODULE_ONLY.include?(name.to_s)
        raise Unknown if !shown || defined_names.include?(name)

        main = %i[private public include define_method using].include?(name)
        # トップレベルの def は、main でもほかのオブジェクトでも動く
        raise Unknown if main && d && c.nil?

        return d.nil? && (c || main) || (raise Unknown if d.nil? || d.receiver)
      end

      defs = @nodes.grep(Prism::DefNode).select { |x| x.name == name }
      top = defs.any? { |x| x.receiver.nil? && @parent[@parent[x]].is_a?(Prism::ProgramNode) && before?(x, n) }
      return true if shown && top
      # `Integer(x)` など。CoreMethods の表には、大文字で始まる名前がない
      return true if shown && %i[Integer Float String Array Hash Rational Complex].include?(name) && !defined_names.include?(name)
      return true if BasicObject.public_method_defined?(name)
      return shown || Object.public_method_defined?(name) if CoreMethods::OBJECT.include?(name.to_s) && (shown || !defined_names.include?(name))
      return true if c && d && defs.any? { |x| owner(x).equal?(c) && x.receiver.nil? == d.receiver.nil? && (before?(x, d) || quiet_body?(c)) }
      return true if c && d && d.receiver.nil? && accessors(c).include?(name) && quiet_body?(c)
      return true if c.is_a?(Prism::ClassNode) && d && d.receiver.nil? && inherited_def?(c, defs, n)
      raise Unknown if mixed_in?(name)
      return false if !shown && top && defs.size == 1 && !symbols_defined.include?(name)
      return false if defs.any? && !symbols_defined.include?(name) && not_yet?(defs, n)
      raise Unknown if defined_names.include?(name) || defs.any?
      raise Unknown if @nodes.any? { |k| k.is_a?(Prism::ClassNode) && k.superclass && !own_superclass?(k) || SPACES.include?(k.class) && names(k.constant_path)&.size == 1 && CORE.include?(k.constant_path.name.to_s) }
      raise Unknown if c && d.nil? || d&.receiver

      false
    end

    # 上のクラスのどれかが、n より前に必ず定義しているか
    def inherited_def?(c, defs, n)
      seen = []
      while (c = parent_class(c)).is_a?(Prism::ClassNode) && !seen.include?(c)
        seen << c
        return true if defs.any? { |x| x.receiver.nil? && owner(x).equal?(c) } && sure?(c) && before?(c, n)
      end
      false
    rescue Unknown
      false
    end

    # def を直接持つクラス
    def owner(d)
      up = @parent[d]
      up = @parent[@parent[up]] if up.is_a?(Prism::ArgumentsNode)
      up.is_a?(Prism::StatementsNode) && SPACES.include?(@parent[up].class) ? @parent[up] : nil
    end

    # クラスの本体に直接書いた attr_reader などの名前
    def accessors(c)
      (c.body.is_a?(Prism::StatementsNode) ? c.body.body : []).grep(Prism::CallNode).select { |n| n.receiver.nil? && %i[attr_reader attr_writer attr_accessor].include?(n.name) }
                                                             .flat_map { |n| (n.arguments&.arguments || []).flat_map { |a| [*(a.unescaped.to_sym unless n.name == :attr_writer), *(:"#{a.unescaped}=" unless n.name == :attr_reader)] } }
    end

    # include や extend した、このファイルにないモジュールのどれかが、メソッド name を持つか
    def mixed_in?(name)
      @nodes.grep(Prism::CallNode).any? do |c|
        %i[include extend prepend].include?(c.name) && (c.arguments&.arguments || []).any? do |m|
          next false if m.is_a?(Prism::SelfNode)
          next true unless m.is_a?(Prism::ConstantReadNode) || m.is_a?(Prism::ConstantPathNode)
          next false if definitions.any? { |_, p| p&.last == m.name }

          mod = Object.const_defined?(m.name) && Object.const_get(m.name)
          !mod.is_a?(Module) || mod.method_defined?(name) || mod.private_method_defined?(name)
        end
      end
    end

    def literal_text?(a) = a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)

    # `alias g f` で定義するものも入れる
    def symbols_defined = @symbols_defined ||= super + @nodes.grep(Prism::AliasMethodNode).filter_map { |a| a.new_name.unescaped.to_sym if a.new_name.is_a?(Prism::SymbolNode) }

    def quiet_body?(c) = c.body.is_a?(Prism::StatementsNode) && c.body.body.all? { quiet?(_1) }

    # `C.f`
    def class_method(n)
      k = n.receiver
      return nil unless settled(k)

      cs = definitions.select { |_, p| p == [k.name] }.map(&:first)
      # 組み込みのクラスは、どのクラスにもある名前だけ
      return str("method") if cs.empty? && CORE.include?(k.name.to_s) && Object.const_get(k.name).is_a?(Module) && %i[name to_s inspect hash class ==].include?(n.name) && !defined_names.include?(n.name)
      return str("method") if cs.empty? && %i[Object String Array Hash].include?(k.name) && n.name == :new && !defined_names.include?(:new)
      raise Unknown if cs.empty? || CORE.include?(k.name.to_s) || cs.any? { !SPACES.include?(_1.class) || scope(_1).any? }
      raise Unknown if code.match?(/\b(?:private|protected|private_class_method)\b/n)

      defs = @nodes.grep(Prism::DefNode).select { |x| x.name == n.name }
      return str("method") if defs.any? { |x| x.receiver.is_a?(Prism::SelfNode) && cs.any? { |c| owner(x).equal?(c) && before?(c, n) } }
      return str("method") if defs.any? { |x| x.receiver.is_a?(Prism::ConstantReadNode) && x.receiver.name == k.name && sure?(x) && before?(x, n) }
      return str("method") if %i[name to_s inspect hash class == is_a? ancestors].include?(n.name) || cs[0].is_a?(Prism::ClassNode) && %i[new allocate superclass].include?(n.name)
      raise Unknown if mixed_in?(n.name) || defined_names.include?(n.name) && !(not_yet?(defs, n) && !symbols_defined.include?(n.name)) || CoreMethods::OBJECT.include?(n.name.to_s) || Class.method_defined?(n.name) || Class.private_method_defined?(n.name) || cs.any? { |c| c.is_a?(Prism::ClassNode) && !own_superclass?(c) }

      nil
    end

    # --- 動かない枝 ---

    # 式 n の真偽が決まるか。true・false か、決まらなければ nil
    def truth(n)
      case n
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1 ? truth(n.body.body[0]) : nil
      when Prism::DefinedNode
        return nil unless @values.key?(n)

        v = @values[n]
        v.nil? ? false : (true if v.match?(ALWAYS))
      when Prism::AndNode
        l = truth(n.left)
        false == l ? false : (truth(n.right) if l)
      when Prism::OrNode
        l = truth(n.left)
        true == l ? true : (truth(n.right) if false == l)
      when Prism::CallNode
        return @found[n].is_a?(String) ? nil : @found[n] if @found.key?(n)

        t = truth(n.receiver) if n.name == :! && n.arguments.nil?
        t.nil? ? nil : !t
      end
    end

    # d の値で真偽が決まる、いちばん外側の `&&`・`||`・if・unless を、動く側だけにする
    def fold(d)
      n = d
      loop do
        up = @parent[n]
        up = @parent[up] while up.is_a?(Prism::StatementsNode) && up.body.size == 1 && @parent[up].is_a?(Prism::ParenthesesNode)
        case up
        when Prism::AndNode, Prism::OrNode then operator(up) if up.left.equal?(n)
        when Prism::IfNode, Prism::UnlessNode
          return branch(up) if up.predicate.equal?(n)

          return
        when Prism::ParenthesesNode then nil
        when Prism::CallNode then return unless up.name == :!
        else return
        end
        n = up
      end
    end

    def operator(n)
      t = truth(n.left)
      return if t.nil?

      kept = t == n.is_a?(Prism::AndNode) ? n.right : n.left
      return if binds?(kept.equal?(n.left) ? n.right : n.left)

      @edits[n] = -> { "(#{text(kept)})" }
    end

    # 外した枝の代入が、外の変数を作っているか
    def binds?(n) = n && descendants(n).any? { |x| x.class.name.match?(/::LocalVariable\w*(?:Write|Target)Node\z/) }

    def branch(n)
      t = truth(n.predicate)
      return if t.nil? || n.is_a?(Prism::IfNode) && n.if_keyword_loc&.slice == "elsif"

      rest = n.is_a?(Prism::IfNode) ? n.subsequent : n.else_clause
      kept, gone = t == n.is_a?(Prism::IfNode) ? [n.statements, rest] : [rest, n.statements]
      return if binds?(gone) || kept.is_a?(Prism::IfNode)

      kept = kept.statements if kept.is_a?(Prism::ElseNode)
      return if kept && heredocs_in?(kept) || gone && heredocs_in?(gone)

      line = ->(at) { @src.byteslice(n.location.start_offset, at - n.location.start_offset).count("\n") }
      @edits[n] = lambda do
        lines = n.slice.b.count("\n")
        next "(nil#{"\n" * lines})" if kept.nil?

        above = "\n" * line.(kept.location.start_offset)
        body = render(kept.location.start_offset, kept.location.end_offset, [kept])
        below = "\n" * (lines - above.size - body.count("\n"))
        @parent[n].is_a?(Prism::StatementsNode) && !@parent[@parent[n]].is_a?(Prism::ParenthesesNode) ? "#{above}#{body}#{below}" : "(#{above}#{body}#{below})"
      end
    end
  end
end
