# frozen_string_literal: true

require_relative "source_rewrite_core_facts"
require_relative "source_rewrite_implicit"
require_relative "source_rewrite_modules"
require_relative "source_rewrite_core_subclass"
require_relative "source_rewrite_core_view"
require_relative "source_rewrite_core_traps"

module SourceRewrite
  # 組み込みのクラスを開いて足した（置き換えた）メソッドを、トップレベルのメソッドと、受け手を見て呼び分ける関数に書き換える
  # （docs/decisions/2026-12-23-core-class-rewrite.md）。
  #
  #   class Array; def second = self[1]; end     def __sr_Array_second(__sr_self) = __sr_self[1]
  #   x.second                                   __sr_on_second(x)
  #   x.each_pair2 { |a| p a }                   (x.is_a?(Array) ? __sr_Array_each_pair2(x) { |a| p a } : …)
  #
  # `__sr_on_second(r)` は、r が Array なら足したメソッドを呼ぶ。ほかの値では、組み込みかこのファイルのクラスが同じ名前のメソッドを持つなら
  # `r.second` を呼び、どこにもなければ（Ruby では NoMethodError）意味論の対象外の印を通る。
  #
  # 組み込みのメソッドが中で呼ぶ名前（`to_s`・`each` など）は、このファイルの操作が中で呼ばないときと、呼び出しを文面に書き出せるときだけ扱う
  # （source_rewrite_implicit.rb）。
  class CorePass < Pass
    include CoreFacts
    include ImplicitCalls
    include CoreSubclass
    include CoreIvars
    include CoreView
    include CoreTraps
    include Prelude

    # 1つのメソッドの定義。klass は開いたクラス、stmt はそのトップレベルの文
    # 組み込みのメソッドの別名（`alias old_size size`）なら、node は nil で original がその名前
    # open は、足した文（開いたクラス）
    Method = Struct.new(:klass, :name, :node, :original, :open, :ivar, :hidden) do
      def params = node&.parameters
      def requireds = params ? params.requireds.size + params.posts.size : 0
      def optionals = params ? params.optionals.size : 0
      # 引数の数が合わないときの文面の「expected」
      def expected = ivar ? (writer? ? "1" : "0") : params&.rest ? "#{requireds}+" : optionals.zero? ? requireds.to_s : "#{requireds}..#{requireds + optionals}"
      def keywords? = !params.nil? && (params.keywords.any? || !params.keyword_rest.nil?)
      def writer? = !ivar.nil? && ivar.end_with?("=")
      def takes?(n) = ivar ? n == (writer? ? 1 : 0) : node.nil? || n >= requireds && ((params && params.rest) || n <= requireds + optionals)
    end

    # メソッドを名前で引く・一覧にする・定義の場所を見るもの
    REFLECTION = /\b(?:instance_methods|public_methods|singleton_methods|private_instance_methods|public_instance_methods|methods|method_defined\?|public_method_defined\?|private_method_defined\?|instance_method|public_instance_method|define_method|define_singleton_method|method_missing|respond_to_missing\?|source_location|__method__|caller|caller_locations|backtrace|refine|using|undef|undef_method|remove_method|ObjectSpace|TracePoint|set_trace_func|instance_eval|instance_exec|class_eval|module_eval|class_exec|module_exec|eval|binding|super_method|const_get|const_set|DelegateClass|Ractor|class_variable_get|method_added|protected)(?!\w)/n
    # `C.prepend(M)`。文字列の `s.prepend(t)` は数えない
    PREPEND = /(?<!\.)\bprepend\b|\.prepend\b[ (]*[A-Z]/n
    # 名前の値からメソッドを呼ぶもの
    BY_NAME = %i[send __send__ public_send method public_method respond_to? inject reduce enum_for to_enum alias_method instance_variable_get].freeze
    # 名前でなく記号で呼ぶメソッドのうち、扱うもの
    OPERATORS = %i[[] []= << + - * / % ** & | ^ >> < > <= >= == === <=> ! =~ -@ +@ ~].freeze
    # 引数のない操作
    UNARY = { :! => "!", :-@ => "-", :+@ => "+", :~ => "~" }.freeze
    # ユーザーのクラスの親か、include できるモジュールになるもの
    GENERAL = %i[Object Kernel BasicObject Comparable Enumerable].freeze
    # 値を1つずつブロックに渡す組み込みのメソッド（`&:m` を `{ |x| m(x) }` に直せる）
    ONE = YieldPass::ONE - %i[each_index]
    # 引数がなければ、値を1つずつ渡すもの
    KEYED = %i[transform_keys transform_keys! transform_values transform_values!].freeze

    private

    def plan
      @subs = {}
      @opens = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| open?(n) || sub?(n) }
      return if @opens.empty? || @opens.all? { |n| natural?(n) } && !spread_natural?
      raise GiveUp if reflects? || code.gsub(/\bdef prepend\b/n, "").match?(PREPEND) || (code.match?(/\.prepend\b/n) && code.include?("Module.new")) || code.include?("BasicObject") || @nodes.grep(Prism::DefNode).any? { |n| HOOKS.include?(n.name) }

      @aliases = []
      @mixed = []
      @inits = {}
      @class_functions = {}
      @known = []
      @owners = {}.compare_by_identity
      @methods = @opens.flat_map { |n| methods_of(n) }
      @opens += @mixed
      @groups = @methods.group_by(&:name)
      # `<=>` と `cmp` のように、足す関数の名前が同じになるもの
      raise GiveUp if @groups.keys.map { SourceRewrite.plain_name(_1) }.uniq.size < @groups.size
      # `!(1..3)` は、Range でなく、行番号と比べるフリップフロップ
      raise GiveUp if @groups.key?(:!) && @nodes.any?(Prism::FlipFlopNode)
      check_order
      own_copies
      check_names
      raise GiveUp if @methods.any? { overridden_alias?(_1) }
      @methods += @inits.values
      @helpers = {}
      @choices = {}
      @opens.each { |n| @edits[n] = -> { opened_text(n) } }
      @takes_block = {}.compare_by_identity
      @methods.select(&:node).uniq { _1.node.__id__ }.each { |m| method_body(m) }
      @nodes.each { |n| call(n) }
      spell_calls
      @class_functions.each { |k, d| class_function(k, d) }
      sub_uses
      class_values if @subclass_values
      raise GiveUp if @class_shown && class_tested?
      set_traps
      trap_keys
      put_helpers
    rescue GiveUp
      @edits.clear
    end

    # 定義と呼び出しの様子を読むか、self を変える書き方があるか。文字列の途中にあるだけの語は数えない
    def reflects?
      words = code.scan(REFLECTION).uniq
      return false if words.empty?

      spoken = @nodes.of(Prism::StringNode).flat_map { |n| n.unescaped.b.scan(REFLECTION) }.uniq
      words.reject! { |w| spoken.include?(w) && w.match?(/\A[a-z_]+\??\z/) && !%w[undef __method__].include?(w) && @nodes.none? { |n| n.is_a?(Prism::DefNode) ? n.name.to_s == w : mentioned_names(n).include?(w.to_sym) } }
      # Object で定義し直したら、ふつうの名前と同じに扱える
      words.reject! { |w| %w[methods singleton_methods public_methods].include?(w) && OBJECTS.any? { |k| @opens.any? { |o| o.name == k && (o.body&.body || []).any? { |d| d.is_a?(Prism::DefNode) && d.name.to_s == w } } } && @nodes.none? { |n| !n.is_a?(Prism::CallNode) && mentioned_names(n).include?(w.to_sym) } }
      words -= EVALS if (words & EVALS).any? && (evals_apart? || handed_evals_apart?)
      # 書き換えても、def のある行は変わらない。足した名前を渡す `method` は check_names が断る
      words -= %w[source_location]
      words.any?
    end

    EVALS = %w[instance_eval instance_exec].freeze

    # self を変えるブロックが、その self に、足した名前をレシーバなしで呼ばず、インスタンス変数にも触らないか（`self.f` は、動くときの self を見て
    # 呼び分けるので、そのままでよい）
    def evals_apart?
      added = @opens.flat_map { |o| descendants(o).flat_map { |d| d.is_a?(Prism::DefNode) ? [d.name] : d.is_a?(Prism::CallNode) ? (d.arguments&.arguments.to_a.grep(Prism::SymbolNode).map { _1.unescaped.to_sym }) : called_names(d) } }
      return false if @subs.any? || @opens.any? { |o| descendants(o).any? { |d| EVALS.include?((d.name if d.is_a?(Prism::CallNode)).to_s) || d.is_a?(Prism::CallNode) && %i[include extend].include?(d.name) } }

      @nodes.none? do |n|
        next false unless mentioned_names(n).any? { |w| EVALS.include?(w.to_s) }
        next true unless n.is_a?(Prism::CallNode) && n.receiver && n.block.is_a?(Prism::BlockNode)

        descendants(n.block).any? do |x|
          x.class.name.include?("InstanceVariable") || x.is_a?(Prism::DefNode) || x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) ||
            (x.is_a?(Prism::CallNode) && x.receiver.nil? && added.include?(x.name)) || (x.is_a?(Prism::BlockArgumentNode) && added.any?)
        end
      end
    end

    # `class String; def ev(&b) = instance_eval(&b); end` のように、受け取ったブロックをそのまま渡すだけで、そこに届きうるブロックが、
    # どれも足した名前をレシーバなしで呼ばず、インスタンス変数にも触らないか
    def handed_evals_apart?
      sites = @nodes.select { |n| mentioned_names(n).any? { |w| EVALS.include?(w.to_s) } }
      return false unless @subs.empty? && sites.all? { |c| c.is_a?(Prism::CallNode) && c.block.is_a?(Prism::BlockArgumentNode) && c.block.expression && block_parameter?(c.block) }

      # 受け取ったブロックの self を変えうるメソッドの名前。同じ名前のものは区別しない
      names = sites.map { |c| enclosing(c, Prism::DefNode).name }
      passes = @nodes.grep(Prism::CallNode).select { |c| c.block.is_a?(Prism::BlockArgumentNode) }
      loop do
        more = passes.select { |c| names.include?(c.name) && block_parameter?(c.block) }.filter_map { |c| enclosing(c, Prism::DefNode)&.name } - names
        break if more.empty?

        names |= more
      end
      return false if @nodes.any? { |n| !n.is_a?(Prism::CallNode) && !n.is_a?(Prism::DefNode) && mentioned_names(n).intersect?(names) || n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) }
      # 変数に入れた Proc を渡すと、どのブロックが届くかわからない
      return false unless passes.all? { |c| !names.include?(c.name) || c.block.expression.is_a?(Prism::SymbolNode) || block_parameter?(c.block) }

      added = @opens.flat_map { |o| (o.body&.body || []).map { |d| d.is_a?(Prism::DefNode) ? d.name : raise(GiveUp) } }
      @nodes.grep(Prism::CallNode).select { |c| names.include?(c.name) && c.block.is_a?(Prism::BlockNode) }.all? do |c|
        @opens.none? { |o| descendants(o).include?(c) } && descendants(c.block).none? do |x|
          x.class.name.match?(/InstanceVariable|Super|DefNode|ClassNode|ModuleNode|YieldNode/) || x.is_a?(Prism::BlockArgumentNode) || (x.is_a?(Prism::CallNode) && x.receiver.nil? && added.include?(x.name))
        end
      end
    end

    def open?(n)
      return false unless (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.name)
      # FiberPass・ExitPass・ThreadPass・StreamPass・FilePass・ErrnoPass が置くクラス。このまま残す（意味論はどれも知らない）
      return false if (%i[FiberError SystemExit SystemCallError].include?(n.name) && n.body.nil?) || (%i[Fiber Thread IO File Dir Errno Process].include?(n.name) && n.body&.body&.first.then { |d| d.is_a?(Prism::DefNode) && d.name == :__sr_library })

      raise GiveUp unless @parent[@parent[n]].is_a?(Prism::ProgramNode) && (n.body.nil? || n.body.is_a?(Prism::StatementsNode))
      raise GiveUp if heredocs_in?(n)
      # File が自分で持つメソッド（`size` など）は、IO を開き直しても変わらない
      raise GiveUp if n.name == :IO && code.match?(/\b(?:File|open)\b/n) && n.body&.body.to_a.any? { |d| d.is_a?(Prism::DefNode) && File.instance_methods(false).include?(d.name) }
      k = core(n.name)
      # クラスとモジュールの値のメソッドは、`C.m` の形の呼び出しに届く
      raise GiveUp if n.is_a?(Prism::ClassNode) != k.is_a?(Class) || k <= Module && !class_methods_known?(n)
      s = n.superclass if n.is_a?(Prism::ClassNode)
      raise GiveUp unless s.nil? || (s.is_a?(Prism::ConstantReadNode) && s.name == k.superclass&.name&.to_sym)

      true
    end

    # `class Class`・`class Module` に足したメソッドが、値にしたクラスか、名前を書いたクラスへの呼び出しにだけ届くか
    def class_methods_known?(n)
      names = (n.body&.body || []).map { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? ? d.name : raise(GiveUp) }
      @on_classes = true
      return false if names.any? { |name| Module.private_method_defined?(name) || !OVERRIDDEN.include?(name) && (Module.method_defined?(name) || Class.method_defined?(name)) }
      return false if code.match?(/\bextend\b/n) || (method_names & %i[class include? ==]).any? || !class_text_kept?

      @nodes.of(Prism::DefNode, Prism::CallNode).none? do |x|
        next names.include?(x.name) && (!x.receiver.nil? || enclosing(x, Prism::ClassNode, Prism::SingletonClassNode).is_a?(Prism::SingletonClassNode)) if x.is_a?(Prism::DefNode)
        next false unless names.include?(x.name) && (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode))

        d = enclosing(x, Prism::DefNode)
        k = enclosing(x, Prism::ClassNode, Prism::ModuleNode)
        # `self.f` は、動くときの self を見て呼び分ける。`f` だけの形も、Object に足した同じ名前があれば `self.f` と同じに書く
        next false if d && (x.receiver || @nodes.grep(Prism::DefNode).any? { |y| y.name == x.name && y.receiver.nil? && OBJECTS.include?(@parent[@parent[y]].then { |c| c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode) ? c.name : nil }) })

        k.nil? || d.nil? || !d.receiver.nil? || enclosing(x, Prism::SingletonClassNode)
      end
    end

    # クラスがもう持つ名前のうち、`class Class`・`class Module` での置き換えを読むもの
    OVERRIDDEN = %i[respond_to? ===].freeze

    # 値がクラスかどうかを見る `r.class.to_s` が、組み込みの to_s のままか
    def class_text_kept?
      return true unless method_names.include?(:to_s)

      ds = @nodes.grep(Prism::DefNode).select { |d| d.name == :to_s }
      # def のほかの書き方（attr_reader・Struct のメンバー・alias など）で作った to_s は、だれのものかを見ない
      ds.any? && @nodes.none? { |n| n.is_a?(Prism::AliasMethodNode) ? n.new_name.slice.delete_prefix(":") == "to_s" : n.is_a?(Prism::SymbolNode) && n.unescaped == "to_s" && !@parent[n].is_a?(Prism::BlockArgumentNode) } &&
        ds.all? { |d| d.receiver.nil? && (c = @parent[@parent[d]]).is_a?(Prism::ClassNode) && !%i[Object BasicObject Module Class].include?(c.name) }
    end

    # 組み込みのクラス。それを継承したこのファイルのクラスは、中身のない子クラスで代わりにする（親と、持っているメソッドを調べるため）
    def core(name) = @subs[name] || (Object.const_defined?(name) ? Object.const_get(name) : raise(GiveUp))

    BASES = %i[Array Hash String].freeze

    # `class S < Array` か
    def sub?(n)
      return false unless n.is_a?(Prism::ClassNode) && n.superclass.is_a?(Prism::ConstantReadNode) && n.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(n.name)

      up = n.superclass.name
      return false unless BASES.include?(up) || @subs.key?(up)
      # 後で開き直して足したメソッドを、前から持つものとして読んでしまう
      raise GiveUp if @nodes.of(Prism::ClassNode, Prism::ModuleNode).count { |k| (k.is_a?(Prism::ClassNode) || k.is_a?(Prism::ModuleNode)) && k.name == n.name } > 1
      raise GiveUp if heredocs_in?(n) || !@parent[@parent[n]].is_a?(Prism::ProgramNode) || !(n.body.nil? || n.body.is_a?(Prism::StatementsNode))

      @subs[n.name] = Class.new(core(up))
      true
    end

    # 意味論がそのまま読む形（harness/ast.rb の open_class_node）か
    def natural?(n)
      return false unless %i[Integer Float String].include?(n.name) && n.superclass.nil?

      (n.body&.body || []).all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? && d.parameters&.block.nil? && (n.name != :String || descendants(d).none? { _1.class.name.include?("InstanceVariable") }) && !d.name.end_with?("=") && !core(n.name).method_defined?(d.name) && !IMPLICIT_CALLERS.key?(d.name.to_s) && !top_level?(d.name) }
    end

    def top_level?(name) = @nodes.grep(Prism::DefNode).any? { |d| d.name == name && d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ProgramNode) }

    # 意味論がそのまま読む形のメソッドに、`*xs` を渡す呼び出しがあるか
    def spread_natural?
      names = @opens.flat_map { |n| (n.body&.body || []).map(&:name) }
      @nodes.grep(Prism::CallNode).any? { |c| c.receiver && names.include?(c.name) && (c.arguments&.arguments || []).any?(Prism::SplatNode) }
    end

    # 開いたクラスの本体の、メソッドの並び。private は、レシーバのある呼び出しがなければ、あってもなくても同じに動く
    def methods_of(n)
      hidden = false
      out = []
      (@building ||= []) << out
      (n.body&.body || []).each do |d|
        next if sub_member(n, d, out) || flag_set?(d)

        case d
        when Prism::DefNode
          out << method_of(n, d)
          out << Method.new(n.name, :message, d, nil, n) if d.name == :to_s && core(n.name) <= Exception
          hide(d.name, out) if hidden
        when Prism::AliasMethodNode then out << alias_of(n, d, d.new_name, d.old_name, out)
        when Prism::CallNode
          raise GiveUp unless d.receiver.nil? && d.block.nil?

          as = d.arguments&.arguments || []
          case d.name
          when :private, :public
            hidden = d.name == :private if as.empty?
            next if d.name == :public && as.any? && as.each { |a| publish(n, a, out) }

            as.each do |a|
              out << method_of(n, a) if a.is_a?(Prism::DefNode)
              name = a.is_a?(Prism::DefNode) ? a.name : (a.is_a?(Prism::SymbolNode) ? a.unescaped.to_sym : raise(GiveUp))
              out << hidden_native(n, name) if out.none? { _1.name == name }
              hide(name, out)
            end
            @edits[d] = -> { as[0].is_a?(Prism::DefNode) ? text(as[0]) : "" }
          when :alias_method
            raise GiveUp unless as.size == 2 && as.all? { name_literal?(_1) }
            out << alias_of(n, d, *as, out)
          when :include
            as.each { |a| out.concat(mixed_in(n, a)) }
            @edits[d] = -> { "" }
          when :extend then raise GiveUp unless as.all? { |a| empty_module?(n, a) }
          else raise GiveUp
          end
          @edits[d] ||= -> { "" }
        else raise GiveUp
        end
      end
      @known.concat(out)
      out
    end

    # DynamicDefPass が条件の中の def の代わりに置いた `$__sr_1 = 1 if c` か。c は、このクラスの値に届かない式
    def flag_set?(d)
      return false unless (d.is_a?(Prism::IfNode) && d.subsequent.nil? || d.is_a?(Prism::UnlessNode) && d.else_clause.nil?) && d.statements&.body&.all? { |s| s.is_a?(Prism::GlobalVariableWriteNode) && s.name.start_with?("$#{PREFIX}") && s.value.is_a?(Prism::IntegerNode) }

      descendants(d.predicate).none? { |x| x.is_a?(Prism::SelfNode) || (x.is_a?(Prism::CallNode) && x.receiver.nil?) || x.is_a?(Prism::DefNode) || x.class.name.include?("InstanceVariable") }
    end

    # `public :f`・`public def f`。f は、この本体で足したものか、もともと public なもの
    def publish(n, a, out)
      out << method_of(n, a) if a.is_a?(Prism::DefNode)
      name = a.is_a?(Prism::DefNode) ? a.name : (name_literal?(a) ? a.unescaped.to_sym : raise(GiveUp))
      ms = out.select { _1.name == name }
      raise GiveUp if ms.empty? && (!core(n.name).public_method_defined?(name) || @known.any? { _1.name == name })

      ms.each { _1.hidden = false }
      d = @parent[@parent[a]]
      @edits[d] = -> { d.arguments.arguments.grep(Prism::DefNode).map { |x| text(x) }.join("; ") }
    end

    def hide(name, methods)
      raise GiveUp if @subs.any? || @nodes.grep(Prism::SymbolNode).any? { |c| c.unescaped == name.to_s && @parent[c].is_a?(Prism::BlockArgumentNode) }

      methods.each { |m| m.hidden = true if m.name == name }
    end

    # `private :to_h` で外から呼べなくなった、組み込みのメソッド
    def hidden_native(n, name)
      if (m = lent(n, name))
        return Method.new(n.name, name, m.node, nil, n)
      end
      raise GiveUp unless n.is_a?(Prism::ClassNode) && core(n.name).method_defined?(name) && name != :=~ && (OPERATORS.include?(name) || name.match?(/\A[a-z_]\w*[?!]?\z/)) && !(library?(name) && (IMPLICIT_CALLERS.key?(name.to_s) || library_calls?(name)))

      # 組み込みの操作は、private でもそのまま呼ぶ
      Method.new(n.name, name, nil, name, n)
    end

    # `module Comparable; def f = 1; end; class String; private :f; end` の f。上のクラスかモジュールに、このファイルが1度だけ足したもの
    def lent(n, name)
      return if !n.is_a?(Prism::ClassNode) || core(n.name).method_defined?(name) || @subs.key?(n.name)

      ds = @nodes.of(Prism::DefNode, Prism::AliasMethodNode).select { |d| d.is_a?(Prism::DefNode) ? d.name == name : d.is_a?(Prism::AliasMethodNode) && d.new_name.slice.delete_prefix(":") == name.to_s }
      m = @known.find { |x| x.name == name && x.node.equal?(ds[0]) }
      m if ds.size == 1 && m && core(n.name) < core(m.klass)
    end

    # 受け手を書いた呼び出しか（`self.f` は private のメソッドも呼べる）
    def outside?(n) = !n.receiver.nil? && !n.receiver.is_a?(Prism::SelfNode) && @groups[n.name].any?(&:hidden)

    # private のメソッドを外から呼んだときの例外。引数を求めてから起きる
    def private_error(m, r, args) = "(#{[*Array(args).reject(&:empty?), "raise(NoMethodError, \"private method '#{m.name}' called for #{described(r)}\")"].join("; ")})"

    def allowed!(n, name)
      k = core(n.name)
      raise GiveUp unless OPERATORS.include?(name) || name.match?(@subs.key?(n.name) ? /\A[a-z_]\w*[?!=]?\z/ : /\A[a-z_]\w*[?!=]?\z/)
      # 継承したクラスの値を写す書き換え（sub_call）が、別に扱う名前
      raise GiveUp if @subs.key?(n.name) && %i[is_a? kind_of?].include?(name)
      # 継承したクラスが自分で定義した dup は、ほかのクラスの値の写し（own_copies）と呼び分ける
      raise GiveUp if @subs.any? && %i[dup clone].include?(name) && !@subs.key?(n.name)
      # 継承したクラスの each を呼ぶ組み込みは、CoreSubclass が見分ける
      # 組み込みの操作は、String の値の to_str を呼ばず、そのまま使う
      itself = { to_str: String, to_ary: Array, to_hash: Hash }[name]
      inside = itself && k <= itself ? false : k <= Exception ? !written_only?(name, n) : (key_method?(k, name) || compares_by_equal?(k, name) ? !implicit_operations(k, name).empty? : called_inside?(k, name)) && !(name == :each && @subs.value?(k) && each_written?(k)) && !trap(n, name)
      raise GiveUp if inside || k.private_method_defined?(name) && !uncalled?(name) && (general_class?(k) || !k.instance_method(name).owner.equal?(Kernel) || @subs.any?)
      # 呼び分ける関数の中の `=~` は、呼び出し元の `$~` を書かない
      raise GiveUp if name == :=~ && (code.match?(/\$[~&`'+\d]|\blast_match\b|!~|\bString\s*===/n) || @nodes.any?(Prism::MatchWriteNode))
      # ほかの書き換えやライブラリの定義（harness/library_sources/）が足した呼び出しは、置き換える前のメソッドを呼ぶ
      raise GiveUp if k.method_defined?(name) && library?(name) && (IMPLICIT_CALLERS.key?(name.to_s) || library_calls?(name))
    end

    # 定義し直すだけで、このファイルのどこからも呼ばない、もともと private な名前か。組み込みの操作は、Kernel の関数を中で呼ばない
    def uncalled?(name)
      !HOOKS.include?(name) && !%i[respond_to_missing? method_missing initialize].include?(name) && @nodes.none? { |n| !n.is_a?(Prism::DefNode) && mentioned_names(n).include?(name) && !visibility?(n) && !enclosing(n, Prism::DefNode)&.name&.start_with?(PREFIX) }
    end

    # ほかの段が足した関数かクラスの中に、name の呼び出しがあるか
    def library_calls?(name)
      @nodes.of(Prism::CallNode, Prism::SymbolNode).any? do |n|
        next false unless n.is_a?(Prism::SymbolNode) ? n.unescaped == name.to_s : n.name == name

        [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode].any? { |k| (d = enclosing(n, k)) && d.name.to_s.include?(PREFIX) }
      end
    end

    LIBRARY = /__sr_(?:library|stdin|env|out_of_model)/n
    # RubyConstantPass が足す `RUBY_ENGINE = (__sr_ruby[0] || …).freeze`
    RUBY_LINE = /\bRUBY_[A-Z_]+ = \(__sr_ruby\[\d+\] \|\| __sr_out_of_model\([^()]*\)\)\.freeze;/n

    # ほかの書き換えやライブラリが足した、name を呼びうる文面があるか
    def library?(name)
      return code.match?(LIBRARY) if %i[[] freeze].include?(name)

      rest = @library ||= code.gsub(RUBY_LINE, "")
      return false unless rest.match?(LIBRARY)

      rest.match?(/__sr_(?:library|stdin|env)/n) || (IMPLICIT_CALLERS[name.to_s] || {}).values.flat_map(&:split).any? { |op| used_operation?(op) && helper_operations.include?(op.sub(/(?<=.)@[A-Z]\w+\z/, "")) }
    end

    # ほかの段が足した関数とクラスの中と、足した変数を受け手にして使う、メソッドの名前と構文の印
    def helper_operations
      # `p x` や `"#{x}"` を書き直した `t.inspect`・`t.to_s` は、もとの式と同じく、定義し直した inspect と to_s を呼ぶ
      @helper_operations ||= @nodes.select { |n| (n.is_a?(Prism::CallNode) && !%i[inspect to_s].include?(n.name) && n.receiver.is_a?(Prism::LocalVariableReadNode) && n.receiver.name.start_with?(PREFIX)) || [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode].any? { |k| (d = enclosing(n, k)) && d.name.to_s.include?(PREFIX) } }
                                   .flat_map { |n| called_names(n).map(&:to_s) + TOKENS.select { |_, kinds| kinds.any? { |k| n.is_a?(k) } }.keys }.uniq
    end

    def general_class?(k) = k <= Module || k.instance_of?(Module) || k.equal?(Object)

    # 例外のクラスの name が、文面に書いた呼び出しからしか呼ばれないか。捕まえなかった例外は、プログラムの終わりに Ruby が読む
    def written_only?(name, open)
      return false if ALWAYS.include?(name)
      return !code.match?(/\b(?:full_message|detailed_message|pp)\b/n) && (all_caught? || quiet_reports?) if name == :message
      return all_caught? && written_text? if name == :to_s

      # to_ary・coerce・deconstruct などは、どの値にも組み込みが中で聞く
      return false if IMPLICIT_CALLERS.key?(name.to_s) && called_inside?(Exception, name)

      !Exception.method_defined?(name) || Object.method_defined?(name) && !%i[to_s inspect == hash eql? respond_to? class is_a? kind_of? instance_of? nil? equal?].include?(name)
    end

    # 捕まえなかった例外の表示で Ruby が message を呼んでも、標準エラー出力の文のほかには何も変わらないか。本体が例外の中身を読むだけの
    # 文字列で、読むところで例外が起きないこと（message から例外が出ると、表示の形が変わる）
    REPORTED = %i[name key receiver args cause inspect to_s class].freeze
    # `raise KeyError` のように作った例外で読むと、ArgumentError になるもの
    RECORDED = %i[key receiver].freeze
    REPORT_NODES = [Prism::StatementsNode, Prism::InterpolatedStringNode, Prism::StringNode, Prism::EmbeddedStatementsNode, Prism::BeginNode, Prism::RescueNode, Prism::ConstantReadNode,
                    Prism::LocalVariableReadNode, Prism::LocalVariableTargetNode, Prism::LocalVariableWriteNode].freeze

    def quiet_reports?
      defs = @opens.flat_map { |o| o.body&.body || [] }.grep(Prism::DefNode).select { |d| d.name == :message }
      made = @nodes.grep(Prism::CallNode).any? { |c| %i[raise fail new exception throw].include?(c.name) && !(c.name == :raise && c.arguments&.arguments&.first.then { |a| a.is_a?(Prism::ConstantReadNode) && defs.none? { |d| related_errors?(a.name, d) } }) }
      !code.match?(/\b(?:method_missing|define_method|define_singleton_method|singleton_class|instance_eval|instance_exec|class_eval|undef|alias|alias_method|extend|prepend|BasicObject)\b/n) &&
        @nodes.grep(Prism::DefNode).none? { |d| REPORTED.include?(d.name) } && !code.match?(/:(?:#{REPORTED.join("|")})\b/n) && defs.all? { |d| quiet_report?(d, made) }
    end

    # 例外クラス name が、d を書いたクラスか、その上か下か、文面からわからないクラスか
    def related_errors?(name, d)
      return true unless Object.const_defined?(name) && (k = Object.const_get(name)).is_a?(Class) && !own_classes(:message).include?(name)

      k <= core(owner_class(d).name) || core(owner_class(d).name) <= k
    end

    def quiet_report?(d, made)
      # error_highlight が表示に足すところは、上のクラスの message を置き換えると、例外の文を落とす
      return false if [ArgumentError, TypeError, NameError].any? { |k| k < core(owner_class(d).name) }

      last = d.body.is_a?(Prism::StatementsNode) && d.body.body.last
      return false unless d.parameters.nil? && text_literal?(last) && (last.is_a?(Prism::StringNode) ? [last] : last.parts).any? { |x| x.is_a?(Prism::StringNode) && !x.unescaped.strip.empty? && !x.unescaped.include?("\n") }

      descendants(d.body).all? do |n|
        next true if REPORT_NODES.any? { |k| n.is_a?(k) }
        next true if n.is_a?(Prism::CallNode) && n.name == :message && n.receiver.is_a?(Prism::LocalVariableReadNode) && n.arguments.nil? && enclosing(n, Prism::RescueNode)
        next false unless n.is_a?(Prism::CallNode) && n.arguments.nil? && n.block.nil? && (n.receiver || core(owner_class(d).name).method_defined?(n.name)) && (n.receiver.nil? ? REPORTED - [:message] : %i[inspect to_s class]).include?(n.name)

        !made || !n.receiver.nil? || !RECORDED.include?(n.name) || enclosing(n, Prism::BeginNode, Prism::DefNode).then { |b| b.is_a?(Prism::BeginNode) && b.rescue_clause && descendants(b.statements).include?(n) }
      end
    end

    # 例外の to_s が、文面に書いた to_s・message・文字列にする操作からしか呼ばれないか。message は、組み込みでは to_s の値をそのまま返す
    def written_text?
      return @written_text unless @written_text.nil?

      made = @nodes.grep(Prism::CallNode).select { |c| c.name == :raise || (c.name == :new && c.receiver.is_a?(Prism::ConstantReadNode)) || c.name == :exception }
      @written_text = !code.match?(/\b(?:full_message|detailed_message|pp|warn|abort|format|sprintf|printf|inspect)\b/n) && @nodes.grep(Prism::DefNode).none? { |d| d.name == :message || (d.name == :to_s && !@opens.include?(owner_class(d))) } &&
                      @nodes.grep(Prism::CallNode).none? { |c| c.name == :p && !(c.arguments&.arguments || []).all? { |a| shown_text?(a) } } &&
                      made.all? { |c| (c.arguments&.arguments || []).all? { |a| a.is_a?(Prism::ConstantReadNode) || shown_text?(a) } }
      @spelled = true if @written_text
      @written_text
    end

    # 例外でも、例外を入れたものでもないとわかる式
    def shown_text?(a)
      return true if text_literal?(a) || [Prism::SymbolNode, Prism::IntegerNode, Prism::FloatNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].any? { |k| a.is_a?(k) }

      a.is_a?(Prism::CallNode) && a.receiver && a.block.nil? && (a.name == :to_s || (a.name == :message && @nodes.grep(Prism::CallNode).none? { |c| c.name == :new && c.receiver.nil? }))
    end

    # name が、例外のクラスだけで定義した to_s か
    def error_text?(name) = name == :to_s && @groups[name].all? { |m| core(m.klass) <= Exception }

    def method_of(n, d)
      raise GiveUp unless d.receiver.nil?

      allowed!(n, d.name)
      @owners[d] = n.name
      Method.new(n.name, d.name, d, nil, n)
    end

    # 前に足したメソッドの別名は、同じ def を指す
    def alias_of(n, d, new, old, before)
      raise GiveUp unless name_literal?(new) && name_literal?(old)

      new, old = [new, old].map { _1.unescaped.to_sym }
      allowed!(n, new)
      @aliases << d
      @edits[d] = -> { "" }
      if (m = before.reverse.find { _1.name == old } || inherited(n, old))
        return Method.new(n.name, new, m.node, m.original, n, m.ivar)
      end
      raise GiveUp unless core(n.name).method_defined?(old) && @opens.none? { |o| !o.equal?(n) && core(n.name) <= core(o.name) && (o.body&.body || []).any? { |x| x.is_a?(Prism::DefNode) && x.name == old } }

      Method.new(n.name, new, nil, old, n)
    end

    # 組み込みのメソッドの別名で、元のメソッドを下のクラスが上書きしているか。別名は開いたクラスのメソッドそのものなので、
    # 下のクラスの値では、その値のクラスのメソッドとは違うものになる
    def overridden_alias?(m)
      return false if m.node || m.original.nil? || m.name == m.original

      k = core(m.klass)
      value_classes.any? { |c| c < k && c.method_defined?(m.original) && c.instance_method(m.original).owner != k.instance_method(m.original).owner }
    end

    # 継承したクラス n の、このファイルの親が前に足した name
    def inherited(n, name)
      return unless @subs.key?(n.name)

      @known.select { |m| m.name == name && @subs.key?(m.klass) && core(n.name) < core(m.klass) }.reverse.max_by { core(_1.klass).ancestors.size }
    end

    # このファイルに1度だけ書き、ここでしか使わない、中身のないモジュールの名前か。どこからも呼ばないふつうのメソッドは、あってもなくても同じ
    # （前の段が、本体から呼ぶ `loosen` を、その中身に書き直した後に残る）
    def empty_module?(n, a)
      ms = @nodes.grep(Prism::ModuleNode).select { |m| a.is_a?(Prism::ConstantReadNode) && m.name == a.name }
      ms.size == 1 && (ms[0].body.nil? || ms[0].body.is_a?(Prism::StatementsNode) && ms[0].body.body.all? { |d| idle?(d) }) && ms[0].location.start_offset < n.location.start_offset && @nodes.grep(Prism::ConstantReadNode).none? { |c| c.name == a.name && !c.equal?(a) && !c.equal?(ms[0].constant_path) }
    end

    # どこからも名前を呼ばれない、Ruby も自分からは呼ばない def か
    def idle?(d)
      d.is_a?(Prism::DefNode) && d.receiver.nil? && !CoreFacts::UNWRITTEN.include?(d.name) && !HOOKS.include?(d.name) && !BUILTIN[d.name] && !IMPLICIT_CALLERS.key?(d.name.to_s) && !code.match?(/\bmethod_missing\b/n) &&
        @nodes.none? { |n| !n.is_a?(Prism::DefNode) && mentioned_names(n).include?(d.name) || BY_NAME.include?((n.name if n.is_a?(Prism::CallNode))) && !name_literal?(n.arguments&.arguments&.first) }
    end

    # `class Array; include M; end` の M のメソッド。M は、ここで1度だけ include する、def だけのモジュール
    def mixed_in(n, a)
      raise GiveUp unless a.is_a?(Prism::ConstantReadNode)

      others = included_too(a)
      found = @nodes.grep(Prism::ModuleNode).select { |m| m.constant_path.is_a?(Prism::ConstantReadNode) && m.name == a.name }
      m = found[0]
      raise GiveUp unless found.size == 1 && !CORE_NAMES.include?(a.name) && @parent[@parent[m]].is_a?(Prism::ProgramNode) && m.location.start_offset < n.location.start_offset
      raise GiveUp if @nodes.grep(Prism::ConstantReadNode).any? { |c| c.name == a.name && !c.equal?(a) && !c.equal?(m.constant_path) && !others.include?(c) } || heredocs_in?(m) || others.any? && !(same_everywhere?(m) && others.all? { |x| apart_from?(n, x) })

      defs = m.body.is_a?(Prism::StatementsNode) ? m.body.body : []
      raise GiveUp unless defs.all?(Prism::DefNode)

      @mixed |= [m]
      defs.map do |d|
        # クラスのメソッドが先に見つかる
        raise GiveUp if core(n.name).method_defined?(d.name) || (n.body.body.any? { |x| x.is_a?(Prism::DefNode) && x.name == d.name })

        method_of(n, d)
      end
    end

    # `class String; include M; end` のほかにも M を include する、開いたクラスの a
    def included_too(a)
      @opens.reject { |o| @subs.key?(o.name) }.flat_map { |o| o.body&.body.to_a }.select { |d| d.is_a?(Prism::CallNode) && d.name == :include && d.receiver.nil? }.flat_map { |d| d.arguments&.arguments.to_a }
            .select { |x| x.is_a?(Prism::ConstantReadNode) && x.name == a.name && !x.equal?(a) }
    end

    # 上のクラスがもう include しているモジュールは、下のクラスに入らない。n と、x を include するクラスは、親子でないこと
    def apart_from?(n, x)
      ks = [n, enclosing(x, Prism::ClassNode, Prism::ModuleNode)].map { core(_1.name) }
      ks.all?(Class) && (ks[0] <=> ks[1]).nil?
    end

    # M の本体が、どのクラスの値でも同じ文面で書けるか。super の行き先は、Object か Kernel に足したものだけ
    def same_everywhere?(m)
      ds = m.body&.body.to_a
      ds.all? do |d|
        owners = @opens.select { |o| (o.body&.body || []).any? { |x| x.is_a?(Prism::DefNode) && x.name == d.name } }
        (!descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } || owners.all? { |o| OBJECTS.include?(o.name) }) &&
          descendants(d).none? { |x| x.is_a?(Prism::CallNode) && (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)) && !%i[inspect to_s class block_given?].include?(x.name) || x.class.name.include?("InstanceVariable") }
      end
    end

    # 足したメソッドの名前ごとに、呼び出しが、どこまで定義した後に動くかを決める。ふつうは全部すんだ後。定義の間に動く文に直接書いた呼び出しは、
    # そこまでに定義したものから選ぶ（最初の定義より前なら、組み込みのメソッドを呼ぶ）
    def check_order
      @early = {}.compare_by_identity
      @stage = {}.compare_by_identity
      # `r[i] ||= v` は2つの名前を呼ぶ。名前ごとの、どこまで定義した後か（最初の定義より前なら 0）
      @stages = {}.compare_by_identity
      @flags = {}
      @groups.each do |name, ms|
        # 継承したクラスの値は、クラスを定義するまでない。呼び分ける関数はプログラムの始めに置き、いつ呼んでもよい
        next if sub_only?(name)

        # 呼び分けるときに読むこのファイルのクラスも、もう定義してあること
        at = ms.map { top_index(_1.open) }
        found = []
        begin
          settle(name, at.min, [*at, *(own_classes(name).map { |c| @own_from[[name, c]] } if general?(name))].max) { |n, i| found << [n, i] }
        rescue GiveUp
          next if flag(name, ms)

          raise
        end
        found.each { |n, i| @stage[n] = i; (@stages[n] ||= {})[name] = i }
      end
    end

    # 定義の前にも後にも動く呼び出しがある、組み込みのメソッドの置き換え。定義が済んだかを実行時の変数で見て、呼び分ける
    #   def lt(x) = x < 10; lt(2); class Integer; def <(x) = false; end; lt(2)
    # 定義がいくつもあるときは、済んだもののうち、値に近いクラスの、後のものを選ぶ
    def flag(name, ms)
      return false unless ms.all?(&:node) && @subs.empty? && !general?(name) && own_classes(name).empty? && (!SPELLED.key?(name) || error_text?(name)) && !%i[== <=> dig initialize].include?(name)
      # 定義がまだのクラスの値が、組み込みのメソッドでなく、上のクラスの定義に行く
      return false if ms.any? { |a| ms.any? { |b| core(a.klass) < core(b.klass) } } && value_classes.any? { |c| c.method_defined?(name) && ms.any? { |m| c.instance_method(name).owner <= core(m.klass) } }

      @early.reject! { |n, _| n.is_a?(Prism::CallNode) && n.name == name || n.respond_to?(:unescaped) && n.unescaped == name.to_s }
      @stages.each_value { _1.delete(name) }
      @flags[name] = ms.map { flag_of(_1) }
      true
    end

    # m の定義が済んだかを覚える変数
    def flag_of(m) = "$#{PREFIX}opened_#{@opens.index { _1.equal?(m.open) }}"

    # name を足したのが、組み込みのクラスを継承したクラスだけか
    def sub_only?(name) = @groups[name].all? { |m| @subs.key?(m.klass) }

    # トップレベルの first 番目の文より前の name の呼び出しは、定義の前のもの。last 番目の文までに、ほかの所から name を呼ばないこと
    def settle(name, first, last)
      raise GiveUp if called_before(last).include?(name)

      loud_before(last).each do |i|
        direct_nodes(i).each do |n|
          next unless called_names(n).include?(name)
          raise GiveUp unless at_once?(n)

          if i < first
            @early[n] = true
            (@stages[n] ||= {})[name] = 0 if @stages
          else block_given? ? yield(n, i) : raise(GiveUp)
          end
        end
      end
    end

    # stage は、呼び出しを書いた文の番号（定義が全部すんだ後なら nil）。そこまでに足したメソッドと、定義したこのファイルのクラス
    # 同じクラスの同じ名前は、後の定義が前の定義を置き換える
    def methods_by(name, stage) = defined_by(name, stage).reverse.uniq(&:klass).reverse
    def defined_by(name, stage) = stage ? @groups[name].select { top_index(_1.open) < stage } : @groups[name]
    def own_by(name, stage) = stage ? own_classes(name).select { |c| @own_from[[name, c]] < stage } : own_classes(name)

    def early?(n) = @early.key?(n)

    def named_call?(n) = n.is_a?(Prism::CallNode) && @groups.key?(n.name)

    # 足した名前を、ふつうの呼び出しのほかの形で使っていないこと
    def check_names
      @nodes.each do |n|
        case n
        when Prism::SymbolNode, Prism::StringNode
          next if @aliases.any? { |a| descendants(a).include?(n) } || visibility?(n)
          next unless @groups.key?(n.unescaped.b.to_sym) && !early?(n)

          up = @parent[n]
          next if up.is_a?(Prism::BlockArgumentNode)

          up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
          next if asks?(up) || listed_later?(n, up)
          raise GiveUp if up.is_a?(Prism::AliasMethodNode) || symbol_to_proc? || @nodes.grep(Prism::BlockArgumentNode).any? { |b| !b.expression.is_a?(Prism::SymbolNode) && !block_parameter?(b) } || (up.is_a?(Prism::CallNode) && BY_NAME.include?(up.name))
        when Prism::CallNode
          # 呼ぶ名前が文面にない。RespondPass の関数は、組み込みのクラスを継いだクラスの値には、足した名前も含む表で先に答えている
          next if n.name == :respond_to? && enclosing(n, Prism::DefNode)&.name&.start_with?("#{PREFIX}responds")
          guard_name(n) if BY_NAME.include?(n.name) && n.arguments && !%i[inject reduce].include?(n.name) && !name_literal?(n.arguments.arguments[0]) && nameable?
          raise GiveUp if n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::CallNode) && n.block.expression.name == :to_sym
        when Prism::SuperNode, Prism::ForwardingSuperNode
          d = enclosing(n, Prism::DefNode)
          raise GiveUp if d && @groups.key?(d.name) && @methods.none? { _1.node.equal?(d) }
        when Prism::DefinedNode
          raise GiveUp if descendants(n).any? { named_call?(_1) }
        when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode
          raise GiveUp if n.is_a?(Prism::IndexTargetNode) && (@groups.key?(:[]) || @groups.key?(:[]=))
        when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode, Prism::ClassVariableOperatorWriteNode, Prism::ConstantOperatorWriteNode
          raise GiveUp if @groups.key?(n.binary_operator)
        when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode
          raise GiveUp if @groups.key?(n.read_name) || @groups.key?(n.write_name) || (n.is_a?(Prism::CallOperatorWriteNode) && @groups.key?(n.binary_operator))
        when Prism::CallTargetNode then raise GiveUp if @groups.key?(n.name)
        when Prism::DefNode
          # トップレベルの def は Object のメソッドで、開いたクラスの同じ名前のメソッドと並ぶ
          raise GiveUp if @groups.key?(n.name) && @methods.none? { _1.node.equal?(n) } && enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode).nil? && !beside?(n)
          raise GiveUp if @groups.key?(n.name) && n.receiver && general?(n.name)
        end
      end
      raise GiveUp if @nodes.grep(Prism::ConstantWriteNode).any? { |n| CORE_NAMES.include?(n.name) }
    end

    # 足したメソッドの中の `to_enum(:f)`。ほかの段が Enumerator を作れなかったものは、そこに来たら止まる
    def listed_later?(n, c)
      return false unless c.is_a?(Prism::CallNode) && %i[to_enum enum_for].include?(c.name) && c.arguments.arguments[0].equal?(n) && (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode)) && !@groups.key?(c.name) &&
                          !heredocs_in?(c) && @methods.any? { |m| m.node && enclosing(c, Prism::DefNode).equal?(m.node) }

      (@late_lists ||= {}.compare_by_identity)[c] = true
      @edits[c] = -> { "#{PREFIX}out_of_model(\"an Enumerator of a method added to a core class\")" }
      true
    end

    # トップレベルの def d と、開いたクラスの同じ名前のメソッドを、別々に扱えるか。レシーバのない呼び出しは、クラスとモジュールの外にだけあり、
    # いつも d を呼ぶこと
    def beside?(d)
      return false if general?(d.name) || @subs.any? || !d.receiver.nil? || code.match?(/\b(?:public|define_method|respond_to_missing\?|method_missing|super)\b/n) || enclosing(d, Prism::DefNode)

      @nodes.none? do |n|
        next false unless called_names(n).include?(d.name)

        !n.is_a?(Prism::CallNode) || n.receiver.is_a?(Prism::SelfNode) || n.receiver.nil? && !settled?(n, d.name)
      end
    end

    # レシーバのない呼び出し n の相手が、書いた場所だけで決まるか。クラスの外と、同じ名前のメソッドを持つクラスと上下の関係がない、開いたクラスの中
    def settled?(n, name)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      return true if c.nil?
      return false unless c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(c.name) && core(c.name).is_a?(Class) && !general_class?(core(c.name)) && enclosing(n, Prism::DefNode)&.receiver.nil?

      ks = @groups[name].map(&:klass).uniq
      ks.include?(c.name) ? ks.size == 1 : ks.none? { |k| core(k) <= core(c.name) || core(c.name) <= core(k) }
    end

    # Symbol かもしれない値の `to_proc` があるか。前の段が作った `t.is_a?(Symbol) ? … : t.to_proc` の t は Symbol でない
    def symbol_to_proc?
      return @symbol_to_proc unless @symbol_to_proc.nil?
      return @symbol_to_proc = false unless code.include?("to_proc")

      sites = @nodes.grep(Prism::CallNode).select { |n| n.name == :to_proc }
      @symbol_to_proc = code.scan("to_proc").size != sites.size || !sites.all? { |n| tested_apart?(n, [:Symbol]) }
    end

    # n の受け手が、`t.is_a?(K) ? … : t.f` の t か（K は klasses のどれか）
    def tested_apart?(n, klasses)
      return false unless n.receiver.is_a?(Prism::LocalVariableReadNode) && n.receiver.name.start_with?(PREFIX)

      arm = n
      arm = @parent[arm] until arm.nil? || arm.is_a?(Prism::ElseNode)
      test = @parent[arm]&.predicate if arm && @parent[arm].is_a?(Prism::IfNode)
      return false unless test.is_a?(Prism::CallNode) && test.name == :is_a? && (k = test.arguments&.arguments&.first).is_a?(Prism::ConstantReadNode) && klasses.include?(k.name)

      r = test.receiver
      r = r.body.body.last if r.is_a?(Prism::ParenthesesNode) && r.body.is_a?(Prism::StatementsNode)
      (r.is_a?(Prism::LocalVariableReadNode) || r.is_a?(Prism::LocalVariableWriteNode)) && r.name == n.receiver.name
    end

    # `x.public_send(m)` の m が、動かしてみて足した名前だったら、対象外で止める
    def guard_name(n)
      a = n.arguments.arguments[0]
      a = a.expression if (rest = a.is_a?(Prism::SplatNode))
      raise GiveUp if n.name == :alias_method || @edits[a] || heredocs_in?(n) || code.match?(/\bmethod_missing\b/n)

      t = a.name.to_s if a.is_a?(Prism::LocalVariableReadNode)
      made = a.is_a?(Prism::InterpolatedSymbolNode) || a.is_a?(Prism::InterpolatedStringNode) || a.is_a?(Prism::CallNode) && a.name == :to_sym && a.receiver && a.arguments.nil? && a.block.nil? && !@groups.key?(:to_sym)
      raise GiveUp unless t || ((made || table_entry?(a)) && !rest)

      (@guarded ||= {}.compare_by_identity)[n] = true
      names = @subs.empty? ? @groups.keys : (@groups.keys + SUB_NAMES + @class_functions.keys.map(&:last)).uniq
      asked = ->(v) { names.flat_map { |k| [k.inspect, k.to_s.inspect] }.map { "#{_1} == #{v}" }.join(" || ") }
      stop = "#{PREFIX}out_of_model(\"a call of a method added to a core class by a computed name\")"
      return @edits[a] = -> { "((#{asked["#{t}#{"[0]" if rest}"]}) && #{stop}; #{t})" } if t

      t = temp
      @edits[a] = -> { "(#{t} = #{render(a.location.start_offset, a.location.end_offset, a.compact_child_nodes)}; (#{asked[t]}) && #{stop}; #{t})" }
    end

    # 継承したクラスの値とクラスに、書き換えで別に扱う名前。計算した名前がこれなら、組み込みのメソッドを呼ぶだけでは足りない
    SUB_NAMES = (%i[is_a? kind_of? instance_of? class new allocate [] []= store -@ +@ dedup encode merge compact group_by tally to_set equal? method public_method methods singleton_methods respond_to? send __send__ public_send
                    instance_eval instance_exec instance_variables instance_variable_get instance_variable_set instance_variable_defined? remove_instance_variable singleton_class extend
                    superclass ancestors subclasses instance_methods instance_method === grep grep_v any? all? none? one? slice_before slice_after to_h transform_keys transform_keys! invert to_a to_s to_str dup clone]).freeze

    # `TABLE[k]`。TABLE は1度だけ代入した Hash のリテラル
    def table_entry?(a)
      return false unless a.is_a?(Prism::CallNode) && a.name == :[] && a.receiver.is_a?(Prism::ConstantReadNode) && a.block.nil? && !@groups.key?(:[]) && !@subs.key?(a.receiver.name)

      ws = @nodes.grep(Prism::ConstantWriteNode).select { _1.name == a.receiver.name }
      v = ws[0]&.value
      v = v.receiver if v.is_a?(Prism::CallNode) && v.name == :freeze && v.receiver
      ws.size == 1 && v.is_a?(Prism::HashNode)
    end

    # 足した名前の値が、このファイルで作られうるか（リテラルにも、組み立てた文字列にも出てこなければ、`send(m)` の m にはならない）
    def nameable?
      return @nameable unless @nameable.nil?

      @nameable = code.match?(/\.(?:to_sym|intern|succ|next|sub!?|gsub!?|tr|chr|pack|name|join|concat|slice|split|downcase|upcase|chomp|strip|read|instance_variables)(?!\w)|\b(?:gets|readlines?|ARGV|ENV|format|sprintf)\b/n) ||
                  @nodes.of(Prism::InterpolatedSymbolNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::StringNode).any? do |n|
                    case n
                    when Prism::InterpolatedSymbolNode, Prism::InterpolatedStringNode then sent?(n)
                    when Prism::SymbolNode, Prism::StringNode
                      up = @parent[n]
                      up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
                      next false if visibility?(n) || up.is_a?(Prism::BlockArgumentNode) || asks?(up)

                      @groups.key?(n.unescaped.b.to_sym) || (up.is_a?(Prism::CallNode) && %i[+ << * %].include?(up.name))
                    end
                  end
    end

    # 組み立てた文字列が、送る名前になりうるか。出力するだけのものはならない
    def sent?(n)
      up = @parent[n]
      up = @parent[up] while up.is_a?(Prism::ArgumentsNode) || up.is_a?(Prism::ParenthesesNode) || up.is_a?(Prism::StatementsNode)
      !(up.is_a?(Prism::CallNode) && up.receiver.nil? && %i[puts print p raise].include?(up.name))
    end

    # `x.respond_to?(:f)` か
    def asks?(c)
      c.is_a?(Prism::CallNode) && c.name == :respond_to? && c.receiver && !c.safe_navigation? && c.block.nil? && c.arguments&.arguments&.size == 1 &&
        !heredocs_in?(c) && @nodes.grep(Prism::DefNode).none? { |d| d.name == :respond_to? }
    end

    # 足したメソッドを持つ値なら true、ほかの値は元のまま聞く
    def ask(n)
      name = n.arguments.arguments[0].unescaped.to_sym
      if early?(n.arguments.arguments[0])
        # まだどの定義もない
        return native?(name) ? nil : @edits[n] = -> { "(#{text(n.receiver)}; false)" }
      end
      stage = @stage[n.arguments.arguments[0]]
      known = native?(name) || choices(name, stage).any? { |_, m| m.nil? }
      t = read_only?(n.receiver) ? nil : temp
      @edits[n] = lambda do
        r = text(n.receiver)
        v = t || r
        out = branches(name, v, stage, none: true) { |m| m ? (!m.hidden).to_s : (known ? "#{v}.respond_to?(:#{name})" : "false") }
        t ? "(#{t} = #{r}; #{out})" : "(#{out})"
      end
    end

    # `private :f` の Symbol か
    def visibility?(n)
      c = @parent[@parent[n]]
      c.is_a?(Prism::CallNode) && %i[private public].include?(c.name) && @opens.any? { |o| @parent[@parent[c]].equal?(o) }
    end

    # 受け取ったブロックをそのまま渡す `&blk` か
    def block_parameter?(b)
      b.expression.nil? || (b.expression.is_a?(Prism::LocalVariableReadNode) && enclosing(b, Prism::DefNode)&.parameters&.block&.name == b.expression.name)
    end

    # ユーザーのクラスの値にも届くメソッドか
    def general?(name) = @groups[name].any? { |m| GENERAL.include?(m.klass) || bases.any? { |b| b <= core(m.klass) } }

    # このファイルのクラスが継承する組み込みのクラス
    def bases
      @bases ||= @nodes.filter_map do |c|
        next if @opens.include?(c)

        s = c.is_a?(Prism::ClassNode) ? c.superclass : c.is_a?(Prism::ConstantWriteNode) ? c.value : nil
        # `Target = String` は別名。それを継承するクラスがなければ、String の値だけになる
        next if s.is_a?(Prism::ConstantReadNode) && c.is_a?(Prism::ConstantWriteNode) && @nodes.grep(Prism::ClassNode).none? { |k| k.superclass.respond_to?(:name) && k.superclass.name == c.name }

        s = s.receiver if s.is_a?(Prism::CallNode)
        core(s.name) if s.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(s.name)
      end.grep(Class).uniq
    end

    # --- 定義の文面 ---

    # `class K` と `end` を外し、中の def だけを残す
    def opened_text(n)
      from = (n.is_a?(Prism::ClassNode) && n.superclass ? n.superclass : n.constant_path).location.end_offset
      body = render(from, n.end_keyword_loc.start_offset, [n.body].compact)
      body = ";#{body}".b if n.body && !@src.byteslice(from, n.body.location.start_offset - from).match?(/[\n;]/)
      tail = @helper_texts[n]
      set = @flags.keys.flat_map { |name| @groups[name].select { _1.open.equal?(n) }.map { |m| "#{flag_of(m)} = true" } }.uniq
      "#{body}#{"; #{tail}" if tail && !tail.empty?}#{"; #{set.join("; ")}" unless set.empty?}".b
    end

    SELF = "#{PREFIX}self".freeze

    def method_body(m)
      d = m.node
      inside = descendants(d).drop(1)
      raise GiveUp if inside.any? { |x| x.is_a?(Prism::DefNode) || x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode) || x.is_a?(Prism::SingletonClassNode) || x.class.name.match?(/InstanceVariable|ClassVariable|AliasMethod|UndefNode/) && !x.class.name.include?("InstanceVariable") }

      blk = m.params&.block
      inside.each do |x|
        next ivar(m, x) if x.class.name.include?("InstanceVariable")

        case x
        when Prism::SelfNode then @edits[x] = -> { SELF }
        when Prism::ConstantReadNode
          k = core(m.klass)
          # `class Integer::Unit` で足した定数は、開いたクラスの中では名前だけで読める
          raise GiveUp if core_constant?(x.name)
          @edits[x] = -> { "#{m.klass}::#{x.name}" } if !k.equal?(Object) && k.const_defined?(x.name, false)
        when Prism::SuperNode, Prism::ForwardingSuperNode then super_call(m, x)
        when Prism::CallNode
          if x.receiver.nil? && !reaches?(m, x.name)
            if x.name == :block_given? && blk&.name then @edits[x] = -> { block_set_text(blk.name) }
            else own_call(m, x)
            end
          end
          # `self.puts(1)` は private のメソッドも呼べるが、`r.puts(1)` は呼べない
          raise GiveUp if x.receiver.is_a?(Prism::SelfNode) && Object.private_method_defined?(x.name) && !method_names.include?(x.name) && !core(m.klass).public_method_defined?(x.name)
        end
      end
      @edits[d] = -> { def_text(m) }
    end

    # m の self に、このファイルが足した name が届きうるか
    def reaches?(m, name) = @groups.fetch(name, []).any? { |x| related?(m.klass, x.klass) }

    def def_text(m)
      d = m.node
      at = d.name_loc.end_offset
      ps = d.parameters
      list = ps ? render(ps.location.start_offset, ps.location.end_offset, [ps]) : ""
      rest = d.rparen_loc ? d.rparen_loc.end_offset : (ps ? ps.location.end_offset : at)
      "def #{helper_name(m)}(#{[SELF, *(list unless list.empty?), *("&#{PREFIX}blk" if @takes_block[d])].join(", ")})".b + render(rest, d.location.end_offset, [d.body].compact)
    end

    # 開いたクラスのメソッドの中の、レシーバのない呼び出し
    def own_call(m, x)
      # ほかの段が置いた補助の関数は、組み込みのクラスにもこのファイルにもない
      return if @late_lists&.key?(x) || x.name.start_with?(PREFIX)

      k = core(m.klass)
      # Kernel の関数（puts・raise など）と、トップレベルのメソッド
      return if Object.private_method_defined?(x.name) && !k.public_method_defined?(x.name)

      # 引数も括弧もない名前は、持たない値（`Symbol` の new、整数の name）では NameError になる
      return @edits[x] = -> { may_lack(x.name) } if x.variable_call? && (k.instance_of?(Module) && BUILTIN[x.name] && !k.public_method_defined?(x.name) || k == Class && %i[new allocate].include?(x.name) && class_values?)

      if k.public_method_defined?(x.name) || (k.instance_of?(Module) && BUILTIN[x.name])
        @edits[x] = -> { "#{SELF}.#{inner(x)}" }
      else
        return if @nodes.grep(Prism::DefNode).any? { |d| d.name == x.name && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? }

        inner_call(m, x)
      end
    end

    # Object か Kernel のメソッドの中の、Object が持たない名前の呼び出し。self のクラスが持つメソッドに届く
    def inner_call(m, x)
      raise GiveUp if !OBJECTS.include?(m.klass) || code.match?(/\b(?:private|protected|module_function)\b/n) || @nodes.grep(Prism::DefNode).any? { |d| d.name == x.name && d.receiver }
      return @edits[x] = -> { "#{SELF}.#{inner(x)}" } unless x.variable_call?

      # 持たないときは NameError になり、レシーバのある呼び出しと文面が違う
      @edits[x] = -> { may_lack(x.name) }
    end

    def may_lack(name) = "(#{SELF}.respond_to?(:#{name}) ? #{SELF}.#{name} : #{PREFIX}out_of_model(\"a variable or method that may not be defined\"))"

    # 置き換えたメソッドの super は、上のクラスのメソッド。開いたクラス自身が持っていたメソッドは、置き換えたので呼べない
    def super_call(m, x)
      return init_super(m, x) if m.name == :initialize

      k = core(m.klass)
      raise GiveUp unless enclosing(x, Prism::DefNode).equal?(m.node)

      owner = k.instance_method(m.name).owner if k.method_defined?(m.name)
      # String だけが自分の dup を持つ。上の Kernel#dup も、同じ写しを作る
      owner = Kernel if k.equal?(String) && m.name == :dup
      up = k.ancestors.drop_while { !_1.equal?(k) }.drop(1).lazy.filter_map { |a| @groups[m.name].find { |o| core(o.klass).equal?(a) } }.first
      # 上のクラスの定義が置き換わると、行き先が呼び出しの時で変わる
      ups = up ? @groups[m.name].select { _1.klass == up.klass } : []
      raise GiveUp if ups.size > 1 && !@flags.key?(m.name)
      return comparable_equal(m, x) if up.nil? && m.name == :== && %i[Integer String].include?(m.klass) && %i[<=> zero?].none? { redefined?(_1) }

      view = viewed?(m, owner)
      @viewed ||= view
      raise GiveUp if (owner.equal?(k) && !view) || (owner.nil? && up.nil?) || (up && owner && !(core(up.klass) <= owner))
      raise GiveUp if heredocs_in?(x) || (up && called_until?(m, top_index(ups[0].open)))
      # ブロックを書かない super には、受け取ったブロックがそのまま渡る
      given = x.block || (m.params&.block&.name && "&#{m.params.block.name}")
      if given.nil? && blocks_given?(m.name)
        raise GiveUp if descendants(m.node).any? { |y| y.is_a?(Prism::YieldNode) || (y.is_a?(Prism::CallNode) && y.name == :block_given?) }

        given = "&#{PREFIX}blk"
        @takes_block[m.node] = true
      end

      as = x.is_a?(Prism::SuperNode) ? x.arguments&.arguments || [] : passed_on(m)
      again = !given.is_a?(Prism::BlockNode) && called_again?(m, x, as)
      raise GiveUp if OPERATORS.include?(m.name) && (given || m.name != :[] && as.size != (m.name == :[]= ? 2 : UNARY.key?(m.name) ? 0 : 1) || m.name != :[] && as.any?(Prism::SplatNode))
      @edits[x] = again_stopped(again, given) do
        args = as.map { |a| a.is_a?(String) ? a : argument_text(a) }
        args << (given.is_a?(String) ? given : text(given)) if given.is_a?(String) || given.is_a?(Prism::BlockArgumentNode)
        body = " #{text(given)}" if given.is_a?(Prism::BlockNode)
        if view && up.nil?
          inner_block = given.is_a?(String) ? given : (text(given) if given)
          next view_text(m.name, args - [inner_block], inner_block).b
        end
        next native(SELF, m.name, args, body) if up.nil?

        text = ups.drop(1).reverse.map { |u| "#{flag_of(u)} ? #{invoke(u, SELF, args, body)} : " }.join + invoke(ups[0], SELF, args, body)
        ups.size > 1 ? "(#{text})" : text
      end
    end

    # `class Integer; def ==(o) = … super; end` の super は、上の Comparable#==。`<=>` が 0 を返すかを見る（同じ値なら、いつも 0）
    def comparable_equal(m, x)
      as = x.is_a?(Prism::SuperNode) ? x.arguments&.arguments || [] : passed_on(m)
      raise GiveUp if x.block || as.size != 1 || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode) || heredocs_in?(x) || m.params&.block

      t, u = temp, temp
      @edits[x] = -> { "(#{t} = #{as[0].is_a?(String) ? as[0] : argument_text(as[0])}; (#{u} = (#{SELF} <=> #{t})).nil? ? false : #{u}.zero?)" }
    end

    # ブロックがないと Enumerator を返すメソッド。`index` などは、引数もないとき
    ENUMERATING = %i[each each_index each_entry each_with_index each_with_object each_slice each_cons reverse_each map collect map! collect! flat_map collect_concat select filter
                     find_all reject filter_map select! filter! reject! keep_if delete_if partition group_by sort_by sort_by! min_by max_by minmax_by find detect take_while drop_while
                     cycle combination permutation repeated_combination repeated_permutation each_pair each_key each_value transform_values transform_keys transform_values!
                     each_char each_byte each_line each_codepoint each_grapheme_cluster times upto downto step].freeze
    ENUMERATING_ALONE = %i[index find_index rindex].freeze

    # ブロックのない super の Enumerator は、回すたびに、置き換えたメソッド m をもう1度呼ぶ。m が引数をそのまま渡すだけなら、
    # 組み込みの Enumerator と同じ
    def called_again?(m, x, as)
      return false unless ENUMERATING.include?(m.name) || ENUMERATING_ALONE.include?(m.name) && as.empty?

      ps = m.params
      same = x.is_a?(Prism::ForwardingSuperNode) || as.map { |a| a.is_a?(Prism::LocalVariableReadNode) && a.name } == [*ps&.requireds, *ps&.optionals].map { |q| q.respond_to?(:name) && q.name }
      !same || descendants(m.node).any? do |y|
        y.is_a?(Prism::CallNode) && y.name != :block_given? || y.is_a?(Prism::YieldNode) || y.class.name.match?(/Write|Target/)
      end
    end

    # again なら、ブロックのない super を動いたときに止める
    def again_stopped(again, given, &edit)
      return edit unless again

      stop = "#{PREFIX}out_of_model(\"an Enumerator that calls a redefined method again\")"
      b = given.is_a?(Prism::BlockArgumentNode) ? given.expression : given
      return -> { stop } if b.nil? || b.is_a?(Prism::NilNode)
      return edit if b.is_a?(Prism::SymbolNode)

      raise GiveUp unless b.is_a?(String) || b.is_a?(Prism::LocalVariableReadNode)
      v = b.is_a?(String) ? b.delete_prefix("&") : b.name.to_s
      -> { "(#{v}.nil? ? #{stop} : #{instance_exec(&edit)})" }
    end

    # m（別名でも）が、last 番目の文より前に呼ばれうるか。super の先を last 番目の文で足すなら、その前の呼び出しは、別のメソッドに行く
    def called_until?(m, last)
      from = top_index(m.open)
      return false if last <= from

      names = @methods.select { _1.node.equal?(m.node) }.map(&:name)
      names.any? { |k| called_before(last).include?(k) } || loud_before(last).any? { |i| i > from && direct_nodes(i).any? { |n| (called_names(n) & names).any? } }
    end

    # name の呼び出しに、ブロックを渡すものがあるか
    def blocks_given?(name) = @nodes.grep(Prism::CallNode).any? { |c| c.name == name && c.block } || code.match?(/\b(?:send|__send__|public_send)\b/n)

    # 引数を書かない super が渡す、引数の今の値
    def passed_on(m)
      ps = m.params or return []
      raise GiveUp if ps.keyword_rest || (ps.rest && ps.rest.name.nil?)

      [*(ps.requireds + ps.optionals).map { passed_name(m, _1) }, *("*#{ps.rest.name}" if ps.rest), *ps.posts.map { passed_name(m, _1) }, *ps.keywords.map { "#{_1.name}: #{_1.name}" }]
    end

    # 引数を書かない super が渡す、引数 x の名前。`(a, b)` は、分ける前の値を渡す
    def passed_name(m, x)
      return x.name.to_s unless x.is_a?(Prism::MultiTargetNode)

      names = descendants(x).filter_map { |y| y.name if y.respond_to?(:name) }
      raise GiveUp if descendants(m.node.body).any? { |y| y.respond_to?(:name) && names.include?(y.name) }

      t = temp
      @edits[x] = -> { t }
      t
    end

    # 足したメソッドを呼ぶ文面
    def invoke(m, r, args, block = nil)
      if m.ivar
        raise GiveUp if args.is_a?(String) ? !args.empty? : args.any? { _1.start_with?("*") }
        return misfit(m, Array(args)) unless m.takes?(args.size)
      end
      return m.writer? ? "(#{IVARS}(#{r})[:#{m.ivar.to_s.chomp("=")}] = #{Array(args)[0]})" : "#{IVARS}(#{r})[:#{m.ivar}]" if m.ivar
      return native(r, m.original, args, block) if m.node.nil?

      if args.is_a?(Array) && args.none? { _1.start_with?("*") } && !m.keywords? && !m.takes?(args.size)
        # 値を計算してから例外になる
        return misfit(m, args)
      end

      "#{helper_name(m)}(#{[r, *Array(args)].reject(&:empty?).join(", ")})#{block}"
    end

    # 別名でも、関数の名前は def の名前から作る
    # 同じクラスで定義し直した名前は、前の定義に番号を付ける
    def helper_name(m)
      @same_defs ||= @methods.select(&:node).group_by { |x| [owner_of(x), x.node.name] }.transform_values { |xs| xs.map(&:node).uniq(&:__id__) }
      same = @same_defs[[owner_of(m), m.node.name]]
      i = same.index { _1.equal?(m.node) }
      "#{PREFIX}#{owner_of(m)}_#{SourceRewrite.plain_name(m.node.name)}#{"_r#{i}" if i < same.size - 1}"
    end

    # def を書いたクラスかモジュール
    def owner_of(m) = @owners[m.node] || m.klass

    # 組み込みのメソッドを呼ぶ文面。args は引数の並びか、その文面
    def native(r, name, args, block = nil)
      return "#{PREFIX}core_dig(#{[r, *Array(args)].join(", ")})" if name == :dig && @subs.any? && !args.empty?
      return "#{PREFIX}like(#{r}, #{r}.merge(#{Array(args).join(", ")})#{block})" if name == :merge && @likes_own
      return "#{PREFIX}copy_#{name}(#{r})" if copied?(name) && args.empty? && block.nil?
      # `alias_method :get, :[]` に、`*xs` などを渡す
      return "#{r}.#{name}(#{args})#{block}" if args.is_a?(String) && OPERATORS.include?(name)
      return native_find(r, name, args, block) if @finds&.key?(name) && !args.empty?
      return "#{PREFIX}core_inspect_in(#{r})" if name == :inspect && @spelled && args.empty? && block.nil?
      return "#{PREFIX}core_to_s(#{r})" if name == :to_s && @spelled && @groups.key?(:inspect) && args.empty? && block.nil?
      return kept_copy(r, name, "#{r}.#{name}#{"(#{Array(args).join(", ")})" unless args.empty?}#{block}") unless OPERATORS.include?(name)

      # `m.-(1, 2)` のように、数の合わない引数を足したメソッドだけが受け取る形。組み込みの演算子に届いたら止まる
      return "(#{[*args, "#{PREFIX}out_of_model(\"an operator called with a wrong number of arguments\")"].join("; ")})" if args.is_a?(Array) && args.size != (UNARY.key?(name) ? 0 : 1) && !%i[[] []=].include?(name)

      case name
      when :[] then "#{r}[#{args.join(", ")}]"
      when :[]=
        # `alias put []=` には、`a.put(0, 2, x)` のように3つ渡せる
        raise GiveUp if args.size < 2

        "(#{r}[#{args[0...-1].join(", ")}] = #{args[-1]})"
      when :== then redefined?(:==) ? "#{PREFIX}core_equal(#{r}, #{args[0]})" : "(#{r} == #{args[0]})"
      when *UNARY.keys then "(#{UNARY[name]}#{r})"
      when :<=> then redefined?(:<=>) ? "#{PREFIX}core_compare(#{r}, #{args[0]})" : "(#{r} <=> #{args[0]})"
      else "(#{r} #{name} #{args[0]})"
      end
    end

    # `==` を定義し直したファイルの、組み込みの include?・member?・index。配列は、要素の `==` を前から呼ぶ
    def native_find(r, name, args, block)
      raise GiveUp if block || args.is_a?(String)
      # `index(/a/)` は、呼んだところの `$~` を変える
      raise GiveUp if name == :index && code.match?(/\$[~&`'+1-9]|\blast_match\b/n)
      return "#{r}.#{name}(#{args.join(", ")})" unless args.size == 1

      "#{PREFIX}core_#{FINDS[name]}(#{r}, #{args[0]})"
    end

    # name を定義し直したか（private にしただけなら、組み込みの操作は前と同じ）
    def redefined?(name) = @groups.fetch(name, []).any? { |m| m.node || m.original != name }

    # --- 呼び出しの文面 ---

    def call(n)
      return index_write(n) if n.is_a?(Prism::IndexOperatorWriteNode) || n.is_a?(Prism::IndexOrWriteNode) || n.is_a?(Prism::IndexAndWriteNode)
      return unless n.is_a?(Prism::CallNode)

      symbol_block(n) if n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode) && @groups.key?(n.block.expression.unescaped.to_sym) && !early?(n.block.expression)
      return ask(n) if asks?(n) && name_literal?(a = n.arguments.arguments[0]) && @groups.key?(a.unescaped.to_sym)
      return if !@groups.key?(n.name) || early?(n)

      recv = receiver(n) or return
      raise GiveUp if heredocs_in?(n)
      return attribute_write(n, recv) if n.attribute_write? && n.name != :[]=

      as = n.arguments&.arguments || []
      raise GiveUp if OPERATORS.include?(n.name) && (n.block || (n.safe_navigation? && !%i[== <=>].include?(n.name)) || as.size > 3 || as.any?(Prism::SplatNode))
      plain = n.block.nil? && as.none? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |c| a.is_a?(c) } } && @groups[n.name].none?(&:keywords?)
      raise GiveUp if !plain && !@groups[n.name].all? { |m| accepts?(m, as) || ((counted?(as) || splatted?(as)) && !m.keywords?) }
      plain ? helper_call(n, recv, as) : split_call(n, recv)
    end

    # 定数 r が指すクラスが、組み込みの name を持たないか。親が組み込みのクラスなら、そのクラスのメソッドも届くので決めない
    def plain_class?(r, name)
      return false if !r.is_a?(Prism::ConstantReadNode) || Class.method_defined?(name) || Class.private_method_defined?(name)

      own = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == r.name && !@opens.include?(c) }
      return own.empty? && !Object.const_get(r.name).respond_to?(name, true) if CORE_NAMES.include?(r.name)

      own.all? { |c| c.is_a?(Prism::ModuleNode) || c.superclass.nil? || c.superclass.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.superclass.name) && plain_class?(c.superclass, name) }
    end

    # このファイルのクラスが、自分のメソッドとして持ちうる名前
    def class_methods
      raise GiveUp if code.match?(/\bextend\b/n)

      @class_methods ||= @nodes.grep(Prism::DefNode).select { |d| d.receiver || enclosing(d, Prism::SingletonClassNode) }.map(&:name) +
                         @nodes.grep(Prism::SingletonClassNode).flat_map { |c| descendants(c) }.grep(Prism::SymbolNode).map { _1.unescaped.b.delete_suffix("=").to_sym }
    end

    # 引数の数が、文面で決まっているか
    def counted?(as) = as.none? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |c| a.is_a?(c) } }

    # `*xs` のほかは、ふつうの引数だけか
    def splatted?(as) = as.any?(Prism::SplatNode) && as.none? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

    # `r.f(*xs)`。数が合わないときの例外の文面は、受け手を引数にする前の数で書く
    def splat_call(m, r, args, amp, body)
      u = temp
      wrong = [("#{u}.size < #{m.requireds}" if m.requireds.positive?), ("#{u}.size > #{m.requireds + m.optionals}" unless m.params&.rest)].compact.join(" || ")
      "(#{u} = [#{args}]; #{wrong} ? raise(ArgumentError, \"wrong number of arguments (given \#{#{u}.size}, expected #{m.expected})\") : #{helper_name(m)}(#{[r, "*#{u}", amp].compact.join(", ")})#{body})"
    end

    # 数の合わない引数 args（文面の並び）で m を呼ぶ式。引数を読んでから例外になる
    def misfit(m, args)
      "(#{[*args, "raise(ArgumentError, \"wrong number of arguments (given #{args.size}, expected #{m.expected})\")"].join("; ")})"
    end

    # `r.tag = v`。式の値は v
    def attribute_write(n, recv)
      v = n.arguments.arguments[0]
      raise GiveUp if n.safe_navigation? || n.arguments.arguments.size != 1 || v.is_a?(Prism::SplatNode) || !@groups[n.name].all? { _1.takes?(1) }

      choices(n.name, @stage[n])
      t, u = temp, temp
      @edits[n] = lambda do
        "(#{t} = #{recv_text(recv)}; #{u} = (#{text(v)}); #{branches(n.name, t, @stage[n]) { |m| m ? invoke(m, t, [u]) : "(#{t}.#{n.name.to_s.chomp("=")} = #{u})" }}; #{u})"
      end
    end

    # `r[i] ||= v`・`r[i] += v`
    def index_write(n)
      stages = @stages[n] || {}
      names = %i[[] []=].select { |k| @groups.key?(k) && stages[k] != 0 }
      operator = n.is_a?(Prism::IndexOperatorWriteNode) && @groups.key?(n.binary_operator) && stages[n.binary_operator] != 0
      return if names.empty? && !operator

      i = n.arguments&.arguments
      raise GiveUp if operator || n.safe_navigation? || n.block || i&.size != 1 || i[0].is_a?(Prism::SplatNode) || n.receiver.nil? || heredocs_in?(n)
      raise GiveUp unless names.all? { |k| @groups[k].all? { |m| m.takes?(k == :[] ? 1 : 2) } }

      get = helper(:[], 1, stages[:[]]) if names.include?(:[])
      set = helper(:[]=, 2, stages[:[]=]) if names.include?(:[]=)
      t, u = temp, temp
      @edits[n] = lambda do
        read = get ? "#{get}(#{t}, #{u})" : "#{t}[#{u}]"
        write = ->(v) { set ? "#{set}(#{t}, #{u}, #{v})" : "(#{t}[#{u}] = #{v})" }
        value = "(#{text(n.value)})"
        body = case n
               when Prism::IndexOrWriteNode then "#{read} || #{write.(value)}"
               when Prism::IndexAndWriteNode then "#{read} && #{write.(value)}"
               else write.("#{read} #{n.binary_operator} #{value}")
               end
        "(#{t} = #{text(n.receiver)}; #{u} = (#{text(i[0])}); #{body})"
      end
    end

    # 引数の数が合うか（合わないときの ArgumentError は、受け手を引数にしたぶん数がずれる）
    def accepts?(m, as)
      return true if m.node.nil? && m.ivar.nil?
      # 足りないことのない数を渡せば、数の例外は起きない
      return true if m.params&.rest && given_at_least(m, as) >= m.requireds
      return m.params&.rest && m.requireds.zero? || (@subs.key?(m.klass) && @nodes.of(Prism::RescueNode, Prism::RescueModifierNode).none? { |n| n.is_a?(Prism::RescueNode) || n.is_a?(Prism::RescueModifierNode) }) if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      m.takes?(as.count { |a| !(m.keywords? && a.is_a?(Prism::KeywordHashNode)) })
    end

    # m に渡る引数の、文面からわかる少ないほうの数
    def given_at_least(m, as)
      as.sum do |a|
        case a
        when Prism::SplatNode then a.expression.is_a?(Prism::ArrayNode) ? a.expression.elements.count { |x| !x.is_a?(Prism::SplatNode) } : 0
        when Prism::KeywordHashNode then !m.keywords? && a.elements.any?(Prism::AssocNode) ? 1 : 0
        when Prism::ForwardingArgumentsNode then 0
        else 1
        end
      end
    end

    # 受け手の文面。書き換えなくてよい呼び出し（トップレベルのメソッド・クラスの関数など）は nil
    def receiver(n)
      if n.receiver.nil?
        d = enclosing(n, Prism::DefNode)
        m = @methods.find { _1.node.equal?(d) } if d
        # 届かない名前は method_body が書き換えた
        return reaches?(m, n.name) ? SELF : nil if m
        # ユーザーのクラスのメソッドの中と、トップレベル
        return nil unless general?(n.name)
        raise GiveUp if d.nil? && enclosing(n, Prism::ClassNode, Prism::ModuleNode)

        return "self"
      end
      return -> { text(n.receiver) } unless n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode)

      # クラスの関数の呼び出し（`C.new`・`Time.at` など）
      own = @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == n.receiver.name } || CORE_NAMES.include?(n.receiver.name)
      # `class Object` に足したメソッドは、クラスの値にも届く
      return -> { text(n.receiver) } if own && !@on_classes && @groups[n.name].size == 1 && @groups[n.name][0].klass == :Object && plain_class?(n.receiver, n.name) && class_methods.none?(n.name)
      return -> { text(n.receiver) } if own && @groups[n.name].any? { |m| core(m.klass) <= Module } && !general?(n.name)
      # クラスの new は、値の new より近い Class#new
      return nil if own && n.name == :new && @nodes.grep(Prism::ModuleNode).none? { |c| c.name == n.receiver.name } && !(Object.const_defined?(n.receiver.name) && !Object.const_get(n.receiver.name).is_a?(Class))
      raise GiveUp if own && general?(n.name)
      own ? nil : -> { text(n.receiver) }
    end

    # a のメソッドの self が、b を開いて足したメソッドを持ちうるか
    def related?(a, b) = core(a) <= core(b) || core(b) <= core(a) || core(b).instance_of?(Module)

    def recv_text(recv) = recv.is_a?(Proc) ? recv.call : recv

    # 値だけを渡す呼び出しは、呼び分ける関数にまとめる。受け手を書いた値から決められれば直接呼ぶ
    def helper_call(n, recv, as)
      stage = @stage[n]
      k = n.receiver && !@flags.key?(n.name) && !outside?(n) && literal_class(n.receiver)
      return @edits[n] = -> { "nil" } if k == NilClass && n.safe_navigation?

      if k
        _, m = choices(n.name, stage).find { |x, _| k <= core(x) }
        # 組み込みのメソッドを呼ぶ
        return if m.nil? && !%i[== <=> dig inspect to_s].include?(n.name)
        return @edits[n] = -> { "(#{recv_text(recv)}; #{misfit(m, as.map { argument_text(_1) })})".b } if m && !m.takes?(as.size)
        return @edits[n] = -> { m ? invoke(m, recv_text(recv), as.map { argument_text(_1) }) : native(recv_text(recv), n.name, as.map { argument_text(_1) }) }
      end

      # 正規表現を渡しうる呼び出しは、呼び出し元の `$~` を書くので、その場で呼び分ける
      return split_call(n, recv) if GeneratorPass::MATCHING.include?(n.name) && as.any? { |a| !constant?(a) } && code.match?(/\$[~&`'+\d]|\blast_match\b/n)

      fn = helper(n.name, as.size, stage, outside: outside?(n), bare: n.variable_call? && !OBJECTS.include?(choices(n.name, stage).last[0]))
      if n.safe_navigation?
        t = read_only?(n.receiver) ? nil : temp
        @edits[n] = lambda do
          r = recv_text(recv)
          "((#{t ? "#{t} = #{r}" : r}).nil? ? nil : #{fn}(#{[t || r, *as.map { argument_text(_1) }].join(", ")}))"
        end
      else
        @edits[n] = -> { "#{fn}(#{[recv_text(recv), *as.map { argument_text(_1) }].join(", ")})" }
      end
    end

    # 呼び分ける関数の名前。定義の途中で呼ぶものは、そこまでの定義から選ぶ別の関数にする。bare は、引数も括弧もない名前から呼ぶもの
    def helper(name, size, stage, outside: false, bare: false)
      choices(name, stage)
      ms, own = [defined_by(name, stage), own_by(name, stage)]
      part = "_v#{ms.size}_#{own.size}" if stage && (ms.size < @groups[name].size || (general?(name) && own.size < own_classes(name).size))
      fn = "#{PREFIX}on_#{SourceRewrite.plain_name(name)}#{"_#{size}" unless size.zero?}#{part}#{"_out" if outside}#{"_bare" if bare}"
      @helpers[fn] ||= [name, size, part && stage, outside, bare]
      fn
    end

    def argument_text(a)
      t = text(a)
      a.is_a?(Prism::CallNode) && a.arguments && a.opening_loc.nil? && a.message_loc&.slice&.match?(/\A\w/) ? "(#{t})" : t
    end

    # ブロックやキーワード引数を渡す呼び出しは、その場で呼び分ける
    def split_call(n, recv)
      choices(n.name, @stage[n])
      as = n.arguments&.arguments || []
      t = n.receiver && !read_only?(n.receiver) ? temp : nil
      @edits[n] = lambda do
        r = recv_text(recv)
        v = t || r
        args = n.arguments ? render(n.arguments.location.start_offset, n.arguments.location.end_offset, [n.arguments]) : nil
        block = n.block
        amp = text(block) if block.is_a?(Prism::BlockArgumentNode)
        list = [args, amp].compact.join(", ")
        body = " #{text(block)}" if block.is_a?(Prism::BlockNode)
        out = branches(n.name, v, @stage[n], bare: n.variable_call?, evaluated: quiet_block?(block) && as.all? { |a| read_only?(a.is_a?(Prism::SplatNode) ? a.expression : a) }) do |m|
          next private_error(m, v, list.empty? ? [] : ["[#{args}]"]).b if m&.hidden && outside?(n)

          next misfit(m, as.map { |a| argument_text(a) }).b if m && counted?(as) && !m.takes?(as.size) && !m.keywords?

          next splat_call(m, v, args, amp, body) if m&.node && splatted?(as) && !accepts?(m, as)

          m ? invoke(m, v, list, body) : native(v, n.name, list, body)
        end
        out = "#{v}.nil? ? nil : #{out}" if n.safe_navigation?
        t ? "(#{t} = #{r}; #{out})" : "(#{out})"
      end
    end

    # `r.is_a?(K1) ? … : r.is_a?(K2) ? … : …`。近いクラスから並べる
    def branches(name, r, stage = nil, none: false, evaluated: true, bare: false)
      out = choices(name, stage)
      text = if @flags.key?(name)
               out.flat_map { |k, m| m ? @groups[name].select { _1.klass == k }.reverse.map { |v| "#{test(k, r)} && #{flag_of(v)} ? #{yield(v)} : " } : "#{test(k, r)} ? #{yield(nil)} : " }
             else out.map { |k, m| OBJECTS.include?(k) ? yield(m) : "#{test(k, r)} ? #{yield(m)} : " }
             end
      text.unshift(*own_by(name, stage).map { |c| "#{r}.is_a?(#{c}) ? #{yield(nil)} : " }) if general?(name)
      text << (native?(name) && remains?(name, out) || none ? yield(nil) : (evaluated && lacking(name, r, bare) || "#{PREFIX}out_of_model(\"a call of #{name} on a value that may not have it\")")) unless OBJECTS.include?(out.last[0])
      text.join
    end

    # 開いたクラスのどれでもない値に呼んだときの NoMethodError。同じ名前を、ほかのところで定義していなければ書ける
    def lacking(name, r, bare)
      @tells = LacksPass.tells?(@src) if @tells.nil?
      return nil unless @tells && @subs.empty?

      @elsewhere ||= {}
      @elsewhere[name] = @nodes.any? { |n| made_elsewhere?(n, name) } unless @elsewhere.key?(name)
      return nil if @elsewhere[name]

      # 引数も括弧もない名前は、変数かもしれないので NameError になる
      return "raise(NameError, \"undefined local variable or method '#{name}' for #{described(r)}\")" if bare && !Object.private_method_defined?(name)

      "raise(NoMethodError, \"#{Object.private_method_defined?(name) ? "private method '#{name}' called" : "undefined method '#{name}'"} for #{described(r)}\")"
    end

    # n が、開いたクラスのほかで name のメソッドを作るか、`attr_reader :f`・`Struct.new(:f)` のように作るかもしれない名前か
    def made_elsewhere?(n, name)
      return n.name == name && (!n.receiver.nil? || !@opens.include?(enclosing(n, Prism::ClassNode, Prism::ModuleNode))) if n.is_a?(Prism::DefNode)
      return false unless (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped.delete_suffix("=") == name.to_s.delete_suffix("=")

      c = @parent[@parent[n]]
      !(c.is_a?(Prism::CallNode) && (%i[respond_to? send __send__ public_send].include?(c.name) || c.name.start_with?(PREFIX)))
    end

    # クラスの名前と、その値に呼ぶ足したメソッド（組み込みのメソッドなら nil）の並び
    def choices(name, stage = nil)
      ms = methods_by(name, stage)
      key = [name, defined_by(name, stage).size]
      return @choices[key] if @choices.key?(key)

      # Comparable などのモジュールは Object より近い
      ms = ms.sort_by.with_index { |m, i| [OBJECTS.index(m.klass) || -1, -core(m.klass).ancestors.size, i] }
      out = ms.flat_map { |m| [*nearer(m, ms).map { |c| [c, nil] }, [m.klass, m]] }
      check_branches(name, out, ms)
      # どの値にも当てはまる枝で終わる
      @choices[key] = out.take_while { |k, _| !OBJECTS.include?(k) } + out.select { |k, _| OBJECTS.include?(k) }.first(1)
    end

    OBJECTS = %i[Object Kernel].freeze

    # 組み込みのどのクラスの値でも、並べた枝が選ぶメソッドが、Ruby が ancestors の順に見つけるものと同じこと
    def check_branches(name, out, ms)
      (value_classes + @subs.values).each do |c|
        found = c.ancestors.lazy.filter_map { |k| ms.find { |m| core(m.klass).equal?(k) } || (k.method_defined?(name, false) && !(k.equal?(Range) && range_passes?(name)) && :native) }.first
        chosen = out.find { |x, _| c <= core(x) }
        raise GiveUp if chosen ? !(chosen[1] || :native).equal?(found) : found.is_a?(Method)
      end
    end

    def test(klass, r)
      # 意味論の is_a? は Regexp を受けない
      return "(#{r}.class.to_s == \"Regexp\")" if klass.to_s == "Regexp" && (method_names & %i[class ==]).empty?
      return %w[Class Module].include?(klass.to_s) ? "%w[#{klass.to_s == "Class" ? "Class" : "Class Module"}].include?(#{r}.class.to_s)" : "#{r}.is_a?(#{klass})" if @on_classes

      @subs.key?(klass) ? "#{PREFIX}is_#{klass}(#{r})" : "#{r}.is_a?(#{klass})"
    end

    # m より近くに、組み込みの同じ名前のメソッドを持つクラス（どれも、開いて置き換えていないもの）
    def nearer(m, ms)
      k = core(m.klass)
      # Range#count・Range#minmax などは、値によって上のモジュールのメソッドを呼ぶ
      raise GiveUp if k.instance_of?(Module) && k.method_defined?(m.name) && value_classes.any? { |c| c <= Range && c.method_defined?(m.name) && c.instance_method(m.name).owner.equal?(c) } && !range_own?(m.name)

      raise GiveUp if OBJECTS.include?(m.klass) && unlisted?(m.name)

      found = value_classes.select { |c| c < k && c.method_defined?(m.name) && !(k <= c.instance_method(m.name).owner) && ms.none? { |x| c <= core(x.klass) && core(x.klass) < k } }
      # Comparable・Enumerable を取り込んだこのファイルのクラスでは、Object より近いモジュールのメソッドが見つかる
      found += [Comparable, Enumerable].select { |c| OBJECTS.include?(m.klass) && c.method_defined?(m.name, false) && ms.none? { |x| core(x.klass).equal?(c) } && code.match?(/\b(?:include|extend|prepend)\b[^\n]*\b#{c}\b/n) }
      found -= [Range] if range_passes?(m.name)
      found.reject { |c| found.any? { |d| c < d } }.map(&:name)
    end

    # Range が自分の name で答え、上のモジュールの name を呼ばない書き方だけか
    def range_own?(name)
      return range_passes?(name) if name == :to_set

      name == :minmax && @subs.empty? && @nodes.none? { |n| !n.is_a?(Prism::CallNode) && called_names(n).include?(name) } && @nodes.grep(Prism::CallNode).all? { |n| n.name != name || n.block.nil? }
    end

    # Range#to_set は、終わりのある Range では上のモジュールの to_set を呼ぶだけ
    def range_passes?(name)
      name == :to_set && @groups[name].any? { |m| m.klass == :Enumerable } && @groups[name].none? { |m| m.klass == :Range } && !code.match?(/\bRange\b/n) && @nodes.grep(Prism::RangeNode).all? { |r| [r.left, r.right].all? { |x| x && constant?(x) && !x.is_a?(Prism::NilNode) } }
    end

    VALUE_CLASSES = [Array, Hash, String, Symbol, Integer, Float, Rational, Complex, Numeric, Range, Proc, ::Method, Exception, Struct, Regexp, MatchData, Enumerator, Time,
                     NilClass, TrueClass, FalseClass, Random, Set, Data, IO, Dir, Thread, ::Module, Class, *CORE_ERRORS.map { Object.const_get(_1) }].uniq.freeze

    # 値を作る書き方が決まっているクラスと、その書き方。なければ、その値はないので見分けない
    MADE_BY = { IO => /\$std|\bSTD(?:IN|OUT|ERR)\b|\b(?:IO|File|ARGF|Kernel|Process|open|popen)\b|\$[<>]/n, Dir => /\bDir\b/n, Random => /\bRandom\b/n, Thread => /\bThread\b/n, Data => /\bData\b/n,
                Time => /\b(?:Time|File|Process)\b/n, UncaughtThrowError => /\bthrow\b|\bUncaughtThrowError\b/n,
                MatchData => /match|=~|\$~|\b(?:MatchData|scan|sub!?|gsub!?|index|rindex|partition|rpartition|slice!?|case|grep)\b/n }.freeze

    # 上の並びにない組み込みのクラスのうち、値を作る書き方。Enumerator の `+` は、意味論の対象外で止まる
    UNLISTED = { UnboundMethod => /\binstance_method\b|\bunbind\b/n, Encoding => /[eE]ncoding\b/n, Enumerator::Chain => /\bchain\b/n, Binding => /\bbinding\b/n, Fiber => /\bFiber\b/n,
                 Thread::Queue => /Queue\b/n, Thread::Mutex => /\b(?:Mutex|Monitor)\b/n, Process::Status => /\$\?/n, IO::Buffer => /\bBuffer\b/n, Refinement => /\brefine\b/n }.freeze

    # Object に書いた name を、上の並びにないクラスの値が、自分の name で隠しうるか
    def unlisted?(name)
      UNLISTED.any? { |c, made| code.match?(made) && (c.method_defined?(name) || c.private_method_defined?(name)) && ![Object, Kernel, BasicObject].include?(c.instance_method(name).owner) }
    end

    # このファイルで値がありうる組み込みのクラス
    def value_classes
      # 代わりの Time（source_rewrite_time.rb）を入れた後は、組み込みの Time の値はない
      @value_classes ||= VALUE_CLASSES.reject { |c| c == Time && @src.include?("class Time__sr_v;") || MADE_BY[c] && !code.match?(MADE_BY[c]) && !code.match?(/\b(?:require|load|ObjectSpace)\b/n) }
                                      .then { |cs| class_values? || @on_classes ? cs : cs - [::Module, Class] }
    end

    # クラスやモジュールそのものを、値として使うことがありうるか（`C.new`・`is_a?(C)`・`rescue C` などのほかに使うか）
    def class_values?
      return @class_values unless @class_values.nil?

      names = CORE_NAMES + @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).select { |n| n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) || (n.is_a?(Prism::ConstantWriteNode) && n.value.is_a?(Prism::CallNode)) }.map(&:name)
      @class_values = code.match?(/(?<![\w@$])(?:class_exec|singleton_class|superclass|ancestors|const_get|constants|Module\.new|Class\.new|module_function)\b|\.(?:class|owner)\b|\bclass\s*<</n) || @nodes.of(Prism::DefNode, Prism::SelfNode, Prism::ConstantPathNode, Prism::ConstantReadNode).any? do |n|
        case n
        when Prism::DefNode then !n.receiver.nil?
        when Prism::SelfNode then enclosing(n, Prism::DefNode).nil?
        when Prism::ConstantPathNode then !@parent[n].is_a?(Prism::ConstantPathNode) && names.include?(n.name) && !class_only?(n)
        when Prism::ConstantReadNode then names.include?(n.name) && !class_only?(n)
        end
      end
    end

    def class_only?(n)
      up = @parent[n]
      return true if [Prism::ClassNode, Prism::ModuleNode, Prism::RescueNode, Prism::ConstantPathNode].any? { up.is_a?(_1) }
      # `Array.itself` などは、クラスそのものを返す
      return up.receiver.equal?(n) && !@groups.key?(up.name) && !%i[itself then yield_self tap dup clone freeze send __send__ public_send].include?(up.name) if up.is_a?(Prism::CallNode)

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && (%i[is_a? kind_of? instance_of?].include?(c.name) || (c.receiver.nil? && %i[raise include].include?(c.name)))
    end

    # 開いたクラスのほかに、この名前のメソッドを持つ値がありうるか
    def native?(name) = BUILTIN[name] || own_classes(name).any?

    # 枝 out のどれにも当てはまらない値のうちに、組み込みかこのファイルの name を持つものがあるか。定義がまだなら、開いたクラスの値も組み込みのものを呼ぶ
    def remains?(name, out)
      own_classes(name).any? || value_classes.any? { |c| c.method_defined?(name) && (@flags.key?(name) || out.none? { |k, _| c <= core(k) }) }
    end

    # このファイルのクラスのうち、この名前のメソッドを自分で定義するもの。@own_from は、開き直したクラスでも、はじめに定義する文の番号
    def own_classes(name)
      @own_from ||= {}
      (@own ||= {})[name] ||= @nodes.filter_map do |c|
        case c
        when Prism::ClassNode, Prism::ModuleNode
          next if @opens.include?(c)
          next unless defines?(c.body, name) || (c.is_a?(Prism::ClassNode) && c.superclass && struct_member?(c.superclass, name))
          raise GiveUp unless c.constant_path.is_a?(Prism::ConstantReadNode)
        when Prism::ConstantWriteNode
          next unless c.value.is_a?(Prism::CallNode) && (struct_member?(c.value, name) || defines?(c.value.block, name))
        else next
        end
        @own_from[[name, c.name]] = [@own_from[[name, c.name]], top_index(c)].compact.min
        c.name
      end.uniq
    end

    def defines?(body, name)
      return false if body.nil?

      descendants(body).any? do |d|
        (d.is_a?(Prism::DefNode) && d.name == name) || (d.is_a?(Prism::AliasMethodNode) && d.new_name.slice.delete_prefix(":") == name.to_s) ||
          (d.is_a?(Prism::CallNode) && %i[attr_reader attr_accessor attr_writer alias_method].include?(d.name) && (d.arguments&.arguments || []).any? { |a| name_literal?(a) && a.unescaped == name.to_s })
      end
    end

    def struct_member?(v, name)
      v.is_a?(Prism::CallNode) && v.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[v.name] == v.receiver.name &&
        (v.arguments&.arguments || []).any? { |a| name_literal?(a) && a.unescaped == name.to_s }
    end

    # `xs.map(&:second)` は `xs.map { |x| __sr_on_second(x) }`
    def symbol_block(n)
      name = n.block.expression.unescaped.to_sym
      # 開いたクラスのメソッドの中の、受け手のない呼び出し
      inside = n.receiver.nil? && (d = enclosing(n, Prism::DefNode)) && @methods.any? { _1.node.equal?(d) } && core(@methods.find { _1.node.equal?(d) }.klass).public_method_defined?(n.name)
      raise GiveUp unless (n.receiver || inside) && (ONE.include?(n.name) || KEYED.include?(n.name) && n.arguments.nil?) && @groups[name].all? { |m| m.takes?(0) } && !heredocs_in?(n)

      stage = @stage[n.block.expression]
      choices(name, stage)
      x = temp
      split = @groups[name].any?(&:keywords?)
      fn = helper(name, 0, stage) unless split
      @edits[n.block] = -> { "" }
      raise GiveUp if @groups.key?(n.name)

      @edits[n] = lambda do
        args = n.arguments ? "(#{render(n.arguments.location.start_offset, n.arguments.location.end_offset, [n.arguments])})" : ""
        "#{inside ? "#{SELF}." : "#{text(n.receiver)}#{n.call_operator}"}#{n.name}#{args} { |#{x}| #{split ? branches(name, x, stage) { |m| m ? invoke(m, x, "") : "#{x}.#{name}" } : "#{fn}(#{x})"} }"
      end
    end

    # 呼び分ける関数は、その名前の最後の定義の後に置く
    def put_helpers
      texts = Hash.new { |h, k| h[k] = [] }.compare_by_identity
      first = @subs.empty? ? @flags.values.flatten.uniq.map { "#{_1} = false" } : sub_helpers
      # 写しを作る呼び出し（`x.dup`）は、クラスを開く前にもありうる
      first += ivar_helpers + copy_helpers + ask_helpers if @subs.empty? && @copy_calls
      texts[@opens.min_by { _1.location.start_offset }].concat(view_helpers + object_ivar_helpers + (@subs.empty? && !@copy_calls ? ivar_helpers : []))
      spelled = spelled_helpers
      @helpers.each do |fn, (name, size, stage, outside, bare)|
        args = %w[a b c d e f g h].first(size)
        raise GiveUp if args.size < size

        list = args.map { ", #{_1}" }.join
        body = branches(name, "r", stage, bare:) { |m| m&.hidden && outside ? private_error(m, "r", []) : m ? invoke(m, "r", args) : native("r", name, args) }
        # `x[i] = v` の値は v
        (sub_only?(name) || @flags.key?(name) ? first : texts[methods_by(name, stage).map(&:open).max_by { _1.location.start_offset }]) << (name == :[]= ? "def #{fn}(r#{list}); #{body}; #{args.last}; end" : "def #{fn}(r#{list}) = #{body}")
      end
      spelled.each { |name, text| sub_only?(name) || @flags.key?(name) ? first << text : texts[@groups[name].map(&:open).max_by { _1.location.start_offset }] << text }
      @helper_texts = {}.compare_by_identity.merge!(texts.transform_values { _1.join("; ") })
      prepend_definitions { "#{first.join("; ")};" } unless first.empty?
    end

    # --- 組み込みのクラスを継承したクラス ---
    #
    # `S.new(…)` は組み込みのクラスの値を作り、S の値だったことをグローバル変数の表に覚える。値が S のものかは、表を `equal?` で探して決める。

    # 継承したクラスの定数と、クラスが見える呼び出し
    def sub_uses
      return if @subs.empty?
      raise GiveUp if code.match?(/\b(?:superclass|ancestors|allocate|try_convert|Marshal|initialize_copy|(?<!undefined )method|public_method|full_message)(?!\w)/n)
      # 組み込みのメソッドが投げた例外の文面には、値のクラスの名前が入る
      @nodes.of(Prism::LocalVariableReadNode, Prism::GlobalVariableReadNode).each { |n| error_read(n) if rescue_variable?(n) || (n.is_a?(Prism::GlobalVariableReadNode) && n.name == :$!) }

      # Hash は、String のキーは写すが、継承したクラスの値は写さない
      if @subs.any? { |_, k| k <= String }
        raise GiveUp if code.match?(/\b(?:group_by|tally|Set|to_set|compare_by_identity)\b/n)

        @string_keys = @nodes.filter_map { |n| open_key(n) }
        raise GiveUp if @nodes.grep(Prism::BlockArgumentNode).any? { |b| b.expression.is_a?(Prism::SymbolNode) && MAKES_KEYS.include?(b.expression.unescaped.to_sym) }
        @made_hashes = @nodes.grep(Prism::CallNode).select { |n| MAKES_KEYS.include?(n.name) && n.receiver && !n.receiver.is_a?(Prism::SelfNode) || n.name == :[] && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Hash }
        # キーになった値は写しなので、元の値と同じではない
        raise GiveUp if !@string_keys.empty? && @nodes.grep(Prism::CallNode).any? { |n| n.name == :equal? }
      end

      # 組み込みが出力先の write を呼ぶ
      raise GiveUp if @nodes.grep(Prism::GlobalVariableWriteNode).any? { |n| %i[$stdout $stderr $stdin].include?(n.name) }

      @plain = @plain_own.to_h { [_1, true] }
      @likes = true if @likes_own
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::ConstantPathWriteNode, Prism::ConstantWriteNode, Prism::CallNode).each do |n|
        case n
        when Prism::ConstantReadNode then sub_constant(n) if @subs.key?(n.name)
        when Prism::ConstantPathNode, Prism::ConstantPathWriteNode, Prism::ConstantWriteNode
          raise GiveUp if descendants(n).any? { |x| x.is_a?(Prism::ConstantReadNode) && @subs.key?(x.name) }
        when Prism::CallNode then sub_call(n)
        end
      end
    end

    # 渡した値をキーにした Hash を作る、組み込みのメソッド
    MAKES_KEYS = %i[to_h transform_keys transform_keys! invert].freeze

    # 書いた値でない、Hash のキー（配列の添字のこともある）
    def open_key(n)
      key = n.is_a?(Prism::AssocNode) ? n.key : (n.is_a?(Prism::CallNode) && %i[[]= store].include?(n.name) ? n.arguments&.arguments&.first : nil)
      key ||= n.arguments&.arguments&.first if n.is_a?(Prism::IndexOperatorWriteNode) || n.is_a?(Prism::IndexOrWriteNode) || n.is_a?(Prism::IndexAndWriteNode) || n.is_a?(Prism::IndexTargetNode)
      key unless key.nil? || constant?(key)
    end

    def trap_keys
      (@string_keys || []).each do |x|
        raise GiveUp if x.is_a?(Prism::SplatNode) || heredocs_in?(x)

        was = @edits[x]
        @edits[x] = -> { "#{PREFIX}key(#{was ? instance_exec(&was) : inner(x)})" }
      end
      (@made_hashes || []).each do |x|
        raise GiveUp if heredocs_in?(x)

        was = @edits[x]
        @edits[x] = -> { "#{PREFIX}keyed(#{was ? instance_exec(&was) : inner(x)})" }
      end
    end

    # 捕まえた例外の文面に、書き換えた後の値のクラスの名前が入っていれば止まる印をつける
    def error_read(n)
      up = @parent[n]
      return if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && (%i[class is_a? kind_of? instance_of?].include?(up.name) || (up.name == :message && plain_error?(n)))
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| %i[message detailed_message full_message].include?(d.name) }
      raise GiveUp if @nodes.any? { |h| heredoc?(h) && descendants(h).include?(n) }

      @checks_errors = true
      @edits[n] = -> { "#{PREFIX}error(#{n.name})" }
    end

    def plain_error?(n)
      ex = enclosing(n, Prism::RescueNode)&.exceptions || []
      ex.any? && ex.all? { |e| e.is_a?(Prism::ConstantReadNode) && PLAIN_ERRORS.include?(e.name) }
    end

    def sub_constant(n)
      up = @parent[n]
      return if up.is_a?(Prism::ClassNode) && (up.constant_path.equal?(n) || up.superclass.equal?(n))

      if up.is_a?(Prism::CallNode) && up.receiver.equal?(n)
        base = core(n.name).superclass
        base = base.superclass until base.name
        return class_function_call(up, n.name) if @class_functions.key?([n.name, up.name])

        case up.name
        when :new
          return sub_new(up, n.name)
        when :[]
          raise GiveUp unless base == Array && up.block.nil? && up.opening == "["
          return @edits[up] = -> { "#{PREFIX}tag_#{n.name}(#{render(up.opening_loc.start_offset, up.location.end_offset, [up.arguments].compact)})" }
        when :===
          return @edits[up] = -> { "#{PREFIX}is_#{n.name}(#{text(up.arguments.arguments[0])})" } if up.arguments&.arguments&.size == 1
        when :==, :!=, :name, :to_s, :inspect then return
        end
      end
      c = @parent[up] if up.is_a?(Prism::ArgumentsNode)
      return if c.is_a?(Prism::CallNode) && (%i[== !=].include?(c.name) || (%i[p puts].include?(c.name) && c.receiver.nil?))

      return if c.is_a?(Prism::CallNode) && c.name == :instance_of? && c.receiver

      if c.is_a?(Prism::CallNode) && %i[is_a? kind_of?].include?(c.name) && c.receiver && !c.safe_navigation?
        return @edits[c] = -> { "#{PREFIX}is_#{n.name}(#{text(c.receiver)})" }
      end
      class_value(n)
    end

    # 継承したクラス name の new
    def sub_new(n, name)
      return if new_with_init(n, name)
      raise GiveUp if heredocs_in?(n) || n.safe_navigation?

      base = sub_base(name)
      # 配列を1つ渡す Array.new は、その写し
      as = n.arguments&.arguments || []
      if base == Array && as.size == 1 && n.block.nil? && !as[0].is_a?(Prism::IntegerNode)
        raise GiveUp if as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode)
        return @edits[n] = -> { "#{PREFIX}tag_#{name}(#{text(as[0])})" } if as[0].is_a?(Prism::ArrayNode)

        @arrays = true
        return @edits[n] = -> { "#{PREFIX}tag_#{name}(#{PREFIX}array(#{text(as[0])}))" }
      end
      return @edits[n] = -> { "#{PREFIX}tag_#{name}(#{base}.#{render(n.message_loc.start_offset, n.location.end_offset, [n.arguments, n.block].compact)})" }
    end

    # 値を写すメソッドと、値のクラスを答えるメソッド
    COPIES = { to_a: [Array, "r + []"], to_s: [String, 'r + ""'], to_str: [String, 'r + ""'], to_h: [Hash, "r.merge({})"], dup: nil, clone: nil }.freeze

    def sub_call(n)
      return if @groups.key?(n.name)

      case n.name
      when :[]=
        # CRuby は、継承したクラスの値への `a[i] = v` では、`send` と同じく、凍結を添字の範囲より先に調べる
        i = n.arguments&.arguments&.first
        return if n.arguments&.arguments&.size != 2 || i.is_a?(Prism::SplatNode) || heredocs_in?(i) || @subs.none? { |_, k| k <= Array }

        was = @edits[i]
        @edits[i] = -> { sent_index(was ? instance_exec(&was) : inner(i)) }
      when :is_a?, :kind_of? then raise GiveUp unless n.arguments&.arguments&.all? { |a| a.is_a?(Prism::ConstantReadNode) || a.is_a?(Prism::ConstantPathNode) }
      when :-@, :dedup, :encode
        # 継承したクラスの値を返すことがある
        raise GiveUp if @subs.any? { |_, k| k <= String } && (n.name != :-@ || !numeric?(n.receiver))
      when :merge, :compact
        return if n.name == :compact && literal_class(n.receiver) == Array
        return if @subs.none? { |_, k| k <= Hash }
        # Array の compact は、いつも新しい Array を作る
        raise GiveUp if n.receiver.nil? || n.safe_navigation? || heredocs_in?(n) || (n.name == :compact && @subs.any? { |_, k| k <= Array })

        @likes = true
        t = temp
        after = n.call_operator_loc.start_offset
        @edits[n] = -> { "(#{t} = #{text(n.receiver)}; #{PREFIX}like(#{t}, #{t}".b + render(after, n.location.end_offset, [n.arguments, n.block].compact) + "))".b }
      when :instance_of?
        raise GiveUp if @nodes.of(Prism::DefNode).any? { |d| d.name == :instance_of? }

        a = n.arguments&.arguments
        raise GiveUp unless n.receiver && !n.safe_navigation? && a&.size == 1 && a[0].is_a?(Prism::ConstantReadNode)
        raise GiveUp if @nodes.grep(Prism::DefNode).any? { _1.name == :instance_of? }
        fn = class_helper
        @edits[n] = -> { "(#{fn}(#{text(n.receiver)}) == #{a[0].name})" }
      when :class
        raise GiveUp if n.receiver.nil? || n.safe_navigation?
        up = @parent[n]
        if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !%i[== != name to_s inspect].include?(up.name)
          up.name == :new ? @subclass_values = true : raise(GiveUp)
        end
        @class_shown = true if @subs.any?
        fn = class_helper
        @edits[n] = -> { "#{fn}(#{text(n.receiver)})" }
      when *COPIES.keys
        kind = COPIES[n.name]
        return if kind && @subs.none? { |_, k| k <= kind[0] }
        return if n.receiver && literal_class(n.receiver)
        # ブロックを渡す to_h は、いつも新しい Hash を作る
        return if n.name == :to_h && n.block.is_a?(Prism::BlockNode)
        raise GiveUp if n.block || n.safe_navigation?
        return (d_of(n); copy_with_arguments(n)) if n.arguments && n.name != :to_s
        return if n.arguments

        @plain[n.name] = true
        d_of(n)
        @edits[n] = -> { "#{PREFIX}copy_#{n.name}(#{n.receiver ? text(n.receiver) : SELF})" }
      end
      raise GiveUp if n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode) && %w[class dup clone to_a to_str to_h compact dedup -@ encode].include?(n.block.expression.unescaped)
    end

    # レシーバのない呼び出し n を書いた、足したメソッド
    def d_of(n)
      return if n.receiver

      d = enclosing(n, Prism::DefNode)
      raise GiveUp if @methods.none? { _1.node.equal?(d) }
      d
    end

    # `to_a(*xs)`。引数がなければ写し、あれば組み込みのメソッドの例外
    def copy_with_arguments(n)
      as = n.arguments.arguments
      raise GiveUp if heredocs_in?(n) || %i[dup clone].include?(n.name) || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      @plain[n.name] = true
      r, t = temp, temp
      @edits[n] = -> { "(#{r} = #{n.receiver ? text(n.receiver) : SELF}; #{t} = [#{as.map { |a| text(a) }.join(", ")}]; #{t}.empty? ? #{PREFIX}copy_#{n.name}(#{r}) : #{r}.#{n.name}(*#{t}))" }
    end

    # 組み込みの name が、継承したクラスの値を写して元のクラスの値にするもので、このファイルがその name を定義し直しているか
    def copied?(name) = !@subs.empty? && @plain_own&.include?(name)

    # 継承したクラスが定義し直した、値を写すメソッド。ほかのクラスの値の分に、写す関数を使う
    def own_copies
      return if @subs.empty?

      @plain_own = COPIES.keys.select { |c| @groups.key?(c) && (COPIES[c].nil? || @subs.any? { |_, k| k <= COPIES[c][0] }) }
      @likes_own = @groups.key?(:merge) && @subs.any? { |_, k| k <= Hash }
    end

    # 文面から数とわかる式
    def numeric?(n)
      n = n.body.body[0] while n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1
      n.is_a?(Prism::IntegerNode) || n.is_a?(Prism::FloatNode) || n.is_a?(Prism::RationalNode) || (n.is_a?(Prism::CallNode) && (%i[size length to_i to_f abs count hash].include?(n.name) || (%i[- * /].include?(n.name) && numeric?(n.receiver))))
    end

    # 継承したクラスの、下から順の並び
    def sub_order = @subs.keys.sort_by.with_index { |k, i| [-@subs[k].ancestors.size, i] }

    # 値のクラスを答える関数の名前
    def class_helper
      @asks_class = true
      "#{PREFIX}class"
    end

    # String を変えるメソッドと、凍結や同一性を見るもの
    CHANGES_TEXT = /\b(?:replace|concat|insert|prepend|clear|force_encoding|setbyte|append_as_bytes|frozen\?|FrozenError|equal\?|object_id|__id__|instance_variable_set|compare_by_identity|attr_writer|attr_accessor|unicode_normalize!|encode!|\w+!(?=[\s(;.]|$))|[\w)\]"'] ?<< ?/n

    # キーにした後で元の値を変えるか、凍結や同一性を見るか。Ruby は、継承したクラスの値をキーにするとき、写しも凍結もしない
    def key_watched?
      code.match?(CHANGES_TEXT) || @nodes.grep(Prism::DefNode).any? do |d|
        d.name != :initialize && descendants(d).any? { |x| x.class.name.match?(/InstanceVariable\w*WriteNode|InstanceVariableTargetNode/) }
      end
    end

    def sub_helpers
      order = sub_order
      base = ->(k) { BASES.find { |b| @subs[k] <= Object.const_get(b) } }
      if @checks_errors
        # まだ1つも作っていないクラスの値は、文面に出ない。`into String` の String は、変換する先のクラスで、値のクラスではない
        named = BASE_CLASSES.filter_map { |b|
          subs = @subs.select { |_, k| k <= b }.keys
          "(#{subs.map { |k| "!$#{PREFIX}all_#{k}.empty?" }.join(" || ")}) && m.include?(\"#{b}\")" if subs.any?
        }.join(" || ")
        error = ["def #{PREFIX}error(e); return e unless e.is_a?(Exception); m = e.message; m = m.is_a?(String) ? m.sub(/ into (?:Array|String|Hash)\\z/, \"\") : \"\"; (#{named}) ? #{PREFIX}out_of_model(\"a message with the class of a subclass of a built-in class\") : e; end"]
      end
      out = (error || []) + order.map { |k| "def #{PREFIX}is_#{k}(r) = r.is_a?(#{base.(k)}) && $#{PREFIX}all_#{k}.any? { |v| v.equal?(r) }" }
      out += order.map { |k| "def #{PREFIX}tag_#{k}(r); #{order.select { |u| @subs[k] <= @subs[u] }.map { |u| "$#{PREFIX}all_#{u} << r" }.join("; ")}; r; end" }
      out << "def #{PREFIX}array(a) = a.is_a?(Array) ? a + [] : Array.new(a)" if @arrays
      if @made_hashes&.any?
        # 組み込みのメソッドは String のキーを写すので、継承したクラスの値だったかは、同じ中身の値があるかで見る
        out << "def #{PREFIX}keyed(h); #{PREFIX}out_of_model(\"a subclass of String as a key of a Hash\") if h.is_a?(Hash) && (#{order.select { |k| @subs[k] <= String }.map { |k| "$#{PREFIX}all_#{k}.any? { |v| h.key?(v) }" }.join(" || ")}); h; end"
      end
      if @string_keys&.any?
        # `[]=` を自分で定義したクラスがあれば、キーは写さずにそのメソッドへ渡る
        out << "def #{PREFIX}key(v) = #{order.select { |k| @subs[k] <= String }.map { |k| "#{PREFIX}is_#{k}(v) && !v.frozen? ? #{@groups.key?(:[]=) || key_watched? ? "#{PREFIX}out_of_model(\"a subclass of String as a key of a Hash\")" : "#{tagged_copy(k, "v + \"\"").sub("ivars_to(r,", "ivars_to(v,")}.freeze"} : " }.join}v"
      end
      @plain.each_key do |name|
        kind, copy = COPIES[name]
        ks = order.select { |k| kind.nil? || @subs[k] <= kind }
        out << "def #{PREFIX}copy_#{name}(r) = #{ks.map { |k| "#{PREFIX}is_#{k}(r) ? #{copy || tagged_copy(k, "r.#{name}")} : " }.join}#{name == :to_s && @spelled && @groups.key?(:inspect) ? "#{PREFIX}core_to_s(r)" : "r.#{name}"}"
      end
      out << "def #{PREFIX}class(r) = #{order.map { |k| "#{PREFIX}is_#{k}(r) ? #{k} : " }.join}r.class" if @asks_class
      out += ivar_helpers + like_helper + trap_helpers + class_guard
      # クラスを答える関数が、定義の前にも名前を読めるように、始めに置く
      raise GiveUp if @opens.any? { |o| @subs.key?(o.name) && named_before?(o) }
      order.map { |k| "class #{k}; end" } + out + order.map { |k| "$#{PREFIX}all_#{k} = []" }
    end
  end

  # `second?`・`flip!` を、名前の途中に置ける形にする
  def self.plain_name(name) = (OperatorPass::NAMES[name] unless name == :to_s) || { :<=> => "cmp", :=== => "case_eq" }[name] || name.to_s.sub("?", "_p").sub("!", "_bang").sub("=", "_set")
end
