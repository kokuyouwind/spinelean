# frozen_string_literal: true

module SourceRewrite
  # 組み込みのクラスに足したクラスのメソッドを、トップレベルのメソッドに書き換える（docs/decisions/2026-12-24-core-class-stages.md）。
  #
  #   class Array                                class Array
  #     def self.wrap(x) = x.nil? ? [] : [x]      end; def __sr_Array_c_wrap(x) = x.nil? ? [] : [x]; class Array
  #   end                                        end
  #   Array.wrap(1)                              __sr_Array_c_wrap(1)
  #
  # クラスを値として受け取った変数からも呼べる。同じ名前を、クラスかもしれない値に呼んでいれば、そのクラスかを見て呼び分ける。
  #
  #   k.wrap(1)                                  (t = k; Array == t ? __sr_Array_c_wrap(1) : t.wrap(1))
  #
  # def を外した後のクラスは、CorePass か harness/ast.rb が読む。
  class CoreSingletonPass < Pass
    include CoreFacts

    # 1つのクラスのメソッド。open は開いたクラスの文
    Method = Struct.new(:klass, :name, :node, :open)

    # Ruby が暗黙に呼ぶか、クラスの値の表示・比較に使う名前
    IMPLICIT = %i[=== == != inherited name to_s inspect hash eql? equal? class is_a? kind_of? instance_of? try_convert exception method_missing respond_to?
                  respond_to_missing? const_missing superclass ancestors _load call to_proc].freeze
    # 値を作るメソッドを置き換えてよいクラス。どれも、リテラルや組み込みのメソッドが値を作るときには、置き換えたものを呼ばない
    # （Set.new は Enumerable#to_set が、例外の new は raise が呼ぶ）
    MAKES = { new: %i[Array Hash String Range Time Regexp Random File Dir Enumerator], allocate: %i[Array Hash String], :[] => %i[Array Hash String Dir],
              open: %i[File Dir IO] }.freeze
    # `allocate` が作る値
    BLANKS = { Array: "[]", Hash: "{}", String: "String.new" }.freeze

    private

    def plan
      @methods = @root.statements.body.select { |n| core_open?(n) }.flat_map { |n| methods_of(n) }
      return if @methods.empty?
      raise GiveUp if code.match?(CorePass::REFLECTION) || @nodes.grep(Prism::DefNode).any? { |n| HOOKS.include?(n.name) }

      @table = @methods.to_h { |m| [[m.klass, m.name], m] }
      # 定義し直すと、呼ぶ時によってメソッドが変わる
      raise GiveUp if @table.size != @methods.size

      check_order
      check_names
      @methods.each { |m| body(m) }
      @nodes.grep(Prism::CallNode).each { |n| call(n) if !@early.key?(n) }
    rescue GiveUp
      @edits.clear
    end

    def core_open?(n)
      (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.name) && Object.const_defined?(n.name)
    end

    def methods_of(n)
      return [] unless n.body.is_a?(Prism::StatementsNode)

      found = n.body.body.select { |d| d.is_a?(Prism::DefNode) && d.receiver.is_a?(Prism::SelfNode) }
      return [] if found.empty?
      # `File` などの中身を、ほかの段が置いたクラス
      raise GiveUp if n.body.body.first.then { |d| d.is_a?(Prism::DefNode) && d.name == :__sr_library }
      # private は、クラスを開き直すと元に戻る
      raise GiveUp if heredocs_in?(n) || n.body.body.any? { |d| !d.is_a?(Prism::DefNode) && !d.is_a?(Prism::AliasMethodNode) && !mixes?(d) }

      found.map { |d| Method.new(n.name, d.name, d, n) }
    end

    # `include M`。フックのあるモジュールは、plan があきらめている
    def mixes?(d) = d.is_a?(Prism::CallNode) && d.name == :include && d.receiver.nil? && d.block.nil? && d.arguments&.arguments.to_a.all?(Prism::ConstantReadNode)

    def core(name) = Object.const_get(name)

    def check_order
      @early = {}.compare_by_identity
      @methods.group_by(&:name).each do |name, ms|
        raise GiveUp if IMPLICIT.include?(name) || !(name == :[] || name.match?(/\A[a-z]\w*[?!]?\z/) || operator?(name)) || ms.any? { |m| moved?(m) }

        at = ms.map { top_index(_1.open) }
        raise GiveUp if called_before(at.max).include?(name)

        loud_before(at.max).each do |i|
          direct_nodes(i).each do |n|
            next unless called_names(n).include?(name)
            raise GiveUp if i >= at.min || !at_once?(n)

            @early[n] = true
          end
        end
      end
    end

    # `def self.=~(x)`・`def self.+(x)` など、`K + x` と書いて呼ぶもの。クラスを値にしていれば、値の `+` と区別しない
    def operator?(name) = CorePass::OPERATORS.include?(name) && !CorePass::UNARY.key?(name) && name != :[]= && !class_values?

    # 前の段が、組み込みの K.f の呼び出しを足したか、別の形に直したか
    def moved?(m)
      return true if MAKES.key?(m.name) && !MAKES[m.name].include?(m.klass)
      return false unless native?(m.klass, m.name)

      written = /\b#{m.klass}(?:#{m.name == :[] ? "\\[" : "(?:\\.|::)#{Regexp.escape(m.name.to_s)}(?![\\w?!])"})/n
      @src.include?("#{PREFIX}library") || @src.b.scan(written).size != @counter.original.b.scan(written).size
    end

    def native?(k, name) = core(k).respond_to?(name, true)

    def names = @names ||= @methods.map(&:name).uniq

    # 足した名前を、`K.f(…)` と、クラスの中の `f(…)`・`self.f(…)` のほかの形で使っていないこと
    def check_names
      @nodes.each do |n|
        next if n.is_a?(Prism::DefNode) || @early.key?(n)

        case n
        when Prism::CallNode
          next unless names.include?(n.name) && n.receiver

          m = method_at(n)
          next if n.receiver.is_a?(Prism::SelfNode) && m
          next choose(n) unless n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode) || plain_value?(n.receiver)
          next choose(n) if n.receiver.is_a?(Prism::ConstantReadNode) && stored?(n.receiver.name)
          raise GiveUp if n.receiver.is_a?(Prism::ConstantPathNode)
          raise GiveUp if n.receiver.is_a?(Prism::ConstantReadNode) && target(n).nil? && !separate?(n.receiver.name)
        when Prism::SymbolNode, Prism::StringNode then raise GiveUp if names.include?(n.unescaped.b.to_sym) && !member?(n) && class_values? && sendable?(n)
        when Prism::DefinedNode then raise GiveUp if descendants(n).any? { |x| x.is_a?(Prism::CallNode) && names.include?(x.name) }
        else raise GiveUp if called_names(n).any? { names.include?(_1) } && (class_values? || n.respond_to?(:receiver) && n.receiver.is_a?(Prism::ConstantReadNode))
        end
        # 名前が文面にない呼び出し
        raise GiveUp if n.is_a?(Prism::CallNode) && NAMED.include?(n.name) && n.arguments && !%i[inject reduce].include?(n.name) && !n.arguments.arguments[0].respond_to?(:unescaped) && class_values?
      end
    end

    # Symbol か文字列のリテラル n が、呼ぶメソッドの名前になりうるか。名前を渡して呼ぶ所と、名前がわからない呼び出しのほかでは、ただの値
    TAKES_NAMES = (NAMED + %i[public_send define_method alias_method instance_method singleton_method define_singleton_method private_class_method public_class_method try]).freeze
    def sendable?(n)
      up = @parent[n]
      up = @parent[up] while [Prism::ArgumentsNode, Prism::ParenthesesNode, Prism::StatementsNode].include?(up.class)
      return true if up.is_a?(Prism::BlockArgumentNode) || up.is_a?(Prism::AliasMethodNode) || (up.is_a?(Prism::CallNode) && TAKES_NAMES.include?(up.name))

      @computed_names ||= [code.match?(/\b(?:to_proc|method_missing)\b/n) || @nodes.of(Prism::CallNode, Prism::BlockArgumentNode).any? do |c|
        next !c.expression.is_a?(Prism::SymbolNode) if c.is_a?(Prism::BlockArgumentNode)

        TAKES_NAMES.include?(c.name) && c.arguments && !c.arguments.arguments[0].respond_to?(:unescaped)
      end]
      @computed_names[0]
    end

    # `Struct.new(:f)` のメンバーの名前か
    def member?(n)
      c = @parent[@parent[n]]
      c.is_a?(Prism::CallNode) && c.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[c.name] == c.receiver.name
    end

    # メソッドを足したクラスを、値として使うことがありうるか（`K.f`・`is_a?(K)`・`rescue K` などのほかに使うか）
    def class_values?
      return @class_values unless @class_values.nil?

      ks = @methods.map(&:klass).uniq
      @class_values = code.match?(/(?<![\w@$])(?:singleton_class|superclass|ancestors|subclasses|const_get|constants|Module\.new|Class\.new)\b|\.(?:class|owner)\b/n) || @nodes.of(Prism::SelfNode, Prism::ConstantPathNode, Prism::ConstantReadNode).any? do |n|
        case n
        when Prism::SelfNode then (c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)) && ks.include?(c.name) && class_self?(n)
        when Prism::ConstantPathNode then ks.include?(n.name) && !named_only?(n)
        when Prism::ConstantReadNode then ks.include?(n.name) && !named_only?(n)
        end
      end
    end

    # クラスの本体かクラスのメソッドの self を、`self.f(…)` のほかの形で使うか
    def class_self?(n)
      up = @parent[n]
      d = enclosing(n, Prism::DefNode)
      return false if up.is_a?(Prism::DefNode) || d && d.receiver.nil?

      !(up.is_a?(Prism::CallNode) && up.receiver.equal?(n)) || RETURNS_SELF.include?(up.name)
    end

    RETURNS_SELF = %i[itself then yield_self tap dup clone freeze send __send__ public_send method instance_eval instance_exec class_eval class_exec].freeze

    # クラスのメソッドがあるかを聞くもの
    LISTS = %i[respond_to? methods public_methods singleton_methods public_send singleton_method].freeze

    # クラスの値からも呼べる、このファイルのインスタンスメソッド。その中の self はクラスになりうる
    def general_names
      @general_names ||= @nodes.grep(Prism::DefNode).select { |d| d.receiver.nil? && ((c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)).nil? || c.is_a?(Prism::ModuleNode) || %i[Object BasicObject Module Class].include?(c.name)) }.map(&:name)
    end

    def named_only?(n)
      up = @parent[n]
      return true if [Prism::ClassNode, Prism::ModuleNode, Prism::RescueNode, Prism::ConstantPathNode].any? { up.is_a?(_1) }
      return up.receiver.equal?(n) && !RETURNS_SELF.include?(up.name) && !LISTS.include?(up.name) && !general_names.include?(up.name) if up.is_a?(Prism::CallNode)

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && %i[is_a? kind_of? instance_of?].include?(c.name)
    end

    # クラスかもしれない値への、足した名前の呼び出し n。足したクラスかを見て呼び分ける
    def choose(n)
      return unless class_values?

      ms = @methods.select { _1.name == n.name }
      # 下のクラスの値にも、足したメソッドが届く
      raise GiveUp if ms.any? { |m| below?(m.klass) } || heredocs_in?(n) || n.safe_navigation? || n.message_loc.nil? || n.attribute_write? || method_at(n)

      t = temp
      @edits[n] = lambda do
        rest = ->(head) { head.b + arguments_text(n) }
        own = ms.map { |m| "#{m.klass} == #{t} ? #{rest.(helper(m))} : ".b }.join
        "(#{t} = #{text(n.receiver)}; ".b + own + (n.name == :[] ? "#{t}[".b + inner_arguments(n) + "]".b : rest.("#{t}.#{n.name}")) + ")".b
      end
    end

    def below?(k)
      CORE_NAMES.any? { |c| Object.const_defined?(c) && (x = Object.const_get(c)).is_a?(Class) && core(k).is_a?(Class) && x < core(k) } || core(k).instance_of?(Module) ||
        @nodes.grep(Prism::ClassNode).any? { |c| c.superclass.is_a?(Prism::ConstantReadNode) && c.superclass.name == k } || code.match?(/\b(?:Class|Struct|Data)\b/n)
    end

    # クラスやモジュールの名前でなく、値を1度入れた定数か
    def stored?(name)
      !CORE_NAMES.include?(name) && @nodes.of(Prism::ClassNode, Prism::ModuleNode).none? { |c| c.constant_path.slice.split("::").last == name.to_s } &&
        @nodes.grep(Prism::ConstantWriteNode).count { |c| c.name == name && @parent[@parent[c]].is_a?(Prism::ProgramNode) } == 1
    end

    # 書いた形から、クラスでないと分かる値
    def plain_value?(r)
      r = r.body.body[0] while r.is_a?(Prism::ParenthesesNode) && r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1
      CorePass::LITERAL.key?(r.class)
    end

    # `C.f` が、足したメソッドに届かないか。C は組み込みのクラスか、このファイルのクラス
    def separate?(name, seen = [])
      return false if seen.include?(name)
      return names.none? { |f| @methods.any? { |m| m.name == f && core(name).singleton_class <= core(m.klass).singleton_class } } if CORE_NAMES.include?(name) && Object.const_defined?(name)

      found = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == name }
      return false if found.empty?

      found.all? do |c|
        up = c.is_a?(Prism::ClassNode) ? c.superclass : nil
        up.nil? ? @methods.none? { |m| %i[Object Kernel BasicObject].include?(m.klass) } : up.is_a?(Prism::ConstantReadNode) && separate?(up.name, seen + [name])
      end
    end

    def method_at(n)
      d = enclosing(n, Prism::DefNode)
      @methods.find { _1.node.equal?(d) } if d
    end

    # `K.f` と書いた呼び出しが呼ぶ、足したメソッド
    def target(n)
      m = method_at(n)
      if m && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) then @table[[m.klass, n.name]]
      elsif n.receiver.is_a?(Prism::ConstantReadNode) then @table[[n.receiver.name, n.name]]
      end
    end

    def helper(m) = "#{PREFIX}#{m.klass}_c_#{SourceRewrite.plain_name(m.name)}"

    def body(m)
      k = core(m.klass)
      descendants(m.node).drop(1).each do |x|
        next if x.equal?(m.node.receiver)

        case x
        when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::AliasMethodNode, Prism::UndefNode then raise GiveUp
        when Prism::SelfNode then @edits[x] = -> { m.klass.to_s }
        when Prism::ConstantReadNode
          raise GiveUp if core_constant?(x.name)
          @edits[x] = -> { "#{m.klass}::#{x.name}" } if !k.equal?(Object) && k.const_defined?(x.name, false)
        when Prism::CallNode
          next blank(m, x) if x.name == :allocate && (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)) && @table[[m.klass, :allocate]].nil?

          bare_call(m, x) if x.receiver.nil? && @table[[m.klass, x.name]].nil?
        else raise GiveUp if x.class.name.match?(/InstanceVariable|ClassVariable/)
        end
      end
      d = m.node
      @edits[d] = -> { "end; def #{helper(m)}#{render(d.name_loc.end_offset, d.location.end_offset, [d.parameters, d.body].compact)}; #{m.open.is_a?(Prism::ClassNode) ? "class" : "module"} #{m.klass}" }
    end

    # クラスのメソッドの中の `allocate`
    def blank(m, x)
      raise GiveUp if !BLANKS.key?(m.klass) || x.arguments || x.block || x.safe_navigation?

      @edits[x] = -> { BLANKS[m.klass] }
    end

    # クラスのメソッドの中の、レシーバのない呼び出し
    def bare_call(m, x)
      k = core(m.klass)
      if k.respond_to?(x.name)
        raise GiveUp if heredocs_in?(x)
        @edits[x] = -> { "#{m.klass}.#{inner(x)}" }
      elsif !Object.private_method_defined?(x.name)
        raise GiveUp unless @nodes.grep(Prism::DefNode).any? { |d| d.name == x.name && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? }
      end
    end

    def call(n)
      m = target(n) or return
      raise GiveUp if heredocs_in?(n) || n.safe_navigation? || n.message_loc.nil?

      @edits[n] = -> { helper(m).b + arguments_text(n) }
    end

    # 呼び出し n の引数とブロックの、括弧の付いた文面
    def arguments_text(n)
      return "(".b + inner_arguments(n) + ")".b if n.name == :[] && n.opening_loc&.slice == "["
      # `K =~ x`
      return "(".b + render(n.message_loc.end_offset, n.location.end_offset, [n.arguments]) + ")".b if n.call_operator_loc.nil? && n.receiver && n.opening_loc.nil? && n.arguments

      "#{"()" if n.opening_loc.nil? && n.arguments.nil?}".b + render(n.message_loc.end_offset, n.location.end_offset, [n.arguments, n.block].compact)
    end

    def inner_arguments(n)
      raise GiveUp unless n.block.nil? && n.opening_loc&.slice == "["

      render(n.opening_loc.end_offset, n.closing_loc.start_offset, [n.arguments].compact)
    end
  end

  # 組み込みのクラスの関数を置き換える `class Array; def self.new(*a) = …; end`。ほかの段が `Array.new` などを読む前に、別の名前の関数にする
  class CoreMakerPass < CoreSingletonPass
    private

    def plan
      super if @nodes.grep(Prism::DefNode).any? do |d|
        c = @parent[@parent[d]]
        d.receiver.is_a?(Prism::SelfNode) && core_open?(c) && (native?(c.name, d.name) || descendants(d).any? { |x| x.is_a?(Prism::CallNode) && x.name == :allocate })
      end
    end

    def helper(m) = "#{PREFIX}#{m.klass}_o_#{SourceRewrite.plain_name(m.name)}"
  end
end
