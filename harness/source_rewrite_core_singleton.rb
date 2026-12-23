# frozen_string_literal: true

module SourceRewrite
  # 組み込みのクラスに足したクラスのメソッドを、トップレベルのメソッドに書き換える（docs/decisions/2026-12-24-core-class-stages.md）。
  #
  #   class Array                                class Array
  #     def self.wrap(x) = x.nil? ? [] : [x]      end; def __sr_Array_c_wrap(x) = x.nil? ? [] : [x]; class Array
  #   end                                        end
  #   Array.wrap(1)                              __sr_Array_c_wrap(1)
  #
  # クラスを値として受け取った変数からも呼べるので、同じ名前を、クラスの名前を書かずに呼んでいれば書き換えない。
  # def を外した後のクラスは、CorePass か harness/ast.rb が読む。
  class CoreSingletonPass < Pass
    include CoreFacts

    # 1つのクラスのメソッド。open は開いたクラスの文
    Method = Struct.new(:klass, :name, :node, :open)

    # Ruby が暗黙に呼ぶか、クラスの値の表示・比較に使う名前
    IMPLICIT = %i[new allocate [] === == != inherited name to_s inspect hash eql? equal? class is_a? kind_of? instance_of? try_convert exception method_missing respond_to?
                  respond_to_missing? const_missing superclass ancestors _load call to_proc open].freeze

    private

    def plan
      @methods = @root.statements.body.select { |n| core_open?(n) }.flat_map { |n| methods_of(n) }
      return if @methods.empty?
      raise GiveUp if code.match?(CorePass::REFLECTION) || @nodes.any? { |n| n.is_a?(Prism::DefNode) && HOOKS.include?(n.name) }

      @table = @methods.to_h { |m| [[m.klass, m.name], m] }
      # 定義し直すと、呼ぶ時によってメソッドが変わる
      raise GiveUp if @table.size != @methods.size

      check_order
      check_names
      @methods.each { |m| body(m) }
      @nodes.each { |n| call(n) if n.is_a?(Prism::CallNode) && !@early.key?(n) }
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
      # private は、クラスを開き直すと元に戻る
      raise GiveUp if heredocs_in?(n) || n.body.body.any? { |d| !d.is_a?(Prism::DefNode) && !d.is_a?(Prism::AliasMethodNode) }

      found.map { |d| Method.new(n.name, d.name, d, n) }
    end

    def core(name) = Object.const_get(name)

    def check_order
      @early = {}.compare_by_identity
      @methods.group_by(&:name).each do |name, ms|
        raise GiveUp if IMPLICIT.include?(name) || !name.match?(/\A[a-z]\w*[?!]?\z/) || ms.any? { |m| native?(m.klass, name) && code.match?(/__sr_(?:library|stdin|env|out_of_model)/n) }

        at = ms.map { top_index(_1.open) }
        raise GiveUp if called_before(at.max).include?(name)

        loud_before(at.max).each do |i|
          direct_nodes(i).each do |n|
            next unless called_names(n).include?(name)
            raise GiveUp if i >= at.min || enclosing(n, Prism::BlockNode, Prism::LambdaNode)

            @early[n] = true
          end
        end
      end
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
          raise GiveUp unless n.receiver.is_a?(Prism::ConstantReadNode) || plain_value?(n.receiver)
          raise GiveUp if n.receiver.is_a?(Prism::ConstantReadNode) && target(n).nil? && !separate?(n.receiver.name)
        when Prism::SymbolNode, Prism::StringNode then raise GiveUp if names.include?(n.unescaped.b.to_sym)
        when Prism::DefinedNode then raise GiveUp if descendants(n).any? { |x| x.is_a?(Prism::CallNode) && names.include?(x.name) }
        else raise GiveUp if called_names(n).any? { names.include?(_1) }
        end
        # 名前が文面にない呼び出し
        raise GiveUp if n.is_a?(Prism::CallNode) && NAMED.include?(n.name) && n.arguments && !%i[inject reduce].include?(n.name) && !n.arguments.arguments[0].respond_to?(:unescaped)
      end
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

      found = @nodes.select { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == name }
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
        when Prism::CallNode then bare_call(m, x) if x.receiver.nil? && @table[[m.klass, x.name]].nil?
        else raise GiveUp if x.class.name.match?(/InstanceVariable|ClassVariable/)
        end
      end
      d = m.node
      @edits[d] = -> { "end; def #{helper(m)}#{render(d.name_loc.end_offset, d.location.end_offset, [d.parameters, d.body].compact)}; #{m.open.is_a?(Prism::ClassNode) ? "class" : "module"} #{m.klass}" }
    end

    # クラスのメソッドの中の、レシーバのない呼び出し
    def bare_call(m, x)
      k = core(m.klass)
      if k.respond_to?(x.name)
        raise GiveUp if heredocs_in?(x)
        @edits[x] = -> { "#{m.klass}.#{inner(x)}" }
      elsif !Object.private_method_defined?(x.name)
        raise GiveUp unless @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == x.name && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? }
      end
    end

    def call(n)
      m = target(n) or return
      raise GiveUp if heredocs_in?(n) || n.safe_navigation? || n.message_loc.nil?

      from = n.message_loc.end_offset
      @edits[n] = -> { "#{helper(m)}#{"()" if n.opening_loc.nil? && n.arguments.nil?}".b + render(from, n.location.end_offset, [n.arguments, n.block].compact) }
    end
  end
end
