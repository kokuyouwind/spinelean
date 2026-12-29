# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # クラスの別名を開き直す形と、クラスの名前に `send` で呼ぶ形を、ふつうの書き方にする（docs/decisions/2026-12-27-core-calls.md）。
  #
  #   A = Foo; class A; …; end        A = Foo; class Foo; …; end
  #   A = 1.class; class A; …; end    A = Integer; class Integer; …; end
  #   Row.send(:build, 1)             Row.build(1)
  class ClassNamePass < Pass
    SENDS = %i[send __send__ public_send].freeze
    # どのクラスにもある、public なメソッド
    PUBLIC = %i[new name to_s inspect ancestors superclass instance_methods].freeze

    private

    def plan
      @nodes.grep(Prism::ClassNode).each { |c| header(c) }
      return if method_names.intersect?(SENDS + %i[method_missing])

      declarations
      sends unless code.match?(/\bprivate_class_method\b|\bsingleton_class\b/n) || hidden_singles?
    end

    # `class << self` の中で可視性を変えているか。`send` は可視性を見ないので、VisibilityPass が印を消した後にだけ、ふつうの呼び出しにできる
    def hidden_singles?
      @nodes.grep(Prism::SingletonClassNode).any? { |c| descendants(c).any? { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[private protected].include?(n.name) } }
    end

    # クラスの本体の文 `send(:private_class_method, :f)`
    def declarations
      @nodes.grep(Prism::CallNode).each do |n|
        next unless SENDS.include?(n.name) && n.receiver.nil? && n.block.nil? && @parent[n].is_a?(Prism::StatementsNode) && (c = @parent[@parent[n]]).is_a?(Prism::ClassNode)

        first, *rest = n.arguments&.arguments
        next unless first.is_a?(Prism::SymbolNode) && %w[private_class_method public_class_method].include?(first.unescaped) && rest.all?(Prism::SymbolNode) && !method_names.include?(first.unescaped.to_sym)

        @edits[n] = -> { "#{first.unescaped} #{rest.map(&:slice).join(", ")}" } unless c.superclass.is_a?(Prism::ConstantPathNode)
      end
    end

    def header(c)
      return unless c.constant_path.is_a?(Prism::ConstantReadNode) && c.superclass.nil? && (w = alias_of(c.name, c)) && (k = target(w.value, w))

      @edits[c.constant_path] = -> { k.to_s }
      # `1.class` は、クラスの名前にしておく
      @edits[w.value] = -> { k.to_s } if w.value.is_a?(Prism::CallNode)
    end

    # n より前の、トップレベルで1度だけの代入 `name = …`。name という名前のクラスを、代入より前に作っていれば nil
    def alias_of(name, n)
      ws = writes.select { |w| written_name(w) == name }
      return unless ws.size == 1 && (w = ws[0]).is_a?(Prism::ConstantWriteNode) && @parent[@parent[w]].is_a?(Prism::ProgramNode) && @parent[@parent[n]].is_a?(Prism::ProgramNode)

      w if @nodes.of(Prism::ClassNode, Prism::ModuleNode).none? { |c| c.name == name && (c.location.start_offset < w.location.start_offset || !@parent[@parent[c]].is_a?(Prism::ProgramNode)) }
    end

    def writes = @writes ||= @nodes.select { |n| n.class.name.match?(/::Constant\w*(?:Write|Target)Node\z/) }

    def written_name(w) = w.respond_to?(:target) ? w.target.name : w.name

    # 代入 w の右辺が指すクラスの名前
    def target(v, w)
      case v
      when Prism::ConstantReadNode
        up = alias_of(v.name, w)
        return target(up.value, up) if up

        v.name if writes.none? { |x| written_name(x) == v.name } && class?(v.name, w)
      when Prism::CallNode
        return unless v.name == :class && v.arguments.nil? && v.block.nil? && !v.safe_navigation? && !method_names.include?(:class)

        { Prism::IntegerNode => :Integer, Prism::StringNode => :String, Prism::SymbolNode => :Symbol, Prism::ArrayNode => :Array, Prism::HashNode => :Hash, Prism::FloatNode => :Float }[v.receiver.class].then do |k|
          k if k && @nodes.of(Prism::ClassNode, Prism::ModuleNode).none? { |c| c.name == k && !@parent[@parent[c]].is_a?(Prism::ProgramNode) } && writes.none? { |x| written_name(x) == k }
        end
      end
    end

    def class?(name, w)
      cs = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |c| c.name == name }
      return Object.const_defined?(name) && Object.const_get(name).is_a?(Class) if cs.empty? && CORE_NAMES.include?(name)

      cs.any? && cs.all? { |c| c.is_a?(Prism::ClassNode) && @parent[@parent[c]].is_a?(Prism::ProgramNode) } && cs[0].location.start_offset < w.location.start_offset
    end

    def sends
      @nodes.grep(Prism::CallNode).each do |n|
        next unless SENDS.include?(n.name) && (k = asked(n)) && !n.safe_navigation? && !heredocs_in?(n)

        first, *rest = n.arguments&.arguments
        next unless (first.is_a?(Prism::SymbolNode) || first.is_a?(Prism::StringNode)) && first.unescaped.match?(/\A[a-z_]\w*[?!]?\z/)

        name = first.unescaped.to_sym
        # extend したモジュールの、同じ名前の private なメソッドかもしれない
        next if !PUBLIC.include?(name) && code.match?(/\bextend\b/n)
        next unless PUBLIC.include?(name) ? !method_names.include?(name) || class_functions(k).include?(name) : class_functions(k).include?(name)
        # `f` だけだと、変数と読まれることがある
        next if n.receiver.nil? && rest.empty? && n.block.nil? && name.match?(/\w\z/) && @nodes.of(*BINDERS).any? { _1.name == name }

        block = n.block
        rest << block if block.is_a?(Prism::BlockArgumentNode)
        @edits[n] = -> { "#{"#{n.receiver.slice}." if n.receiver}#{name}(#{rest.map { text(_1) }.join(", ")})#{" #{text(block)}" if block.is_a?(Prism::BlockNode)}" }
      end
    end

    # 呼び出し n の受け手のクラス。受け手を書かないか `self` なら、クラスの関数の中だけ（self は、そのクラスか継承したクラス）
    def asked(n)
      return n.receiver.name if n.receiver.is_a?(Prism::ConstantReadNode)
      return unless n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      d = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
      return unless d.is_a?(Prism::DefNode) && (d.receiver.is_a?(Prism::SelfNode) || d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::SingletonClassNode).then { |c| c.is_a?(Prism::SingletonClassNode) && c.expression.is_a?(Prism::SelfNode) })

      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
      c.name if c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[c]].is_a?(Prism::ProgramNode)
    end

    # k と、文面からわかる上のクラスの関数
    def class_functions(k, seen = [])
      return [] if seen.include?(k)

      ups = @nodes.grep(Prism::ClassNode).filter_map { |c| c.superclass.name if c.name == k && c.superclass.is_a?(Prism::ConstantReadNode) }
      own_functions(k) + ups.flat_map { |u| class_functions(u, [*seen, k]) }
    end

    # クラス・モジュール k の本体の `def self.f` と `define_singleton_method(:f)`
    def own_functions(k)
      (@own_functions ||= {})[k] ||= @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |c| c.name == k && c.body.is_a?(Prism::StatementsNode) }.flat_map do |c|
        c.body.body.filter_map do |s|
          case s
          when Prism::DefNode then s.name if s.receiver.is_a?(Prism::SelfNode)
          when Prism::SingletonClassNode then next s.expression.is_a?(Prism::SelfNode) && s.body.is_a?(Prism::StatementsNode) ? s.body.body.filter_map { |d| d.name if d.is_a?(Prism::DefNode) && d.receiver.nil? } : nil
          when Prism::CallNode then s.arguments&.arguments&.first.then { |a| a.unescaped.to_sym if a.is_a?(Prism::SymbolNode) } if s.name == :define_singleton_method && s.receiver.nil?
          end
        end.flatten
      end
    end
  end
end
