# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_lazy"

module SourceRewrite
  # `o.instance_variables`。クラスごとに、値を入れてある変数の名前を並べるメソッドを足す（docs/decisions/2026-12-25-small-forms.md）。
  #
  #   class C; def initialize; @a = 1; @b = 2; end; end
  #   →  def __sr_ivars(ordered) = [defined?(@a) ? :@a : nil, defined?(@b) ? :@b : nil].compact
  #
  # 並びは値を入れた順なので、文面から順がわかるところ（initialize が必ず順に入れるもの）を先に置く。
  # ほかの変数は、2つ以上に値が入っていたら順を決めず、意味論の対象外にする。
  class IvarListPass < Pass
    include Prelude
    include DefinedNames

    # 順によらない使い方
    UNORDERED = %i[sort size length count empty? include? any? to_set].freeze
    CHANGES = /\b(?:remove_instance_variable|class_eval|class_exec|module_eval|BasicObject|refine|instance_variable_names|method_added|prepend)\b/n
    BRANCHES = [Prism::IfNode, Prism::UnlessNode, Prism::CaseNode, Prism::CaseMatchNode, Prism::BeginNode, Prism::RescueModifierNode, Prism::AndNode, Prism::OrNode].freeze
    WRITES = [Prism::InstanceVariableWriteNode, Prism::InstanceVariableTargetNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableOperatorWriteNode].freeze
    # 組み込みの値。このファイルで変数を足していなければ、変数を持たない
    PLAIN = %w[Integer Float String Symbol Array Hash Range TrueClass FalseClass].freeze

    private

    def plan
      calls = @nodes.select { |n| list?(n) }
      return if calls.empty? || helpers_redefined? || code.match?(CHANGES) || defined_names.include?(:instance_variables)

      @classes = @nodes.grep(Prism::ClassNode).select { |c| plain_class?(c) }
      return if @classes.empty? || @classes.map(&:name).uniq.size != @classes.size

      calls.select! { |n| own?(n) || (n.receiver && !n.receiver.is_a?(Prism::SelfNode) && ![Prism::ConstantReadNode, Prism::ConstantPathNode].any? { |k| n.receiver.is_a?(k) }) }
      return if calls.empty?

      calls.each { |n| @edits[n] = -> { own?(n) ? "self.#{PREFIX}ivars(#{ordered?(n)})" : "#{PREFIX}ivars_of(#{text(n.receiver)}, #{ordered?(n)})" } }
      @classes.each { |c| add(c) }
      set = @nodes.any? { |n| n.is_a?(Prism::CallNode) && n.name == :instance_variable_set && !n.receiver.nil? }
      prepend_definitions do
        "def #{PREFIX}ivars_of(o, ordered); return o.#{PREFIX}ivars(ordered) if o.respond_to?(:#{PREFIX}ivars); " \
          "#{"return [] if o.nil? || #{PLAIN.map { "o.is_a?(#{_1})" }.join(" || ")}; " unless set}#{PREFIX}out_of_model(\"instance_variables of this value\"); end; "
      end
    end

    def list?(n) = n.is_a?(Prism::CallNode) && n.name == :instance_variables && n.arguments.nil? && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n)

    def plain_class?(c)
      return false unless c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && @parent[@parent[c]].is_a?(Prism::ProgramNode)

      c.superclass.nil? || c.superclass.slice == "Object" || (c.superclass.is_a?(Prism::ConstantReadNode) && @nodes.any? { |k| k.is_a?(Prism::ClassNode) && k.name == c.superclass.name && plain_class?(k) })
    end

    # self が、足したメソッドを持つクラスのオブジェクトか
    def own?(n)
      return false unless n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode)
      d = enclosing(d, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode) if d.is_a?(Prism::BlockNode) && !code.match?(/\binstance_(?:eval|exec)\b/n)
      d.is_a?(Prism::DefNode) && d.receiver.nil? && @classes.include?(@parent[@parent[d]])
    end

    def ordered?(n)
      up = @parent[n]
      !(up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && UNORDERED.include?(up.name) && up.block.nil?)
    end

    # このファイルに書いてあるインスタンス変数の名前
    def names
      @names ||= @nodes.filter_map { |n|
        case n
        when Prism::InstanceVariableReadNode, *WRITES then n.name
        when Prism::SymbolNode, Prism::StringNode
          s = n.unescaped
          next unless s.valid_encoding?

          s.match?(ReflectionPass::IVAR) ? s.to_sym : (accessor?(n) && s.match?(/\A[A-Za-z_]\w*\z/) ? :"@#{s}" : nil)
        end
      }.reject { _1.start_with?("@#{PREFIX}") }.uniq
    end

    def accessor?(n)
      up = @parent[@parent[n]]
      up.is_a?(Prism::CallNode) && %i[attr_writer attr_accessor].include?(up.name)
    end

    def add(c)
      first = allocated? ? [] : sequence(c)[0]
      rest = names - first
      at = (c.superclass || c.constant_path).location.end_offset
      ask = ->(v) { "defined?(#{v}) ? :#{v} : nil" }
      body = "[#{first.map(&ask).join(", ")}].compact"
      if rest.any?
        body = "xs = [#{rest.map(&ask).join(", ")}].compact; #{PREFIX}out_of_model(\"the order of instance_variables\") if ordered && xs.size > 1; #{body} + xs"
      end
      @edits[c] = -> { render(c.location.start_offset, at, c.compact_child_nodes) + "; def #{PREFIX}ivars(ordered); #{body}; end;".b + render(at, c.location.end_offset, c.compact_child_nodes) }
    end

    # initialize を通らずにオブジェクトを作りうるか
    def allocated? = code.match?(/\b(?:allocate|Marshal)\b/n)

    # c の initialize が値を入れる順の、わかるところまでと、最後までわかったか
    def sequence(c)
      d = @nodes.reverse.find { |n| n.is_a?(Prism::DefNode) && n.name == :initialize && n.receiver.nil? && @parent[@parent[n]].equal?(c) }
      return [[], false] if descendants(c).any? { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :include } && @nodes.any? { |n| n.is_a?(Prism::DefNode) && n.name == :initialize && enclosing(n, Prism::ModuleNode) }
      return above(c) if d.nil?

      out = []
      done = d.body.nil? || walk(d.body, out, c, false)
      [out.uniq, done]
    end

    def above(c)
      up = c.superclass && @classes.find { _1.name == c.superclass.slice.to_sym }
      up ? sequence(up) : [[], true]
    end

    # 評価する順に n をたどる。順がわからなくなったら false
    def walk(n, out, c, maybe)
      case n
      when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode then return true
      when Prism::ReturnNode, Prism::RedoNode, Prism::RetryNode then return false
      when Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode
        # 何度も、または後で動く
        return descendants(n).all? { |x| WRITES.none? { x.is_a?(_1) } && !x.is_a?(Prism::SuperNode) && !x.is_a?(Prism::ForwardingSuperNode) && !(x.is_a?(Prism::CallNode) && unknown_call?(x)) }
      when Prism::SuperNode, Prism::ForwardingSuperNode
        return false if maybe || !n.compact_child_nodes.all? { walk(_1, out, c, maybe) }

        more, done = above(c)
        out.concat(more)
        return done
      when Prism::MultiWriteNode
        return walk(n.value, out, c, maybe) && [*n.lefts, *n.rest, *n.rights].all? { walk(_1, out, c, maybe) }
      when Prism::CallNode
        return false if unknown_call?(n)
      when Prism::YieldNode then return false if n.arguments&.arguments&.any? { |a| descendants(a).any?(Prism::SelfNode) }
      end
      maybe ||= BRANCHES.any? { n.is_a?(_1) }
      return false unless n.compact_child_nodes.all? { walk(_1, out, c, maybe) }
      return true unless WRITES.any? { n.is_a?(_1) }
      return true if out.include?(n.name)
      return false if maybe && writes(n.name) > 1

      out << n.name
      true
    end

    # self に値を入れうる、中身を見ていない呼び出しか
    def unknown_call?(n)
      return true if n.arguments&.arguments&.any? { |a| descendants(a).any?(Prism::SelfNode) } || %i[instance_eval instance_exec instance_variable_set binding eval].include?(n.name)
      return false unless n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      n.receiver || @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == n.name } || %i[send __send__ public_send method].include?(n.name) || n.name.end_with?("=")
    end

    # 名前 v の変数に値を入れうるところの数
    def writes(v)
      @nodes.count { |n| (WRITES.any? { n.is_a?(_1) } && n.name == v) || ((n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && (n.unescaped == v.to_s || (accessor?(n) && "@#{n.unescaped}" == v.to_s))) }
    end
  end
end
