# frozen_string_literal: true

require_relative "source_rewrite_error_fields"
require_relative "source_rewrite_method_table"

module SourceRewrite
  # each のないクラスに include した Enumerable と、<=> のないクラスに include した Comparable
  # （docs/decisions/2026-12-27-class-bodies.md）。each を呼ぶと起きる NoMethodError と、Object の <=> を、その場に書く。
  #
  #   class C; include Enumerable; end    class C; include Enumerable; def each = raise(NoMethodError, "undefined method 'each' for an instance of #{self.class}"); end
  #   class C; include Comparable; end    class C; include Comparable; def <=>(o) = self.equal?(o) ? 0 : nil; end
  #
  # `respond_to?(:each)` などの答えが変わるので、LacksPass と RespondPass が読んだ後に置く。
  class MixinDefaultPass < Pass
    include MethodTable

    BASES = { Enumerable: :each, Comparable: :<=> }.freeze
    # 引数が each を持つかを聞いてから、別の例外を起こすもの
    ASKS = %i[zip].freeze
    # 意味論の Set の演算は、引数の each を呼ばない
    SETS = /\bSet\b|\bto_set\b/n

    private

    def plan
      return if shown? || code.match?(/\bmethod_added\b/n) || @nodes.grep(Prism::DefNode).any? { |d| d.name == :raise } || error_parts_read?(added: false) || code.match?(/\b(?:class_eval|module_eval|send|__send__|public_send)\b/n) || @nodes.grep(Prism::CallNode).any? { |n| n.name == :respond_to? && enclosing(n, Prism::DefNode)&.name != :"#{PREFIX}responds_by_table" }

      @done = {}
      mixes = @nodes.grep(Prism::CallNode).select { |n| n.name == :include && n.receiver.nil? && arguments(n).any? { |a| BASES.key?(a.slice.to_sym) } }
      mixes.each do |n|
        one(n)
      rescue GiveUp
        next
      end
    end

    def one(n)
      c = @parent[@parent[n]]
      return unless c.is_a?(Prism::ClassNode) && top?(c) && spaces[c.name] && n.block.nil? && !heredocs_in?(n)

      above = [c.name, *ups(c.name)].uniq
      names = arguments(n).filter_map { |a| BASES[a.slice.to_sym] }.reject { |m| @done[[c.name, m]] || above.any? { |k| defines?(k, m) } }
      return if names.empty?
      raise GiveUp if %i[Object Kernel BasicObject].any? { |k| spaces[k] && names.any? { |m| defines?(k, m) } }

      added = names.map { |m| m == :each ? each_text(n) : order_text(c.name) }
      names.each { |m| @done[[c.name, m]] = true }
      @edits[n] = -> { "#{inner(n)}; #{added.join("; ")}" }
    end

    # モジュール・クラス k の本体が、メソッド m を持ちうるか
    def defines?(k, m)
      return Object.const_get(k).then { |x| x.is_a?(Module) && x != Comparable && x != Enumerable && x.method_defined?(m) && x.instance_method(m).owner != Kernel } if spaces[k].nil?

      spaces[k].any? { |c| descendants(c).any? { |x| made?(x, m) } }
    end

    def made?(x, m)
      case x
      when Prism::DefNode then x.name == m
      when Prism::AliasMethodNode then x.new_name.slice.delete_prefix(":") == m.to_s
      when Prism::UndefNode then true
      when Prism::CallNode then %i[alias_method attr_reader attr_accessor undef_method remove_method].include?(x.name) && names_of(arguments(x)).then { |ns| ns.nil? || ns.include?(m) }
      end
    end

    def each_text(n)
      raise GiveUp if code.match?(SETS) || @nodes.grep(Prism::CallNode).any? { |x| ASKS.include?(x.name) && arguments(x).any? { |a| !plain?(a) } }

      # ErrorFieldsPass が使う、例外の受け手・名前・引数の控え
      note = ErrorFieldsPass::CALL
      "def each; #{"#{note} = [self, \"hcae\", []]; " if @src.include?(note)}raise(NoMethodError, \"undefined method 'each' for an instance of \#{#{shown("self.class")}}\"); end"
    end

    # Enumerable のオブジェクトでないと、文面からわかる引数
    def plain?(a)
      a = a.body.body[0] while a.is_a?(Prism::ParenthesesNode) && a.body.is_a?(Prism::StatementsNode) && a.body.body.size == 1
      a = a.value while a.is_a?(Prism::LocalVariableWriteNode)
      if a.is_a?(Prism::LocalVariableReadNode)
        ways = @nodes.select { |x| x.respond_to?(:name) && x.name == a.name && x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node|ParameterNode/) }
        return ways.any? && ways.all? { |x| x.is_a?(Prism::LocalVariableWriteNode) && !x.value.is_a?(Prism::LocalVariableReadNode) && plain?(x.value) }
      end
      a.is_a?(Prism::ArrayNode) || a.is_a?(Prism::RangeNode) || a.is_a?(Prism::HashNode)
    end

    # Object の <=> は、同じオブジェクトか、`==` が真のときに 0
    def order_text(name)
      eqs = @nodes.grep(Prism::DefNode).select { |d| d.name == :== && d.receiver.nil? }
      raise GiveUp if @nodes.of(Prism::AliasMethodNode, Prism::CallNode).any? { |x| (x.is_a?(Prism::AliasMethodNode) || x.name == :alias_method) && made?(x, :==) }

      family = @nodes.grep(Prism::ClassNode).map(&:name).uniq.select { |k| k == name || spaces[k] && ups(k).include?(name) } + ups(name)
      own = eqs.select { |d| (h = enclosing(d, Prism::ClassNode, Prism::ModuleNode)).nil? || family.include?(h.name) }
      return "def <=>(o) = self.equal?(o) ? 0 : nil" if own.empty?
      raise GiveUp unless own.all? { |d| enclosing(d, Prism::ClassNode)&.name == name && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } }

      "def <=>(o) = self.equal?(o) || self == o ? 0 : nil"
    end
  end
end
