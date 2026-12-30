# frozen_string_literal: true

require_relative "source_rewrite_class_variables"

module SourceRewrite
  # クラス自身の `const_missing`。ない定数を読むところを、その呼び出しにする（docs/decisions/2026-12-25-class-statements.md）。
  #
  #   class C; def self.const_missing(n) = n; def f = X; end      class C; def self.__sr_const_missing(n) = n; def f = C.__sr_const_missing(:X); end
  #   C::Y                                                        C.__sr_const_missing(:Y)
  #
  # 定数の名前がファイルのどこかで定義されていれば、どこまで見えるかの判断はしないで、そのまま残す。
  class ConstMissingPass < ClassVariablePass
    MISSING = "#{PREFIX}const_missing"
    # 定数が後から増える・減る・見えなくなるもの、フックを名前で尋ねるもの
    REFUSED = /\b(?:const_set|const_get|const_defined\?|const_source_location|remove_const|private_constant|deprecate_constant|autoload|constants|Class\.new|Module\.new|class_eval|module_eval|class_exec|module_exec|eval|binding|extend|prepend|singleton_class|define_singleton_method|define_method|TracePoint)(?!\w)|:const_missing\b|\brespond_to\?/n

    private

    def plan
      defs = @nodes.grep(Prism::DefNode).select { |n| n.name == :const_missing }
      return if defs.empty? || code.match?(REFUSED) || error_parts_read?

      @written = @nodes.filter_map { |n| n.is_a?(Prism::ConstantPathNode) || n.is_a?(Prism::ConstantReadNode) ? nil : (SPACES.include?(n.class) ? n.constant_path.slice.split("::").last.to_sym : n.name) if n.class.name.match?(/Constant|ClassNode|ModuleNode/) && n.respond_to?(:name) }
      @written += @nodes.grep(Prism::ConstantPathWriteNode).map { _1.target.name }
      defs.each { |d| raise GiveUp unless hook?(d) && early?(d) }
      # `Goods = Shop::Item; class Goods` の本体は、別の名前のクラスを開き直す
      names = @nodes.grep(Prism::ConstantWriteNode).map(&:name)
      raise GiveUp if @nodes.of(*SPACES).any? { names.include?(_1.name) }

      @hooked = defs.map { path(owner(_1)) }.uniq
      defs.each { |d| define(d) }
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::CallNode).each do |n|
        case n
        when Prism::ConstantReadNode then bare(n)
        when Prism::ConstantPathNode then scoped(n)
        when Prism::CallNode then @edits[n.message_loc && n] = -> { inner(n).sub(/\bconst_missing\b/n, MISSING) } if n.name == :const_missing
        end
      end
    end

    # クラスの本体の `def self.const_missing(n)` か、`class << self` の中の `def const_missing(n)`
    def hook?(d)
      ps = d.parameters&.compact_child_nodes || []
      return false unless owner(d) && ps.size == 1 && (ps[0].is_a?(Prism::RequiredParameterNode) || ps[0].is_a?(Prism::RestParameterNode))

      up = @parent[@parent[d]]
      d.receiver.is_a?(Prism::SelfNode) ? SPACES.include?(up.class) : d.receiver.nil? && up.is_a?(Prism::SingletonClassNode) && up.expression.is_a?(Prism::SelfNode)
    end

    # クラスを初めて作る本体にあって、その前の文が、ない定数を読まず、このファイルのメソッドも動かさないか
    def early?(d)
      c = owner(d)
      s = @parent[d].equal?(c.body) ? d : @parent[@parent[d]]
      first = @nodes.find { |n| SPACES.include?(n.class) && path(n) == path(c) }
      return false unless first.equal?(c) && always?(c) && c.body.is_a?(Prism::StatementsNode)

      c.body.body.take_while { !_1.equal?(s) }.all? { |x| x.is_a?(Prism::DefNode) || quiet?(x) && descendants(x).none? { |k| (k.is_a?(Prism::ConstantReadNode) || k.is_a?(Prism::ConstantPathNode)) && missing_name?(k.name) } }
    end

    def define(d)
      name = d.parameters.requireds[0]&.name
      above = hook_above(path(owner(d)))
      descendants(d.body || d).each do |x|
        case x
        when Prism::ForwardingSuperNode, Prism::SuperNode
          raise GiveUp if x.block || x.is_a?(Prism::SuperNode) && x.arguments&.arguments&.size != 1 || name.nil?
          next if above

          @edits[x] = -> { "raise(NameError, \"uninitialized constant \#{self}::\#{#{x.is_a?(Prism::SuperNode) ? text(x.arguments.arguments[0]) : name}}\")" }
        end
      end
      at = d.name_loc
      @edits[d] = -> { @src.byteslice(d.location.start_offset, at.start_offset - d.location.start_offset) + MISSING.b + render(at.end_offset, d.location.end_offset, d.compact_child_nodes) }
    end

    # p の上のクラスの const_missing があるか
    def hook_above(p) = ancestors(p).any? { @hooked.include?(_1) && class?(_1) }

    def class?(p) = @nodes.grep(Prism::ClassNode).any? { |n| path(n) == p }

    def hooked?(p) = @hooked.include?(p) || class?(p) && hook_above(p)

    # 名前だけの定数。探すクラスは、書いた場所を囲むいちばん内側のクラス
    def bare(n)
      up = @parent[n]
      return if missing_name?(n.name) == false || SPACES.include?(up.class) && up.constant_path.equal?(n)
      return unless (c = owner(n))

      # 親を書くところは、クラスの外
      c = owner(c) if c.is_a?(Prism::ClassNode) && c.superclass && descendants(c.superclass).any? { _1.equal?(n) }
      return unless c && hooked?(path(c))

      @edits[n] = -> { "#{path(c).join("::")}.#{MISSING}(:#{n.name})" }
    end

    def scoped(n)
      return if n.parent.nil? || missing_name?(n.name) == false || SPACES.include?(@parent[n].class) && @parent[n].constant_path.equal?(n) || @parent[n].is_a?(Prism::ConstantPathWriteNode)
      return unless n.parent.is_a?(Prism::ConstantReadNode) || n.parent.is_a?(Prism::ConstantPathNode)

      from = n.parent.slice.split("::").map(&:to_sym)
      return unless @nodes.any? { |x| SPACES.include?(x.class) && x.constant_path.slice.split("::").last.to_sym == from.last }

      p = resolve(n.parent, (c = owner(n)) ? path(c) : [])
      return unless hooked?(p)

      @edits[n] = -> { "#{p.join("::")}.#{MISSING}(:#{n.name})" }
    end

    # このファイルにも組み込みにもない名前か
    def missing_name?(name) = !@written.include?(name) && !CORE_NAMES.include?(name) && !Object.const_defined?(name)
  end
end
