# frozen_string_literal: true

module SourceRewrite
  # 組み込みのクラスのオブジェクトが self のまま、トップレベルの関数が呼ばれるファイルを見つける
  # （docs/decisions/2026-12-25-hidden-mistakes.md）。
  #
  #   def last(x) = 5
  #   def t = last(1)
  #   class Array; def f = t; end
  #   [7].f                          # t の中の self は [7] なので、Array#last が呼ばれて [7]
  #
  # 書き換えはどの関数も文面の名前で読むので、上の `last(1)` を 5 にしてしまう。このようなファイルは書き換えない。
  class HiddenSelf < Pass
    EVERY = %w[Object Kernel BasicObject Enumerable Comparable].freeze
    PLAIN = [Object, Kernel, BasicObject].freeze
    VALUES = [Array, Hash, String, Symbol, Integer, Float, Rational, Complex, Range, Proc, Method, Exception, Struct, Set, Time, Regexp, MatchData, StringIO,
              Enumerator, Module, NilClass].freeze

    def any?
      return false if tops.empty? || (!code.match?(/\binstance_e(?:xec|val)\b/n) && @nodes.of(Prism::ClassNode, Prism::ModuleNode).none? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && classes_of(c).any? })

      tops.any? do |name, d|
        classes = hidden_classes(name)
        classes.any? && descendants(d).any? { |x| x.is_a?(Prism::CallNode) && x.receiver.nil? && classes.any? { |k| own?(k, x.name) } }
      end
    end

    private

    # トップレベルの関数の [名前, 本体]。`define_method(:f) { … }` も関数を作る
    def tops
      @tops ||= top_defs.map { |d| [d.name, d] } + @nodes.grep(Prism::CallNode).filter_map do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :define_method && n.receiver.nil? && n.block && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?

        name = n.arguments&.arguments&.first
        [name.unescaped.to_sym, n.block] if name.is_a?(Prism::SymbolNode) || name.is_a?(Prism::StringNode)
      end
    end

    def own?(k, name) = (k.method_defined?(name) || k.private_method_defined?(name)) && !PLAIN.include?(k.instance_method(name).owner)

    # 関数 name の中の self になりうる組み込みのクラス
    def hidden_classes(name)
      found = []
      called_from?(name) do |x|
        c = enclosing(x, Prism::ClassNode, Prism::ModuleNode)
        found |= c ? classes_of(c) : []
        found |= VALUES if evaluated?(x)
        false
      end
      found
    end

    # `x.instance_exec { … }` のブロックの中か
    def evaluated?(x)
      while (x = enclosing(x, Prism::BlockNode))
        return true if @parent[x].is_a?(Prism::CallNode) && %i[instance_exec instance_eval].include?(@parent[x].name)
      end
      false
    end

    # クラスかモジュール c のメソッドの self になりうる組み込みのクラス
    def classes_of(c, seen = [])
      name = c.constant_path.slice.delete_prefix("::")
      return VALUES if EVERY.include?(name)
      return [Object.const_get(name)] if CORE_NAMES.include?(name.to_sym) && Object.const_get(name).is_a?(Module)
      return opened if c.is_a?(Prism::ModuleNode)

      up = c.superclass&.slice&.delete_prefix("::")
      return [] if up.nil? || seen.include?(up)
      return [Object.const_get(up)] if CORE_NAMES.include?(up.to_sym) && Object.const_get(up).is_a?(Class)

      @nodes.grep(Prism::ClassNode).select { |k| k.constant_path.slice == up }.flat_map { |k| classes_of(k, seen + [up]) }.uniq
    end

    # このファイルが開くか、継承する組み込みのクラス。モジュールは、そのどれかに include されうる
    def opened
      @opened ||= @nodes.grep(Prism::ClassNode).flat_map { |k| classes_of(k) }.uniq
    end
  end
end
