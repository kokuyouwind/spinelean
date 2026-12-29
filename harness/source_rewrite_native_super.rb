# frozen_string_literal: true

module SourceRewrite
  # 暗黙に呼ばれるメソッドを意味論で動かす読み方（harness/ast_implicit.rb。docs/decisions/2026-12-29-implicit-names.md）で、`method_missing`・
  # `respond_to_missing?` の中の `super` を、BasicObject・Object のものの動きに書き換える。
  #
  #   def method_missing(n, *a) = n == :x ? 1 : super        →  … : self.__sr_im_absent(n)     # NoMethodError
  #   def respond_to_missing?(n, p = false) = n == :x || super  →  … || false
  #
  # 上のクラスか include したモジュールが同じ名前のメソッドを持つ `super` は、ほかの `super` と同じに読むので、そのままにする。
  class NativeSuperPass < Pass
    ABSENT = "#{PREFIX}im_absent"
    NAMES = %i[method_missing respond_to_missing?].freeze

    private

    def plan
      @nodes.of(Prism::SuperNode, Prism::ForwardingSuperNode).each do |n|
        d = enclosing(n, Prism::DefNode)
        next if d.nil? || !NAMES.include?(d.name) || d.receiver
        next if inherited?(d)
        raise GiveUp unless enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).equal?(d)

        next @edits[n] = -> { "false" } if d.name == :respond_to_missing? && plain?(n)
        raise GiveUp unless d.name == :method_missing && plain?(n)

        name = n.is_a?(Prism::SuperNode) ? n.arguments&.arguments&.first : d.parameters&.requireds&.first
        raise GiveUp if name.nil? || name.is_a?(Prism::SplatNode) || !(name.respond_to?(:name) || name.is_a?(Prism::SymbolNode))

        @edits[n] = -> { "self.#{ABSENT}(#{name.is_a?(Prism::SymbolNode) ? name.slice : name.name})" }
      end
    rescue GiveUp
      @edits.clear
    end

    # 引数の式が、評価しても何も起こさないか
    def plain?(n)
      return n.block.nil? if n.is_a?(Prism::ForwardingSuperNode)

      (n.arguments&.arguments || []).all? do |a|
        a = a.expression if a.is_a?(Prism::SplatNode)
        a.nil? || [Prism::LocalVariableReadNode, Prism::SymbolNode, Prism::TrueNode, Prism::FalseNode, Prism::NilNode].any? { _1 === a }
      end && (n.block.nil? || n.block.is_a?(Prism::BlockArgumentNode) && (n.block.expression.nil? || n.block.expression.is_a?(Prism::LocalVariableReadNode)))
    end

    # この def より上に、同じ名前の def がありうるか。1つのクラスにしか書いていないか、上に何も足さないクラスなら、ない
    def inherited?(d)
      home = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
      return false if @nodes.grep(Prism::DefNode).none? { |o| o.name == d.name && !enclosing(o, Prism::ClassNode, Prism::ModuleNode).equal?(home) }

      !home.is_a?(Prism::ClassNode) || !home.constant_path.is_a?(Prism::ConstantReadNode) || enclosing(home, Prism::ClassNode, Prism::ModuleNode) ||
        code.match?(/\b(?:include|prepend|extend|refine|define_method|alias_method|instance_eval|class_eval|Class\.new|Module\.new)\b/n) ||
        @nodes.grep(Prism::ClassNode).any? { |c| c.name == home.name && (!c.equal?(home) || c.superclass) } || %i[Object Kernel BasicObject].any? { |k| code.match?(/\b(?:class|module)\s+#{k}\b/n) } ||
        @nodes.grep(Prism::DefNode).any? { |o| o.name == d.name && enclosing(o, Prism::ClassNode, Prism::ModuleNode).nil? }
    end
  end
end
