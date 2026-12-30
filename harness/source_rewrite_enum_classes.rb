# frozen_string_literal: true

require_relative "source_rewrite_generators"

module SourceRewrite
  # `Enumerator::Chain.new(*es)`・`Enumerator::Product.new(*es)`・`Enumerator.product(*es)`（docs/decisions/2026-12-29-blockless-enumerable.md）。
  #
  #   Enumerator::Chain.new(a, *es)          → __sr_new_chain([a, *es])
  #   Enumerator.product(a, b) { |x| … }     → __sr_run_product([a, b]) { |x| … }
  #   Enumerator.product(a, **kw)            → __sr_new_products([a], { **kw })
  #
  # ブロックなしの `loop` は、終わらない `each` を持つクラスのオブジェクトの Enumerator にする。
  #
  # `__sr_new_chain(es)` と `__sr_new_product(es)` は、意味論の Enumerator::Chain・Enumerator::Product の new（harness/ast.rb が読む）。
  class EnumClassPass < GeneratorPass
    private

    def plan
      return if reopened?

      loops
      calls = @nodes.grep(Prism::CallNode).to_h { |n| [n, kind(n)] }.compact
      calls.each { |n, k| rewrite(n, k) }
      if calls.any? { |n, k| k == "product" && n.block && @edits.key?(n) }
        prepend_definitions { "def #{PREFIX}run_product(e, &b); return e if b.nil?; e.each(&b); nil; end; " }
      end
      return if @keywords.nil?

      prepend_definitions do
        "def #{PREFIX}new_products(es, kw); raise ArgumentError, \"unknown keyword\" + (kw.size > 1 ? \"s\" : \"\") + \": \" + kw.keys.map { |k| k.inspect }.join(\", \") unless kw.empty?; " \
          "#{PREFIX}new_product(es); end; "
      end
    end

    def loops
      ns = @nodes.grep(Prism::CallNode).select { |n| n.name == :loop && n.receiver.nil? && n.block.nil? && n.arguments.nil? }
      # `next_values` は []
      return if ns.empty? || defined_here?(:loop) || code.match?(/\b(?:next_values|peek_values)\b/n)

      ns.each { |n| @edits[n] = -> { "#{CLASS}Loop.new.#{to_enum("each", sized: true)}" } }
      prepend_definitions { "class #{CLASS}Loop; include Enumerable; def each; loop { yield(nil) }; end; def size = 1.0 / 0; end; " }
    end

    def kind(n)
      r = n.receiver
      return if n.safe_navigation?
      return "product" if n.name == :product && r.is_a?(Prism::ConstantReadNode) && r.name == :Enumerator && @nodes.grep(Prism::DefNode).none? { |d| d.name == :product }

      { Chain: "chain", Product: "product" }[r.name] if n.name == :new && r.is_a?(Prism::ConstantPathNode) && r.parent.is_a?(Prism::ConstantReadNode) && r.parent.name == :Enumerator
    end

    def rewrite(n, kind)
      as = arguments(n)
      return if as.any? { |a| a.is_a?(Prism::ForwardingArgumentsNode) || (a.is_a?(Prism::SplatNode) && a.expression.nil?) } || heredocs_in?(n) || (n.block && n.name == :new)

      kw = as.last.is_a?(Prism::KeywordHashNode) && kind == "product" ? as.last : nil
      es = kw ? as[0...-1] : as
      @keywords ||= kw
      @edits[n] = lambda do
        list = "[#{es.map { |a| text(a) }.join(", ")}]"
        made = kw ? "#{PREFIX}new_products(#{list}, { #{text(kw)} })" : "#{PREFIX}new_#{kind}(#{list})"
        next made unless n.block

        "#{PREFIX}run_product(#{n.block.is_a?(Prism::BlockNode) ? "#{made}) #{text(n.block)}" : "#{made}, #{text(n.block)})"}"
      end
    end
  end
end
