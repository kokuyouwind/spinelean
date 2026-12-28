# frozen_string_literal: true

require_relative "source_rewrite_self_calls"

module SourceRewrite
  # Proc を呼ぶときに渡すブロックの `break`（docs/decisions/2026-12-29-block-shapes.md）。ブロックは後の段で Proc の値になり、そこからは
  # `break` できないので、`throw` で抜ける。
  #
  #   f.call(1) { |x| break x if x > 2 }    (t = __sr_break_tag; catch(t) { f.call(1) { |x| throw(t, x) if x > 2 } })
  class CallBreakPass < Pass
    include Prelude
    include DefinedNames

    CALLS = %i[call yield ()].freeze

    private

    def plan
      # 呼び出しが終わった後の break は、CRuby では LocalJumpError、throw では UncaughtThrowError
      return if code.match?(/\b(?:LocalJumpError|UncaughtThrowError|JumpError|Exception|StandardError|ArgumentError)\b|\brescue *(?:$|[;=]|=>)|\brescue\b(?! *[A-Z])/n) || (CALLS + %i[catch throw]).intersect?(defined_names)
      return if @nodes.grep(Prism::BlockParameterNode).none? { |b| !in_def?(b) }

      @nodes.grep(Prism::CallNode).each { |n| break_out(n) if CALLS.include?(n.name) && n.receiver && n.block.is_a?(Prism::BlockNode) && !heredocs_in?(n) }
      # 同じ呼び出しが重なっても、いちばん内側でなく自分のところへ抜けるように、毎回違う名前にする
      prepend_definitions { "$#{PREFIX}breaks = 0; def #{PREFIX}break_tag = \"#{PREFIX}break\#{$#{PREFIX}breaks += 1}\".to_sym; " } if @used
    end

    def in_def?(b) = @parent[@parent[b]].is_a?(Prism::DefNode)

    def break_out(n)
      outs = breaks(n.block.body)
      return if outs.empty?

      t = temp
      outs.each { |b| @edits[b] = -> { "throw(#{t}, #{value(b)})" } }
      @used = true
      @edits[n] = -> { "(#{t} = #{PREFIX}break_tag; catch(#{t}) { #{inner(n)} })" }
    end

    def value(b)
      as = b.arguments&.arguments || []
      return "nil" if as.empty?

      as.size == 1 && !as[0].is_a?(Prism::SplatNode) ? text(as[0]) : "[#{text(b.arguments)}]"
    end

    # ブロックそのものを抜ける break
    def breaks(n)
      return [] if n.nil? || [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode].any? { n.is_a?(_1) }
      return [n] if n.is_a?(Prism::BreakNode)

      n.compact_child_nodes.flat_map { breaks(_1) }
    end
  end
end
