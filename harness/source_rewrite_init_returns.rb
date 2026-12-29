# frozen_string_literal: true

require_relative "source_rewrite_namespaces"

module SourceRewrite
  # 途中で終わる initialize の `return`（docs/decisions/2026-12-29-short-forms.md）
  #
  #   def initialize(x); @x = x; return if x; @y = 1; end
  #   def initialize(x); while true; @x = x; break if x; @y = 1; break; end; end
  #
  # ブロックやループの中の return は、`break` では先へ抜けないので、本体を `lambda { … }.call` で包む。
  class InitReturnPass < Pass
    LOOPS = [Prism::WhileNode, Prism::UntilNode, Prism::ForNode, Prism::BlockNode].freeze

    private

    def plan
      found = @nodes.grep(Prism::ReturnNode).group_by { |n| target(n) }.select { |d, _| d.is_a?(Prism::DefNode) && d.name == :initialize }
      return if found.empty? || value_used?

      found.each { |d, returns| wrap(d, returns) }
    end

    # return が終わらせる def か lambda
    def target(n) = enclosing(n, Prism::DefNode, Prism::LambdaNode)

    # initialize の値を読む形があるか。包むと値が変わる
    def value_used?
      @nodes.any? do |n|
        case n
        when Prism::SuperNode, Prism::ForwardingSuperNode then target(n).then { |d| d.is_a?(Prism::DefNode) && d.name == :initialize } && !plain?(n)
        when Prism::CallNode then n.name == :initialize || %i[instance_method method].include?(n.name)
        when Prism::SymbolNode then n.unescaped == "initialize"
        end
      end
    end

    # 値を使わない文か
    def plain?(n) = @parent[n].is_a?(Prism::StatementsNode) && (!@parent[n].body.last.equal?(n) || @parent[@parent[n]].is_a?(Prism::DefNode))

    def wrap(d, returns)
      nested = returns.any? { |r| LOOPS.include?(enclosing(r, Prism::DefNode, *LOOPS).class) }
      return if heredocs_in?(d) || nested && descendants(d.body).any? { |x| [Prism::SuperNode, Prism::ForwardingSuperNode, Prism::YieldNode].include?(x.class) || x.is_a?(Prism::CallNode) && %i[lambda proc binding block_given?].include?(x.name) }

      unless nested
        returns.each do |r|
          v = r.arguments
          @edits[r] = -> { v ? "(#{v.arguments.size > 1 ? "[#{text(v)}]" : text(v)}; break)" : "break" }
        end
      end
      reword_body(d, d.body) do |t|
        nested ? "lambda { #{t} }.call" : "while true; #{t}; break; end".then { |w| d.end_keyword_loc ? w : "(#{w})" }
      end
    end
  end
end
