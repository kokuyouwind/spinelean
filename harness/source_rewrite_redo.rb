# frozen_string_literal: true

require "prism"

module SourceRewrite
  # `redo`。ブロックか while の本体を、1度だけ回る `while true` に入れ、`redo` をその `next` にする（docs/decisions/2026-12-25-small-forms.md）。
  # while は変数の範囲を作らないので、やり直すときに引数と変数が残るところも同じになる。
  #
  #   xs.each { |x| a; redo if c; b }   xs.each { |x| v = nil; while true; v = (a; next if c; b); break; end; v }
  #
  # 本体の `next e` は `(v = e; break)`、`break e` は印を付けて内側の while を抜けてから、外で `break v` にする。
  class RedoPass < Pass
    LOOPS = [Prism::WhileNode, Prism::UntilNode, Prism::ForNode].freeze

    private

    def plan
      @nodes.grep(Prism::RedoNode).map { |n| [owner(n), n] }.group_by(&:first).each { |l, ns| body(l, ns.map(&:last)) }
    rescue GiveUp
      @edits.clear
    end

    # n が効くブロックか while
    def owner(n)
      up = @parent[n]
      child = n
      until up.nil? || up.is_a?(Prism::BlockNode) || up.is_a?(Prism::LambdaNode) || LOOPS.any? { up.is_a?(_1) }
        raise GiveUp if [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].any? { up.is_a?(_1) }

        child = up
        up = @parent[up]
      end
      raise GiveUp if up.nil? || !child.equal?(body_of(up)) || !child.is_a?(Prism::StatementsNode) && !child.is_a?(Prism::BeginNode)

      up
    end

    def body_of(l) = l.is_a?(Prism::BlockNode) || l.is_a?(Prism::LambdaNode) ? l.body : l.statements

    def body(l, redos)
      b = body_of(l)
      raise GiveUp if heredocs_in?(b)

      loop_ = LOOPS.any? { l.is_a?(_1) }
      value, stop = temp, temp
      jumps = descendants(b).select { |n| (n.is_a?(Prism::NextNode) || n.is_a?(Prism::BreakNode)) && owner_or_nil(n).equal?(l) }
      breaks = jumps.any?(Prism::BreakNode)
      raise GiveUp if l.is_a?(Prism::LambdaNode) && breaks

      redos.each { |n| @edits[n] = -> { "next" } }
      jumps.each do |n|
        @edits[n] = lambda do
          set = "#{value} = #{jump_value(n)}; "
          n.is_a?(Prism::BreakNode) ? "(#{set}#{stop} = true; break)" : "(#{set}break)"
        end
      end
      reword_body(l, b) do |t|
        out = "#{value} = nil; #{"#{stop} = false; " if breaks}while true; #{"#{value} = " unless loop_}(".b + t + "); break; end".b
        out << "; break #{value} if #{stop}".b if breaks
        out << "; #{value}".b unless loop_
        out
      end
    end

    # n の next・break が効くもの。while の条件の中など、本体の外なら書き換えない
    def owner_or_nil(n)
      child = n
      up = @parent[n]
      until up.nil? || up.is_a?(Prism::BlockNode) || up.is_a?(Prism::LambdaNode) || LOOPS.any? { up.is_a?(_1) }
        child = up
        up = @parent[up]
      end
      raise GiveUp if LOOPS.any? { up.is_a?(_1) } && !child.equal?(up.statements)

      up
    end

    def jump_value(n)
      as = n.arguments&.arguments || []
      return "nil" if as.empty?
      return "(#{text(as[0])})" if as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode)

      "[#{as.map { text(_1) }.join(", ")}]"
    end
  end
end
