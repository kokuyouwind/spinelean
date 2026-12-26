# frozen_string_literal: true

require_relative "source_rewrite"

module SourceRewrite
  # 別々に作ったとわかる Proc どうしの `equal?`（docs/decisions/2026-12-25-self-redefine.md）。
  #
  #   d = pr.dup; d.equal?(pr)        d = pr.dup; (d.nil? && pr.nil?)
  #
  # `pr.dup` は、CRuby では別のオブジェクトで、呼ぶと pr と同じに動き、pr と == になる。CopyPass は、同じオブジェクトかを尋ねない
  # ファイルでだけ、`pr.dup` を pr そのものにする。ここで、答えが文面から決まる `equal?` を先になくす。
  # nil? は、代入の前に読んだときのため。作った所が同じなら、くり返しの外で代入したときだけ true にする。
  class ProcSamePass < Pass
    COPIES = %i[dup clone].freeze
    CORE = (COPIES + %i[equal? nil? proc lambda new]).freeze

    private

    def plan
      asks = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :equal? }
      return if asks.empty? || @nodes.any? { |n| n.is_a?(Prism::DefNode) && CORE.include?(n.name) } || code.match?(/\b(?:eval|binding|local_variable_set|class Proc|refine|define_method|alias\w*)\b/n)

      asks.each do |n|
        next unless n.receiver && !n.safe_navigation? && n.block.nil? && n.arguments&.arguments&.size == 1

        a = n.receiver
        b = n.arguments.arguments[0]
        next unless (x = origin(a)) && (y = origin(b))

        if !x.equal?(y) then @edits[n] = -> { "((#{inner(a)}).nil? && (#{inner(b)}).nil?)" }
        elsif straight?(a) && straight?(b) then @edits[n] = -> { "true" }
        end
      end
    end

    # 式の値の Proc を作る所。1度だけ代入したローカル変数は、代入の右辺を見る
    def origin(e, depth = 0)
      return nil if depth > 8
      return origin(e.body.body[0], depth) if e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1

      case e
      when Prism::LambdaNode then e
      when Prism::LocalVariableReadNode then (w = only_write(e.name)) && origin(w.value, depth + 1)
      when Prism::CallNode
        return e if e.block.is_a?(Prism::BlockNode) && e.arguments.nil? && ((%i[proc lambda].include?(e.name) && e.receiver.nil?) || (e.name == :new && e.receiver.is_a?(Prism::ConstantReadNode) && e.receiver.name == :Proc))

        e if COPIES.include?(e.name) && e.receiver && !e.safe_navigation? && e.arguments.nil? && e.block.nil? && origin(e.receiver, depth + 1)
      end
    end

    # 1つの実行の中で1度だけ動く代入だけをたどって、作った所に着くか（くり返しの中では、同じ所で作った別の Proc かもしれない）
    def straight?(e)
      e = e.body.body[0] while e.is_a?(Prism::ParenthesesNode)
      return true unless e.is_a?(Prism::LocalVariableReadNode)

      w = only_write(e.name)
      up = @parent[@parent[w]]
      (up.is_a?(Prism::ProgramNode) || up.is_a?(Prism::DefNode)) && straight?(w.value)
    end

    # この名前のローカル変数に入れる、ただ1つの代入。同じ名前の引数や多重代入があれば nil
    def only_write(name)
      ws = @nodes.select { |n| n.respond_to?(:name) && n.name == name && n.class.name.match?(/\APrism::(?:LocalVariable\w*(?:Write|Target)|\w*Parameter|BlockLocalVariable)Node\z/) }
      ws[0] if ws.size == 1 && ws[0].is_a?(Prism::LocalVariableWriteNode)
    end
  end
end
