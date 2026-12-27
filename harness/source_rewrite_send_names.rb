# frozen_string_literal: true

require_relative "respond_names"

module SourceRewrite
  # 固定した CRuby の組み込みのクラスのどれかが持つ名前
  def self.core_names
    @core_names ||= [*RespondNames::OBJECT, *RespondNames::CLASS, *RespondNames::MODULE, *RespondNames::VALUES.values, *RespondNames::SELVES.values,
                     *RespondNames::MIXED.values, *RespondNames::INNER].flatten.to_h { [_1, true] }.freeze
  end

  # `send(m, …)` の m になりうる名前が、文面に書いたリテラルだけに決まるか（docs/decisions/2026-12-25-range-walk.md）。
  #
  #   msg = Regexp === x ? :match : :equal
  #   send(msg, x)                             名前は match か equal だけ
  module SendNames
    private

    # 式 n の値になりうる名前（String）の並び。nil か false にもなりうるなら nil も入る。決まらなければ :any
    def closed_names(n)
      catch(:any) { values_of(n, []).uniq }
    end

    def values_of(n, seen)
      case n
      when nil, Prism::NilNode, Prism::FalseNode then [nil]
      when Prism::SymbolNode, Prism::StringNode then n.unescaped.valid_encoding? ? [n.unescaped] : throw(:any, :any)
      when Prism::ParenthesesNode then values_of(n.body, seen)
      when Prism::StatementsNode then values_of(n.body.last, seen)
      when Prism::ElseNode then values_of(n.statements, seen)
      when Prism::IfNode then values_of(n.statements, seen) + values_of(n.subsequent, seen)
      when Prism::UnlessNode then values_of(n.statements, seen) + values_of(n.else_clause, seen)
      when Prism::CaseNode, Prism::CaseMatchNode
        # case/in に当てはまるものがなければ、例外になる
        n.conditions.flat_map { |c| values_of(c.statements, seen) } + (n.else_clause.nil? && n.is_a?(Prism::CaseMatchNode) ? [] : values_of(n.else_clause, seen))
      when Prism::BeginNode
        rescues = []
        r = n.rescue_clause
        while r
          rescues.concat(values_of(r.statements, seen))
          r = r.subsequent
        end
        values_of(n.else_clause || n.statements, seen) + rescues
      when Prism::RescueModifierNode then values_of(n.expression, seen) + values_of(n.rescue_expression, seen)
      # 左の値になるのは、それが nil か false のとき
      when Prism::AndNode then [nil] + values_of(n.right, seen)
      when Prism::OrNode then values_of(n.left, seen).compact + values_of(n.right, seen)
      when Prism::LocalVariableWriteNode then values_of(n.value, seen)
      when Prism::LocalVariableReadNode then variable_values(n, seen)
      else throw(:any, :any)
      end
    end

    # 変数に、このメソッドの中で代入する値の全部。まだ代入していなければ nil
    def variable_values(v, seen)
      return [] if seen.include?(v.name)

      around = descendants(enclosing(v, Prism::DefNode) || @root)
      mine = around.select { |x| x.respond_to?(:name) && x.name == v.name && x.class.name.match?(/LocalVariable|Parameter|Capture/) }
      writes, reads = mine.partition { |x| x.is_a?(Prism::LocalVariableWriteNode) }
      throw(:any, :any) unless reads.all?(Prism::LocalVariableReadNode)

      # 文字列は、後から中身を変えられる
      throw(:any, :any) if writes.any? { |w| descendants(w.value).any? { |x| x.is_a?(Prism::StringNode) } } && !reads.all? { |r| only_asked?(r) }
      [nil] + writes.flat_map { |w| values_of(w.value, [*seen, v.name]) }
    end

    # 条件か、送る名前にだけ使っているか
    def only_asked?(r)
      up = @parent[r]
      return up.predicate.equal?(r) if up.is_a?(Prism::IfNode) || up.is_a?(Prism::UnlessNode)

      up.is_a?(Prism::ArgumentsNode) && up.arguments[0].equal?(r) && @parent[up].is_a?(Prism::CallNode) && %i[send __send__ public_send].include?(@parent[up].name)
    end
  end
end
