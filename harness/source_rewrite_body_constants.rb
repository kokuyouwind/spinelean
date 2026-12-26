# frozen_string_literal: true

require_relative "source_rewrite_class_variables"

module SourceRewrite
  # クラス・モジュールの本体で、文の全体でない書き方で定義する定数を、`K = v` の文にする（docs/decisions/2026-12-27-class-bodies.md）。
  #
  #   class C; A, *B = f; end      class C; $__sr_1, *$__sr_2 = f; A = $__sr_1; B = $__sr_2; end
  #   class C; p(A = 1); end       class C; p(($__sr_1 = 1)); A = $__sr_1; end
  #   class C; A ||= 1; end        class C; A = 1; end
  class BodyConstantPass < ClassVariablePass
    # 中の式が、動かなかったり何度も動いたりするもの
    UNSURE = [Prism::IfNode, Prism::UnlessNode, Prism::AndNode, Prism::OrNode, Prism::CaseNode, Prism::CaseMatchNode, Prism::BeginNode, Prism::RescueModifierNode, Prism::WhileNode, Prism::UntilNode,
              Prism::ForNode, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::DefinedNode, Prism::SingletonClassNode, *SPACES].freeze
    TARGETS = [Prism::ConstantTargetNode, Prism::LocalVariableTargetNode, Prism::InstanceVariableTargetNode, Prism::GlobalVariableTargetNode, Prism::SplatNode, Prism::MultiTargetNode].freeze

    private

    def plan
      writes = @nodes.of(Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode).select { |n| !statement?(n) || n.is_a?(Prism::ConstantOrWriteNode) }
      return if writes.empty? || hooks? || frozen_class?

      writes.group_by { statement(_1) }.each { |s, ws| change(s, ws) if s && ws.size == ws.map(&:name).uniq.size }
    end

    # クラスの本体に直接書いた代入の文か、トップレベルのもの
    def statement?(n) = owner(n).nil? || n.is_a?(Prism::ConstantWriteNode) && @parent[n].is_a?(Prism::StatementsNode) && SPACES.include?(@parent[@parent[n]].class)

    # クラス・モジュールを freeze しうるか。すると、代入が FrozenError になる
    def frozen_class?(names = @nodes.of(*SPACES).map { _1.constant_path.name }) = @nodes.grep(Prism::CallNode).any? { |n| n.name == :freeze && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || (n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode)) && names.include?(n.receiver.name)) }

    # n を必ず1度だけ動かす、いつも動くクラスの本体の文。なければ nil
    def statement(n)
      c = owner(n)
      n = @parent[n] until @parent[n].equal?(c) || UNSURE.include?(@parent[n].class) || @parent[n].is_a?(Prism::StatementsNode) && @parent[@parent[n]].equal?(c)
      n if @parent[n].is_a?(Prism::StatementsNode) && always?(c)
    end

    def change(s, ws)
      return if heredocs_in?(s)
      return @edits[s] = -> { "#{s.name} = #{text(s.value)}" } if s.is_a?(Prism::ConstantOrWriteNode) && @nodes.none? { |n| !n.equal?(s) && n.respond_to?(:name) && n.name == s.name && n.class.name.include?("Constant") && n.location.start_offset < s.location.end_offset } && !Object.const_defined?(s.name) && above(owner(s))
      # 文が終わる前に、定数を読むかもしれないもの
      return if ws.any?(Prism::ConstantOrWriteNode) || !calm?(s) || descendants(s).any? { |x| (x.is_a?(Prism::ConstantReadNode) || x.is_a?(Prism::ConstantPathNode)) && ws.any? { _1.name == x.name } }
      return if descendants(s).any? { |x| x.is_a?(Prism::MultiWriteNode) && [*x.lefts, x.rest, *x.rights].compact.any? { |t| descendants(t).any? { |y| y.class.name.end_with?("TargetNode") && !TARGETS.include?(y.class) } } }

      gs = ws.map { |w| [w, "$#{temp}"] }
      gs.each { |w, g| @edits[w] = w.is_a?(Prism::ConstantTargetNode) ? -> { g } : -> { "(#{g} = #{text(w.value)})" } }
      @edits[s] = -> { "#{inner(s)}; #{gs.map { |w, g| "#{w.name} = #{g}" }.join("; ")}" } unless ws.include?(s)
    end

    # クラス c より上から来る定数がないと言えるか
    def above(c)
      ancestors(path(c)).empty?
    rescue GiveUp
      false
    end
  end
end
