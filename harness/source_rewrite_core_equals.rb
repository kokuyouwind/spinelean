# frozen_string_literal: true

module SourceRewrite
  # `==` か `===` を定義し直した組み込みのクラスの値に届く、`!=`・`===`・`case` の `when`（docs/decisions/2026-12-28-core-reopen-rest.md）。
  # 組み込みの `!=` と、`Kernel#===` は、定義し直した `==` を中で呼ぶ。`when m` は `m === x` を呼ぶ。その呼び出しを文面に書き出す。
  #
  #   a != b                    → (a == b ? false : true)
  #   case x; when m then f end → (t = (x); case; when (case_equal の形) then f end)
  #
  # `m === x` は、m がそのクラスの値なら `m == x`、m が数で x がそのクラスの値なら `x == m`（数の `===` は、知らない値には相手の `==` を呼ぶ）。
  # 配列と Hash の `===` も、中身の `==` を呼ぶので、`==` で書く。
  class CoreEqualsPass < Pass
    # 自分の `===` を持たず、`Kernel#===` が `==` を呼ぶもののうち、`==` の定義し直しを読むもの
    OWNERS = %i[MatchData].freeze
    # 自分の `===` を持ち、`==` を呼ばないもの。`===` だけを定義し直していれば読む
    MATCHERS = %i[Range].freeze
    # 書き出した `===` の受け手の変数。この `===` は、定義し直した `==` を中では呼ばない
    HELD = "#{PREFIX}case_"
    # 呼ぶ名前が文面から決まらなくなるもの
    # （CorePrependPass が置く、置き換える前のメソッドの別名は、決まった名前だけを呼ぶ）
    UNSEEN = /(?!alias #{PREFIX}under_\w+ \S+;)\b(?:method_missing|define_method|alias|alias_method|undef|undef_method|remove_method|prepend|refine|public_send|send|__send__|instance_eval|instance_exec|class_eval|instance_method|method)\b|\bdef\s+to_str\b|:!=|:===|&\.\s*(?:!=|===)|\.\s*!=/n

    private

    def plan
      opens = @root.statements.body.grep(Prism::ClassNode).select { |c| c.constant_path.is_a?(Prism::ConstantReadNode) && (OWNERS + MATCHERS).include?(c.name) }
      defs = opens.flat_map { |c| c.body.is_a?(Prism::StatementsNode) ? c.body.body : [] }.grep(Prism::DefNode).select { |d| d.receiver.nil? }
      names = defs.map(&:name) & %i[== ===]
      return if names.empty? || code.match?(UNSEEN) || @nodes.grep(Prism::DefNode).any? { |d| d.name == :!= || d.name == :! || (d.name == :=== && !defs.include?(d)) }
      return if opens.map(&:name).uniq.size > 1 || defs.map(&:name).tally.any? { |n, count| names.include?(n) && count > 1 }
      return if opens.any? { |c| MATCHERS.include?(c.name) } && names != [:===]
      return if @nodes.grep(Prism::ClassNode).any? { |c| c.superclass.is_a?(Prism::ConstantReadNode) && (OWNERS + MATCHERS).include?(c.superclass.name) }

      @klass = opens[0].name
      # `===` を定義し直していれば、書いた `===` はそのまま CorePass が呼び分ける
      @written = names.include?(:===)
      @nodes.each do |n|
        case n
        when Prism::CallNode then call(n)
        when Prism::CaseNode then branch(n)
        end
      end
    rescue GiveUp
      @edits.clear
    end

    def call(n)
      return unless %i[!= ===].include?(n.name) && n.receiver && n.block.nil? && (as = n.arguments&.arguments || []).size == 1
      return if n.name == :=== && fixed?(n.receiver)
      raise GiveUp if @edits[n] || as[0].is_a?(Prism::SplatNode) || heredocs_in?(n)

      t = temp
      @edits[n] = n.name == :!= ? -> { "(#{text(n.receiver)} == #{text(as[0])} ? false : true)" } : -> { case_equal(text(n.receiver), t, "(#{t} = (#{text(as[0])}))") }
    end

    def branch(n)
      tests = n.conditions.grep(Prism::WhenNode).flat_map(&:conditions)
      return if tests.all? { |e| fixed?(e) }
      raise GiveUp if n.predicate.nil? || @edits[n] || heredocs_in?(n) || tests.any?(Prism::SplatNode)

      t = temp
      @edits[n.predicate] = -> { "" }
      tests.each { |e| @edits[e] = -> { case_equal(inner(e), t, t) } }
      @edits[n] = -> { "(#{t} = (#{inner(n.predicate)}); #{inner(n)})" }
    end

    # `a === b`。a を先に求めてから、b を1度だけ求めて t に入れる
    def case_equal(a, t, b)
      s = "#{HELD}#{temp}"
      equal = "(#{s}.equal?(#{t}) || #{s} == #{t} ? true : false)"
      own = @written ? "#{s} === #{t}" : equal
      number = %w[Integer Float Rational Complex].map { |k| "#{s}.is_a?(#{k})" }.join(" || ")
      "(#{s} = (#{a}); #{"#{b}; " unless b == t}#{s}.is_a?(#{@klass}) ? #{own} : #{s}.is_a?(Array) || #{s}.is_a?(Hash) ? #{equal} : #{t}.is_a?(#{@klass}) && (#{number}) ? (#{t} == #{s} ? true : false) : #{s} === #{t})"
    end

    def fixed?(e) = CoreEqualsPass.fixed?(e, @nodes) && !(@klass == :Range && e.is_a?(Prism::RangeNode))

    FIXED = [Prism::SymbolNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::ArrayNode, Prism::HashNode, Prism::RangeNode,
             Prism::RegularExpressionNode, Prism::LambdaNode].freeze

    # e の `===` が、OWNERS の値の `==` を呼ばないとわかる式か（数の `===` は、知らない値の `==` を呼ぶ）
    def self.fixed?(e, nodes)
      return false if e.is_a?(Prism::ArrayNode) && !e.elements.empty?

      FIXED.any? { |k| e.is_a?(k) } || (e.is_a?(Prism::ConstantReadNode) && (CORE_NAMES.include?(e.name) || nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| c.name == e.name }))
    end
  end
end
