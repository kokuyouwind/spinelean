# frozen_string_literal: true

require_relative "source_rewrite_namespaces"

module SourceRewrite
  # 同じ意味の長い書き方がある、短い書き方（docs/decisions/2026-12-29-short-forms.md）
  #
  #   { x:, y: }                  { x: x, y: y }
  #   s[i, 2] += "!"              ($__sr_1 = s; … ; __sr_1[__sr_2, 2] = __sr_1[__sr_2, 2] + "!")
  #   for $g, @h in xs            for __sr_1, __sr_2 in xs; $g = __sr_1; @h = __sr_2;
  #   BEGIN { a }                 a を、最初の文の前に
  #   END { a }                   at_exit { a }
  #   # shareable_constant_value: literal        値のリテラルに .freeze を付け、コメントを消す
  class ShortFormPass < Pass
    include Prelude

    INDEX_WRITES = [Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode].freeze
    SHAREABLE = /\A#\s*(?:-\*-.*)?shareable_constant_value\s*:/n
    # 文の行や、ファイルの中の場所を見せるもの
    PLACES = /\b(?:__LINE__|caller|caller_locations|backtrace|backtrace_locations|source_location|lineno|binding|eval)\b/n

    private

    def plan
      share
      begins = @nodes.grep(Prism::PreExecutionNode)
      @nodes.each do |n|
        case n
        when Prism::ImplicitNode then shorthand(n)
        when *INDEX_WRITES then index_write(n)
        when Prism::ForNode then for_targets(n)
        when Prism::PostExecutionNode then @edits[n] = -> { "at_exit { #{text(n.statements) if n.statements} }" } if @parent[@parent[n]].is_a?(Prism::ProgramNode)
        end
      end
      move(begins) if begins.any?
    end

    def shorthand(n)
      pair = @parent[n]
      return unless pair.is_a?(Prism::AssocNode) && !@parent[pair].is_a?(Prism::HashPatternNode)

      v = n.value
      @edits[pair] = -> { "#{v.name}: #{v.name}" } if v.respond_to?(:name) && v.name.match?(/\A[[:alpha:]_]\w*\z/)
    end

    # --- 添字が2つ以上の `r[a, b] op= v` ---

    def index_write(n)
      as = n.arguments&.arguments || []
      return if as.size < 2 || n.block || n.safe_navigation? || n.receiver.nil? || heredocs_in?(n) || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

      @edits[n] = lambda do
        setup = []
        r, *is = [n.receiver, *as].map do |x|
          next text(x) if constant?(x) || x.is_a?(Prism::RegularExpressionNode)

          t = temp
          setup << "#{t} = (#{text(x)})"
          t
        end
        at = "#{r}[#{is.join(", ")}]"
        v = "(#{text(n.value)})"
        step = case n
               when Prism::IndexOperatorWriteNode then "#{at} = #{at} #{n.binary_operator} #{v}"
               when Prism::IndexOrWriteNode then "#{at} || (#{at} = #{v})"
               else "#{at} && (#{at} = #{v})"
               end
        "(#{[*setup, step].join("; ")})"
      end
    end

    # --- `for` の変数 ---

    def for_targets(n)
      ts = n.index.is_a?(Prism::MultiTargetNode) ? [*n.index.lefts, *n.index.rest, *n.index.rights] : [n.index]
      odd = ts.reject { |t| t.is_a?(Prism::LocalVariableTargetNode) }
      return if odd.empty? || !odd.all? { |t| t.is_a?(Prism::GlobalVariableTargetNode) || t.is_a?(Prism::InstanceVariableTargetNode) }

      names = odd.to_h { |t| [t, temp] }.compare_by_identity
      odd.each { |t| @edits[t] = -> { names[t] } }
      sets = odd.map { |t| "#{t.name} = #{names[t]}" }.join("; ")
      if n.statements then @edits[n.statements] = -> { "#{sets}; ".b + inner(n.statements) }
      else @edits[n.index] = -> { raise GiveUp }
      end
    end

    # --- BEGIN { … } ---

    # 文面で前にあるものから、ファイルのどの文よりも先に動く
    def move(begins)
      raise GiveUp if code.match?(PLACES) || begins.any? { |b| heredocs_in?(b) || !@parent[@parent[b]].is_a?(Prism::ProgramNode) || (b.statements && descendants(b.statements).any?(Prism::PreExecutionNode)) }

      first = first_statement
      raise GiveUp if first.nil? || begins.all? { |b| b.location.start_offset < first.location.start_offset }

      moved = begins.filter_map(&:statements)
      # 動かす文の書き換えを先に決めておくので、元の場所は空にする
      begins.each { |b| @edits[b] = -> { "nil#{"\n" * b.slice.b.count("\n")}" } }
      prepend_definitions { moved.map { |s| "#{one_line(inner(s).force_encoding(@enc))}; ".b }.join }
    end

    # --- shareable_constant_value ---

    def share
      nodes = @nodes.grep(Prism::ShareableConstantNode)
      marks = (@tree.comments || []).select { |c| c.location.slice.b.match?(SHAREABLE) }
      return if marks.empty?
      raise GiveUp unless marks.all? { |c| c.location.slice.b.match?(/\A#\s*shareable_constant_value:\s*(?:literal|none)\s*\z/n) } && nodes.all? { |n| n.write.is_a?(Prism::ConstantWriteNode) }

      # 凍結しない値だけなら、コメントを消すだけでよい
      nodes.each { |n| frozen(n.write.value) }
      @src = marks.each_with_object(@src.dup) { |c, out| out[c.location.start_offset, c.location.length] = "#".ljust(c.location.length) }
    end

    # リテラル n を、中まで凍結したものにする。リテラルでない値は、凍結していなければ例外になる
    def frozen(n)
      case n
      when Prism::ArrayNode then n.elements.each { |e| frozen(e) }
      when Prism::HashNode then n.elements.each { |e| e.is_a?(Prism::AssocNode) ? [e.key, e.value].each { |x| frozen(x) } : raise(GiveUp) }
      when Prism::StringNode then raise GiveUp if heredoc?(n)
      when Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode, Prism::ImaginaryNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode then return
      else raise GiveUp
      end
      raise GiveUp if n.is_a?(Prism::ArrayNode) && (n.opening_loc.nil? || n.opening_loc.slice.start_with?("%"))

      @edits[n] = -> { "#{inner(n)}.freeze" }
    end
  end
end
