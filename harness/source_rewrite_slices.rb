# frozen_string_literal: true

module SourceRewrite
  # ブロックを Proc にして覚える組み込みの Enumerator（docs/decisions/2026-12-24-builtin-blocks.md）。
  #
  #   `xs.slice_before { |x| … }`      → `Enumerator__sr_before.new(xs, proc { |x| … }).to_enum(:each)`
  #   `xs.slice_after { |x| … }`       → 同じく `Enumerator__sr_after`
  #   `Enumerator.produce(a) { |x| … }` → 同じく `Enumerator__sr_produce`
  #   `x&.chunk_while { … }`           → `((t = x).nil? ? nil : t.chunk_while { … })`
  #
  # 作るクラスの each は、CRuby の enum.c と同じ順で要素を回し、ブロックを呼ぶ。
  class SlicePass < Pass
    include Prelude

    CLASS = "Enumerator#{PREFIX}"
    SLICES = { slice_before: "before", slice_after: "after" }.freeze
    CHUNKS = %i[chunk chunk_while slice_when slice_before slice_after].freeze
    # `next` は続きから回す。意味論は初めから回し直すので、ブロックを呼ぶ回数が変わる。`x.lazy` を変数に入れる形は、harness/ast.rb が読まない
    REFUSED = /\b(?:next_values|peek|peek_values|zip|rewind|to_enum|enum_for|BasicObject|method_missing|respond_to_missing\?|TracePoint|ObjectSpace)\b|\.next\b|:next\b/n
    DEFS = {
      "xs" => "def #{PREFIX}slices(xs) = xs.is_a?(Array) || xs.is_a?(Hash) || xs.is_a?(Range) || xs.is_a?(Enumerator) ? xs : #{PREFIX}out_of_model(\"slice_before of an object of another class\"); ",
      "pattern" => "def #{PREFIX}pattern(pat) = proc { |x| pat === x }; ",
      "before" => "class #{CLASS}before; def initialize(xs, f); @xs = xs; @f = f; end; def each; f = @f; run = nil; " \
                  "@xs.each { |x| if f.call(x); yield(run) unless run.nil?; run = [x]; elsif run.nil?; run = [x]; else; run << x; end }; yield(run) unless run.nil?; nil; end; end; ",
      "after" => "class #{CLASS}after; def initialize(xs, f); @xs = xs; @f = f; end; def each; f = @f; run = nil; " \
                 "@xs.each { |x| run.nil? ? run = [x] : run << x; if f.call(x); done = run; run = nil; yield(done); end }; yield(run) unless run.nil?; nil; end; end; ",
      "produce" => "class #{CLASS}produce; def initialize(v, given, f); @v = v; @given = given; @f = f; end; def each; f = @f; v = @v; given = @given; on = true; " \
                   "while on; if given; yield(v); end; given = true; begin; v = f.call(v); rescue StopIteration; on = false; end; end; nil; end; end; "
    }.freeze

    private

    def plan
      calls = @nodes.select { |n| n.is_a?(Prism::CallNode) && (n.block.is_a?(Prism::BlockNode) ? CHUNKS.include?(n.name) || n.name == :produce : SLICES.key?(n.name)) }
      return if calls.empty? || helpers_redefined?

      @named = method_names
      @used = []
      # chunk_while などの値は nil でない
      @nodes.each { |n| @edits[n] = -> { "#{text(n.receiver)}.to_a" } if n.is_a?(Prism::CallNode) && n.name == :to_a && n.safe_navigation? && n.arguments.nil? && n.block.nil? && calls.include?(n.receiver) && !n.receiver.safe_navigation? && !@named.include?(n.receiver.name) }
      calls.each { |n| n.name == :produce ? produce(n) : slice(n) }
      prepend_definitions { @used.uniq.map { |k| DEFS[k] }.join } unless @used.empty?
    end

    def slice(n)
      return if n.receiver.nil? || @named.include?(n.name) || heredocs_in?(n) || n.receiver.slice.match?(/\.lazy\b/)
      return if n.block.is_a?(Prism::BlockNode) ? n.arguments : own?(n) != true

      @used.push("xs", "pattern", SLICES[n.name]) if own?(n)
      if n.safe_navigation?
        t = temp
        @edits[n] = -> { "((#{t} = (#{text(n.receiver)})).nil? ? nil : #{made(n, t)})" }
      elsif own?(n)
        @edits[n] = -> { made(n, "(#{text(n.receiver)})") }
      end
    end

    def made(n, recv)
      return "#{recv}.#{n.name} #{text(n.block)}" unless SLICES.key?(n.name) && own?(n)

      k = SLICES[n.name]
      "#{CLASS}#{k}.new(#{PREFIX}slices(#{recv}), #{judge(n)}).#{to_enum(:each)}"
    end

    # 区切るかを答える Proc。パターンを渡す `slice_before(pat)` は `pat === x` で決める
    def judge(n)
      case n.block
      when Prism::BlockNode then "proc #{text(n.block)}"
      when Prism::BlockArgumentNode then "proc { |x| x.#{n.block.expression.unescaped} }"
      else "#{PREFIX}pattern(#{text(n.arguments.arguments[0])})"
      end
    end

    # `.to_a` がすぐに続く形は、harness/ast.rb が読む
    def own?(n)
      up = @parent[n]
      return false unless SLICES.key?(n.name)
      return false if !n.safe_navigation? && up.is_a?(Prism::CallNode) && up.name == :to_a && up.receiver.equal?(n)

      return false if code.match?(REFUSED)
      return calm?(n.block) if n.block.is_a?(Prism::BlockNode)

      as = n.arguments&.arguments || []
      if n.block then as.empty? && n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode) && n.block.expression.unescaped.match?(/\A[a-z]\w*\??\z/)
      else as.size == 1 && ![Prism::SplatNode, Prism::KeywordHashNode].any? { |k| as[0].is_a?(k) }
      end
    end

    def produce(n)
      as = n.arguments&.arguments || []
      return unless n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Enumerator && as.size <= 1 && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
      return if (code.match?(REFUSED) && !replayable?(n)) || !calm?(n.block) || heredocs_in?(n)

      @used << "produce"
      @edits[n] = -> { "#{CLASS}produce.new(#{as.empty? ? "nil, false" : "(#{text(as[0])}), true"}, proc #{text(n.block)}).to_enum(:each)" }
    end

    PURE = [Prism::BlockNode, Prism::BlockParametersNode, Prism::ParametersNode, Prism::RequiredParameterNode, Prism::StatementsNode, Prism::ArgumentsNode, Prism::ArrayNode,
            Prism::ParenthesesNode, Prism::IntegerNode, Prism::LocalVariableReadNode].freeze

    # 初めから回し直しても同じ値になる produce か（数と、数の演算だけでできている）
    def replayable?(n)
      code[REFUSED].match?(/next/n) && !code.match?(Regexp.union(/\b(?:peek|peek_values|next_values|zip|lazy|rewind|to_enum|enum_for|BasicObject|method_missing)\b/n)) &&
        (n.arguments.nil? || n.arguments.arguments.all? { |a| constant?(a) }) &&
        descendants(n.block).grep(Prism::LocalVariableReadNode).all? { |x| inner_name?(x, n.block) } &&
        descendants(n.block).all? { |x| PURE.any? { |k| x.is_a?(k) } || (x.is_a?(Prism::CallNode) && CallPass::BINARY.include?(x.name) && !@named.include?(x.name)) }
    end

    # ブロック b の引数か。外の変数は、回し直すまでに変わりうる
    def inner_name?(x, b) = descendants(b).any? { |r| r.is_a?(Prism::RequiredParameterNode) && r.name == x.name }

    # Proc にしても抜け方の変わらないブロックか
    def calm?(b)
      descendants(b).none? { |x| x.is_a?(Prism::BreakNode) || x.is_a?(Prism::ReturnNode) || x.is_a?(Prism::RedoNode) || x.is_a?(Prism::RetryNode) || x.is_a?(Prism::YieldNode) } && !b.slice.b.include?("block_given?")
    end
  end
end
