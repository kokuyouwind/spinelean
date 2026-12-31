# frozen_string_literal: true

require_relative "source_rewrite_lazy"
require_relative "source_rewrite_procs"

module SourceRewrite
  # ブロックを渡す組み込みの呼び出しの残り（docs/decisions/2026-12-27-block-forms.md）。定義は library_sources/block_calls.rb。
  #
  #   Array.new(3, &b)・Hash.new(&b)・proc(&b)・loop(&b)  → __sr_array_by([3], b)・__sr_hash_by(b)・__sr_proc_of(b)・__sr_loop_by(b)
  #   Array.new(*xs)                                        → __sr_array_by([*xs], nil)
  #   Array.new(n, v) { |i| … }                             → Array.new(__sr_array_size(n), v を計算) { |i| … }
  #   s.scrub { |x| … }                                     → __sr_scrub(s) { |x| … }
  class BlockCallPass < Pass
    include Prelude
    include DefinedNames
    include Scopes

    def self.pieces = @pieces ||= Pieces.new("block_calls.rb")

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| (n.block || counted?(n)) && kind(n) }
      return if calls.empty? || helpers_redefined? || code.match?(/\b(?:BasicObject|method_missing)\b/n)

      @used = []
      calls.each { |n| rewrite(n, kind(n)) unless heredocs_in?(n) || n.safe_navigation? }
      return if @used.empty?

      prepend_definitions do
        defs = BlockCallPass.pieces.functions
        Pieces.closure(defs, @used.map { :"#{PREFIX}#{_1}" }).map { Pieces.line(defs[_1]) }.join.b
      end
    end

    def kind(n)
      if n.receiver.is_a?(Prism::ConstantReadNode)
        return unless n.name == :new && %i[Array Hash Proc].include?(n.receiver.name) && !reopened?(n.receiver.name)

        n.receiver.name
      elsif n.receiver.nil? then n.name if %i[proc loop].include?(n.name) && !defined_names.include?(n.name)
      elsif %i[scrub scrub!].include?(n.name) && !defined_names.include?(n.name) then n.name
      end
    end

    # ブロックのない `Array.new(*xs)`。引数の数は、動かすまで決まらない
    def counted?(n) = n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Array && n.arguments&.arguments.to_a.any?(Prism::SplatNode)

    # このファイルが、クラスの `new` か initialize を変えうるか
    def reopened?(name) = @nodes.of(Prism::ClassNode, Prism::ConstantWriteNode).any? { |c| c.name == name && !stand_in?(c) } || defined_names.include?(:new)

    def use(n, *names, &blk)
      @used |= names
      @edits[n] = blk
    end

    def rewrite(n, kind)
      as = n.arguments&.arguments || []
      return if as.any?(Prism::ForwardingArgumentsNode)

      passed = n.block.is_a?(Prism::BlockArgumentNode)
      return if passed && (n.block.expression.nil? || n.block.expression.is_a?(Prism::SymbolNode) && kind != :Array)

      case kind
      when :Array then array(n, as, passed)
      when :Hash then hash(n, as, passed)
      when :Proc, :proc then use(n, :proc_of) { "#{PREFIX}proc_of(#{text(n.block.expression)})" } if passed && as.empty?
      when :loop then use(n, :loop_by) { "#{PREFIX}loop_by(#{text(n.block.expression)})" } if passed && as.empty?
      else scrub(n, as, passed)
      end
    end

    # ブロックを Proc の値として渡せるか。`break` は、Proc にすると行き先がなくなる
    def handed?(n) = n.block.is_a?(Prism::BlockArgumentNode) || !jumps?(n.block.body, Prism::BreakNode, Prism::RedoNode)

    def handed(n) = n.block.is_a?(Prism::BlockArgumentNode) ? text(n.block.expression) : "proc #{text(n.block)}"

    def array(n, as, passed)
      return if as.any?(Prism::KeywordHashNode)
      return use(n, :array_by) { "#{PREFIX}array_by([#{as.map { text(_1) }.join(", ")}], nil)" } if n.block.nil?

      if passed && (s = n.block.expression).is_a?(Prism::SymbolNode)
        return unless as.size == 1 && !as[0].is_a?(Prism::SplatNode) && s.unescaped.match?(/\A[a-z_]\w*[?!]?\z/)

        x = temp
        @edits[n] = -> { "Array.new(#{text(as[0])}) { |#{x}| #{x}.#{s.unescaped} }" }
      elsif passed || (as.size > 2 || as.any?(Prism::SplatNode)) && handed?(n)
        use(n, :array_by) { "#{PREFIX}array_by([#{as.map { text(_1) }.join(", ")}], #{handed(n)})" }
      elsif as.size == 2 && as.none?(Prism::SplatNode)
        t = temp
        use(n, :array_size) { "(#{t} = [#{as.map { text(_1) }.join(", ")}]; Array.new(#{PREFIX}array_size(#{t}[0])) #{text(n.block)})" }
      end
    end

    def hash(n, as, passed)
      if as.any?(Prism::SplatNode)
        return if !handed?(n) || as.any?(Prism::KeywordHashNode)

        return use(n, :hash_of_count) { "#{PREFIX}hash_of_count([#{as.map { text(_1) }.join(", ")}], #{handed(n)})" }
      end
      *front, last = as
      front, last = as, nil unless last.is_a?(Prism::KeywordHashNode)
      sizes = last ? last.elements : []
      return unless sizes.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && !e.value.is_a?(Prism::ImplicitNode) }

      names = sizes.map { _1.key.unescaped }
      return if names.uniq.size != names.size || !names.all? { _1.match?(/\A[a-z_]\w*\z/) }
      return if !passed && front.empty? && (names.empty? || names == %w[capacity] && read_only?(sizes[0].value))

      others = names - %w[capacity]
      # キーワードの名前、引数の数の順に、引数を計算した後で例外になる
      unless others.empty? && front.empty?
        # b が nil なら、ブロックのない呼び出しと同じ
        return use(n, :hash_of_count) { "#{PREFIX}hash_of_count([#{front.map { text(_1) }.join(", ")}], #{text(n.block.expression)})" } if passed && names.empty?
        list = -> { [*front, *sizes.map(&:value), *(n.block.expression if passed)].map { "(#{text(_1)})" }.join("; ") }
        return use(n, :hash_count) { "(#{instance_exec(&list)}; #{PREFIX}hash_count(#{front.size}))" } if others.empty? && names.empty?
        return if others.empty?

        return @edits[n] = -> { "(#{instance_exec(&list)}; raise(ArgumentError, \"unknown keyword#{"s" if others.size > 1}: #{others.map { ":#{_1}" }.join(", ")}\"))" }
      end
      made = -> { passed ? "#{PREFIX}hash_by(#{text(n.block.expression)})" : "Hash.new #{text(n.block)}" }
      use(n, *(:hash_by if passed), *(:block_capacity unless names.empty?)) { names.empty? ? instance_exec(&made) : "(#{PREFIX}block_capacity(#{text(sizes[0].value)}); #{instance_exec(&made)})" }
    end

    def scrub(n, as, passed)
      if passed
        return unless as.empty?

        s, b, x = temp, temp, temp
        name = n.name == :scrub ? :scrub : :scrub_self
        return use(n, name, :block_value) { "(#{s} = (#{text(n.receiver)}); #{b} = #{PREFIX}block_value(#{text(n.block.expression)}); #{b}.nil? ? #{s}.#{n.name} : #{PREFIX}#{name}(#{s}) { |#{x}| #{b}.call(#{x}) })" }
      end
      return if as.size > 1 || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

      name = n.name == :scrub ? :scrub : :scrub_self
      if as.empty? || as[0].is_a?(Prism::NilNode) then use(n, name) { "#{PREFIX}#{name}(#{text(n.receiver)}) #{text(n.block)}" }
      else
        s, r = temp, temp
        use(n, name, :scrub_both) { "(#{s} = (#{text(n.receiver)}); #{r} = (#{text(as[0])}); #{PREFIX}scrub_both(#{s}, #{r}); #{PREFIX}#{name}(#{s}) #{text(n.block)})" }
      end
    end
  end
end
