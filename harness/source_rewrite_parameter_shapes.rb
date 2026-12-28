# frozen_string_literal: true

require_relative "source_rewrite_keyword_calls"

module SourceRewrite
  # 引数の並びを尋ねる書き方と、2度書いた引数（docs/decisions/2026-12-29-block-shapes.md）
  #
  #   p proc { |_a, _a| _a }.parameters   p([[:opt, :_a], [:opt, :_a]])
  #   p proc { _1 }.parameters            p([[:opt, :_1]])
  #   { |_a, _a| _a }                     { |_a, __sr_1| _a }
  #
  #   def f(a = (s =~ /x/), b = $~)       def f(a = :__sr_unset, b = :__sr_unset); a = (s =~ /x/) if …; b = $~ if …
  #
  # 書いた並びのわかるものだけを配列のリテラルにする。ほかの `parameters` が残れば、名前は変えない（変えた名前が見える）。
  class ParameterShapePass < Pass
    include ParameterLists

    REFLECTS = %i[parameters local_variables binding local_variable_get local_variable_defined? eval instance_eval class_eval].freeze

    private

    def plan
      @nodes.grep(Prism::DefNode).each { |d| matched_defaults(d) }
      seen = method_names.include?(:parameters) ? [] : @nodes.grep(Prism::CallNode).select { |n| listing?(n) }
      twice = @nodes.select { |n| n.respond_to?(:repeated_parameter?) && n.repeated_parameter? }
      seen.each do |n|
        b = shape_of(n.receiver)
        next if b.nil? || !(numbered?(b) || twice.any? { |t| enclosing(t, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode).equal?(b) })

        @edits[n] = -> { listed(b, sharp?(b) ? ":req" : ":opt") }
      end
      return if @nodes.any? { |n| n.is_a?(Prism::CallNode) && REFLECTS.include?(n.name) && !@edits[n] && !(n.name.end_with?("_eval") && n.arguments.nil?) } || code.match?(/:(?:parameters|binding|local_variables)\b/n)

      twice.group_by { |n| [enclosing(n, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode), n.name] }.each { |(b, name), _| rename(b, name) }
      @nodes.grep(Prism::BlockParameterNode).each { |b| unused_block(b) }
    end

    # 既定の値は、メソッドの本体と同じ `$~` を使う。意味論では別の手続きになるので、本体の先頭に移す
    def matched_defaults(d)
      ps = d.parameters
      return unless ps && ps.optionals.any? { |o| descendants(o.value).any? { |x| last_match_read?(x) } }
      return if ps.keywords.any? { |k| k.is_a?(Prism::OptionalKeywordParameterNode) && !constant?(k.value) } || heredocs_in?(d) || code.match?(/\b(?:equal\?|BasicObject)/n)

      list = [*ps.requireds, *ps.optionals.map { |o| "#{o.name} = #{UNSET}" }, *ps.rest, *ps.posts, *ps.keywords, *ps.keyword_rest, *ps.block]
      @edits[d] = -> { rebuilt_def(d, list.map { text(_1) }, ps.optionals.map { |o| "#{o.name} = #{text(o.value)} if #{UNSET}.equal?(#{o.name})" }) }
    end

    def listing?(n) = n.name == :parameters && n.receiver && n.arguments.nil? && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n)

    # 引数の並びのわかる Proc か、トップレベルに1度だけ書いた def
    def shape_of(r)
      return one_def(r) if r.is_a?(Prism::CallNode) && r.name == :method

      b = literal(r)
      b if b && (!r.is_a?(Prism::LocalVariableReadNode) || surely_set?(r))
    end

    def one_def(r)
      a = r.arguments&.arguments
      return unless r.receiver.nil? && r.block.nil? && a&.size == 1 && a[0].is_a?(Prism::SymbolNode) && !method_names.include?(:method) && !code.match?(/\b(?:alias|undef|define_method|alias_method|undef_method|remove_method)\b/n)

      ds = @nodes.grep(Prism::DefNode).select { |d| d.name.to_s == a[0].unescaped }
      ds[0] if ds.size == 1 && top_defs.any? { _1.equal?(ds[0]) } && @parent[@parent[ds[0]]].is_a?(Prism::ProgramNode) && ds[0].location.start_offset < r.location.start_offset
    end

    # 変数 r を読む前に、必ず代入してあるか
    def surely_set?(r)
      w = @nodes.find { |x| x.is_a?(Prism::LocalVariableWriteNode) && x.name == r.name }
      up = @parent[r]
      up = @parent[up] until up.nil? || up.equal?(@parent[w])
      !up.nil?
    end

    def numbered?(b) = b.parameters.is_a?(Prism::NumberedParametersNode) || b.parameters.is_a?(Prism::ItParametersNode)

    # 必須の引数を :req と答えるか
    def sharp?(b) = !b.is_a?(Prism::BlockNode) || @parent[b].name == :lambda

    # Proc の、読まない `&b` をなくす。`arity` は変わらない。本体で `yield` しても、b は呼ばれない
    def unused_block(x)
      ps = @parent[x]
      b = @parent[@parent[ps]]
      # 引数が1つのブロックは、`&b` があると、組み込みのメソッドが渡す2つ目の値を捨てる（`xs.each_with_index.map { |x, &b| x }`）
      return if @edits[x] || !(b.is_a?(Prism::LambdaNode) || b.is_a?(Prism::BlockNode) && ps.compact_child_nodes.size != 2) || !(x.name.nil? || unread?(b, x.name, [x])) || heredocs_in?(ps)
      # 空の `**h` を渡されると、`&b` のあるブロックは、1つだけの配列を分けない
      return if b.is_a?(Prism::BlockNode) && @parent[b].name != :lambda && @nodes.any? { |a| a.is_a?(Prism::AssocSplatNode) && @parent[a].is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
      return if x.name.nil? && descendants(b).any? { |a| a.is_a?(Prism::BlockArgumentNode) && a.expression.nil? || a.is_a?(Prism::ForwardingSuperNode) }

      rest = ps.compact_child_nodes - [x]
      @edits[ps] = -> { rest.map { text(_1) }.join(", ".b) }
    end

    PLAIN = [Prism::RequiredParameterNode, Prism::RestParameterNode, Prism::KeywordRestParameterNode, Prism::BlockParameterNode].freeze

    # 本体で読むと1つ目の値になるので、2つ目からの名前を変える。既定の値と分解する引数は1つ目に代入され、キーワードの名前は変えられないので、
    # どちらかがあれば、名前をどこでも使わないときだけ、キーワードのほかを全部変える
    def rename(b, name)
      ps = b.is_a?(Prism::DefNode) ? b.parameters : b.parameters.parameters
      same = descendants(ps).select { |x| BINDERS.include?(x.class) && x.name == name }
      keys, slots = same.partition { |x| x.is_a?(Prism::RequiredKeywordParameterNode) || x.is_a?(Prism::OptionalKeywordParameterNode) }
      return if keys.size > 1

      plain = keys.empty? && slots.drop(1).all? { |x| PLAIN.include?(x.class) && @parent[x].equal?(ps) }
      return unless plain || unread?(b, name, same)

      slots.drop(plain ? 1 : 0).each { |x| renamed(x, temp) }
    end

    def unread?(b, name, same)
      descendants(b).none? do |x|
        x.is_a?(Prism::ForwardingSuperNode) || x.respond_to?(:name) && x.name == name && x.class.name.match?(/LocalVariable|Parameter/) && same.none? { _1.equal?(x) }
      end
    end

    def renamed(x, name)
      case x
      when Prism::OptionalParameterNode then @edits[x] = -> { "#{name} = #{text(x.value)}" }
      when Prism::RestParameterNode then @edits[x] = -> { "*#{name}" }
      when Prism::KeywordRestParameterNode then @edits[x] = -> { "**#{name}" }
      when Prism::BlockParameterNode then @edits[x] = -> { "&#{name}" }
      else @edits[x] = -> { name }
      end
    end
  end
end
