# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # `set_trace_func(proc { })`。何もしないブロックなので、消しても動きは変わらない。lambda は、渡される引数の数が合わないと例外になる（docs/decisions/2026-12-25-fixed-code.md）
  class TracePass < Pass
    private

    def plan
      return if method_names.intersect?(%i[set_trace_func proc])
      # ほかに中身のある登録があれば、`set_trace_func(nil)` はそれを止める
      return if @nodes.grep(Prism::CallNode).any? { |n| n.name == :set_trace_func && !(n.arguments&.arguments&.size == 1 && empty?(n.arguments.arguments[0])) }

      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :set_trace_func && n.receiver.nil? && n.block.nil? && n.arguments&.arguments&.size == 1 && empty?(n.arguments.arguments[0])
        next unless @parent[n].is_a?(Prism::StatementsNode) && !@parent[n].body.last.equal?(n)

        @edits[n] = -> { "nil" }
      end
    end

    # nil か、本体のない proc
    def empty?(n)
      return true if n.is_a?(Prism::NilNode)

      n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :proc && n.arguments.nil? && n.block.is_a?(Prism::BlockNode) && n.block.body.nil? && quiet_parameters?(n.block.parameters)
    end

    # 既定値の式やキーワードのない引数か。例外は出ない
    def quiet_parameters?(ps)
      ps.nil? || (ps.is_a?(Prism::BlockParametersNode) && (ps.parameters.nil? || (ps.parameters.optionals.empty? && ps.parameters.keywords.empty? && ps.parameters.keyword_rest.nil?)))
    end
  end

  # 文面の決まった `eval("…")` を、その場に書いた式にする（docs/decisions/2026-12-25-fixed-code.md）。
  #
  #   eval("a + 1")          (a + 1)
  #   eval("x = 1; x")       (x = 1; x)      x が、ファイルのほかのどこにも出てこないとき
  #
  # eval の中で作った変数は、外からは見えない。見え方が変わるとき、eval の中で動きの違う式（return・`__FILE__`・`_1` など）があるときは、書き換えない。
  class EvalPass < Pass
    include MethodTable

    SPECIAL = /\b(?:binding|eval|local_variables|local_variable_\w+|caller|caller_locations|source_location|__FILE__|__LINE__|__dir__|__callee__|backtrace\w*|it|_[1-9]|BEGIN|END|DATA|__END__|frozen_string_literal|encoding|coding)(?!\w)/n
    # eval の外から、eval の中の行や変数を見るもの
    SEEN = /\b(?:local_variables|caller|caller_locations|backtrace\w*|full_message|detailed_message)(?!\w)/n
    # 中のブロックやメソッドで受け止めなければ、eval の外に出るもの
    LEAVING = [Prism::ReturnNode, Prism::BreakNode, Prism::NextNode, Prism::RedoNode, Prism::RetryNode, Prism::YieldNode, Prism::SuperNode, Prism::ForwardingSuperNode].freeze

    private

    def plan
      evals = @nodes.grep(Prism::CallNode).select { |n| n.name == :eval && n.receiver.nil? && n.block.nil? && fixed(n) }
      return if evals.empty? || error_parts_read? || code.match?(SEEN) || @nodes.grep(Prism::DefNode).any? { |n| %i[eval binding].include?(n.name) }

      evals.each { |n| inline(n, evals) }
    end

    # 引数が、文字列のリテラル1つ（か、後にその場の `binding`・nil）なら、その文字列
    def fixed(n)
      as = n.arguments&.arguments || []
      return unless as[0].is_a?(Prism::StringNode) && !heredoc?(as[0]) && as[0].unescaped.valid_encoding? && as.size <= 2
      return unless as[1].nil? || as[1].is_a?(Prism::NilNode) || as[1].is_a?(Prism::CallNode) && as[1].name == :binding && as[1].receiver.nil? && as[1].arguments.nil?

      as[0].unescaped
    end

    def inline(n, evals)
      t = fixed(n)
      return if t.b.match?(SPECIAL)

      # 外の変数のうち、ここまでに値を入れたものと、後で入れるもの
      now, all = locals(n)
      seen, later = [now, all].map { |names| Prism.parse(t, scopes: [names]) }
      return unless seen.success? && kinds(seen.value) == kinds(later.value)

      body = descendants(seen.value)
      return if body.any? { |x| LEAVING.any? { |k| x.is_a?(k) } }
      # `# frozen_string_literal: true` は、eval の中の文字列には効かない
      return if body.any?(Prism::StringNode) && @src.b.match?(/\A(?:#.*\n)*#.*frozen_string_literal: *true/n)

      made = seen.value.locals - all
      others = evals.reject { _1.equal?(n) }.map { fixed(_1) }
      return if made.any? { |x| others.any? { |o| o.match?(/\b#{x}\b/) } || @nodes.any? { |y| y.respond_to?(:name) && y.name == x } }

      line = t.include?("\n") || t.include?("#") ? one_line(t).strip : t.strip
      used = !@parent[n].is_a?(Prism::StatementsNode) || @parent[n].body.last.equal?(n)
      @edits[n] = -> { line.empty? ? "(nil)" : used ? "(#{line})" : "#{line}#{"\n" * n.slice.count("\n")}" }
    end

    def kinds(tree) = descendants(tree).map { |x| [x.class, x.location.start_offset] }

    # n から見えるローカル変数。前に値を入れたものと、すべて
    def locals(n)
      scopes = []
      up = n
      while (up = @parent[up])
        scopes << up if up.respond_to?(:locals)
        break if [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].any? { up.is_a?(_1) }
      end
      all = scopes.flat_map(&:locals).uniq
      now = all.select { |x| @nodes.any? { |w| w.respond_to?(:name) && w.name == x && w.class.name.match?(/::(?:LocalVariable\w*(?:Write|Target)|\w*Parameter)Node\z/) && w.location.start_offset < n.location.start_offset && scopes.any? { |s| s.equal?(holder(w)) } } }
      [now, all]
    end

    # 変数 w を持つ、メソッドやブロック
    def holder(w)
      up = @parent[w]
      up = @parent[up] until up.nil? || up.respond_to?(:locals) && up.locals.include?(w.name)
      up
    end
  end
end
