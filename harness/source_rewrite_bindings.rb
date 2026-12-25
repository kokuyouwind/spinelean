# frozen_string_literal: true

require_relative "source_rewrite_fixed_code"

module SourceRewrite
  # 文面の決まった `eval("…", b)`・`b.eval("…")` の b に渡す `binding`（docs/decisions/2026-12-25-class-statements.md）。
  # `binding` と書いたところで、eval の文面を番号で選んで動かす lambda を作る。
  #
  #   def m; a = 1; binding; end        def m; a = 1; (b = nil; ->(k) { if k.equal?(1) then (b = a) else (b) end }); end
  #   x = m; eval("b = a", x)           x = m; x.call(1)
  #   x.eval("b")                       x.call(2)
  #
  # `binding` は1か所だけで、値を eval のほかに使わないこと。b は、その場所の変数にない名前。
  class BindingPass < EvalPass
    HIDDEN = /\b(?:local_variables|local_variable_\w+|caller|caller_locations|source_location|irb|Binding|TOPLEVEL_BINDING|instance_eval|instance_exec|class_eval|module_eval|respond_to\?|method_missing|inspect|proc_new)(?!\w)/n

    private

    def plan
      made, *more = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :binding && n.arguments.nil? && n.block.nil? }
      return if made.nil? || more.any? || made.receiver || code.match?(HIDDEN) || error_parts_read? || @nodes.any? { |n| n.is_a?(Prism::DefNode) && %i[eval binding call].include?(n.name) }

      # 値を使わない `binding` は、何もしない
      return @edits[made] = -> { "nil" } if @parent[made].is_a?(Prism::StatementsNode) && !@parent[made].body.last.equal?(made)

      evals = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :eval }
      raise GiveUp unless evals.any? && evals.all? { |n| text_of(n) } && carried?(made, evals)

      seen = scope(made)
      bodies, vars = arms(evals.map { text_of(_1) }, seen)
      raise GiveUp if vars.any? { |x| @nodes.any? { |y| y.respond_to?(:name) && y.name == x && enclosing_scope(y).equal?(enclosing_scope(made)) } }

      k = temp
      @edits[made] = lambda do
        arms = bodies.each_with_index.map { |b, i| "#{i.zero? ? "if" : "elsif"} #{k}.equal?(#{i + 1}); #{b}" }.join("; ")
        "(#{vars.map { "#{_1} = nil; " }.join}->(#{k}) { #{arms}; end })"
      end
      evals.each_with_index { |n, i| @edits[n] = -> { "(#{text(n.receiver || n.arguments.arguments[1])}).call(#{i + 1})" } }
    end

    def text_of(n)
      as = n.arguments&.arguments || []
      return unless as.size == (n.receiver ? 1 : 2) && as[0].is_a?(Prism::StringNode) && !heredoc?(as[0]) && n.block.nil? && !n.safe_navigation?

      t = as[0].unescaped
      t unless t.b.match?(SPECIAL)
    end

    # binding の値が行き着くのが、eval の引数か受け手だけか。値は、メソッドの値・変数を通って渡る
    def carried?(made, evals)
      goals = evals.map { |n| n.receiver || n.arguments.arguments[1] }
      goals.all? { |g| source?(g, made, []) }
    end

    # 式 g の値が、いつも made の値か
    def source?(g, made, seen)
      return true if g.equal?(made)
      return false if g.nil? || seen.any? { _1.equal?(g) }

      seen += [g]
      case g
      when Prism::ParenthesesNode then g.body.is_a?(Prism::StatementsNode) && source?(g.body.body.last, made, seen)
      when Prism::LocalVariableReadNode then (ws = bindings(g))&.any? && ws.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && source?(w.value, made, seen) }
      when Prism::GlobalVariableReadNode
        ws = @nodes.select { |w| w.class.name.match?(/::GlobalVariable\w*(?:Write|Target)Node/) && w.name == g.name }
        ws.any? && ws.all? { |w| w.is_a?(Prism::GlobalVariableWriteNode) && source?(w.value, made, seen) }
      when Prism::CallNode
        return false if g.block.is_a?(Prism::BlockArgumentNode) || g.safe_navigation?
        # `proc { …; binding }.call`
        r = g.receiver
        return source?(r.block.body&.body&.last, made, seen) if g.name == :call && r.is_a?(Prism::CallNode) && %i[proc lambda].include?(r.name) && r.receiver.nil? && r.block.is_a?(Prism::BlockNode) && r.block.body.is_a?(Prism::StatementsNode)

        ds = @nodes.select { |d| d.is_a?(Prism::DefNode) && d.name == g.name }
        ds.size == 1 && ds[0].body.is_a?(Prism::StatementsNode) && descendants(ds[0].body).none?(Prism::ReturnNode) && source?(ds[0].body.body.last, made, seen)
      else false
      end
    end

    def enclosing_scope(n) = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ProgramNode)

    def scope(made) = locals(made)

    # eval の文面を、binding の場所の式にしたものと、eval の中で作る変数。変数は、先に動いた eval で作ったものだけが見える
    def arms(texts, scope)
      now, all = scope
      # 後で値を入れる変数は、名前が見えていて nil になる
      raise GiveUp if (all - now).any? { |x| texts.any? { |t| t.match?(/\b#{x}\b/) } }

      known = now.dup
      made = []
      bodies = texts.map do |t|
        seen = Prism.parse(t, scopes: [known])
        raise GiveUp unless seen.success? || seen.errors.all? { |e| e.message == "Invalid yield" }

        nodes = descendants(seen.value)
        raise GiveUp if nodes.any? { |x| (LEAVING - [Prism::YieldNode]).any? { |k| x.is_a?(k) } || x.is_a?(Prism::DefNode) || x.is_a?(Prism::ClassNode) || x.is_a?(Prism::ModuleNode) || x.is_a?(Prism::DefinedNode) }

        fresh = seen.value.locals - known
        made |= fresh
        known |= fresh
        line = one_line(t).strip
        line.empty? ? "nil" : line
      end
      # 名前だけの呼び出しが、ほかの eval の作る変数を読んでしまわないか
      raise GiveUp if made.any? && texts.size > 1 && texts.each_with_index.any? { |t, i| made.any? { |x| t.match?(/\b#{x}\b/) && !texts.take(i + 1).any? { |u| u.match?(/\b#{x}\s*=(?!=)/) } } }
      raise GiveUp if made.any? && !once_each?

      [bodies, made]
    end

    # eval が、どれも1度だけ、書いた順に動くか
    def once_each?
      @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :eval }.all? { |n| enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode, Prism::ClassNode, Prism::ModuleNode).nil? }
    end
  end
end
