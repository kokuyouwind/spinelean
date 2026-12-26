# frozen_string_literal: true

require "prism"

module SourceRewrite
  # LocalJumpError を受け取りうる rescue のあるファイルの、proc の `return` と `break`（docs/decisions/2026-12-25-block-passing.md）。
  # 戻る先が残っているかを変数に持ち、残っていなければ、その場で LocalJumpError を投げる。
  #
  #   def f = proc { return 1 }     def f; live = true; begin; proc { if live then return 1 else raise(LocalJumpError, …) end }; ensure; live = false; end; end
  #   keep { break 5 }              (live = true; begin; keep { if live then break 5 else raise(LocalJumpError, …) end }; ensure; live = false; end)
  #   proc { break 5 }              proc { raise(LocalJumpError, …) }
  #
  # 意味論は、戻る先のない `return`・`break` をトップレベルで LocalJumpError に読み替えるので、途中に受け取る rescue があると対象外で止まる。
  # 書き換えの後は、伝わる `return`・`break` にはいつも戻る先があるので、harness/ast.rb は、どの rescue もそれを通すと読む（LIVE が目印）。
  class ProcJumpPass < Pass
    LIVE = "#{PREFIX}home_on"
    CAUGHT = %w[Exception StandardError LocalJumpError].freeze
    LAMBDAS = %i[lambda define_method define_singleton_method].freeze
    # 投げる例外が持たないものと、文面の外から変数や引数の形を見るもの
    ASKED = /\b(?:exit_value|reason|parameters|eval|binding)\b/n
    # ブロックを、呼び出しが終わるまでにしか動かさない組み込みのメソッド
    WALKS = %i[each each_with_index each_with_object each_pair each_key each_value each_char each_byte each_line each_slice each_cons each_index each_entry
               reverse_each map flat_map collect select filter reject find detect find_index index any? all? none? one? count sum inject reduce
               times upto downto step loop tap then catch sort_by min_by max_by group_by partition zip filter_map fetch].freeze

    # そのまま読めても、受け取る rescue で止まりそうなファイルか（harness/ast.rb の read_first）
    def self.better?(source) = source.b.match?(/\brescue\b/n) && source.b.match?(/\b(?:break|return)\b/n) && new(source, Prism.parse(source).value, nil).jumps?

    def jumps?
      catches? && !code.match?(ASKED) && sites.any? && @nodes.of(Prism::DefNode, Prism::SymbolNode).none? { |n| (n.is_a?(Prism::DefNode) && n.name == :raise) || (n.is_a?(Prism::SymbolNode) && n.unescaped == "raise") }
    rescue GiveUp
      false
    end

    private

    def plan
      return unless jumps?

      names = {}.compare_by_identity
      sites.each do |jump, home|
        live = home && (names[home] ||= "#{LIVE}#{@counter.n += 1}")
        message = jump.is_a?(Prism::BreakNode) ? "break from proc-closure" : "unexpected return"
        @edits[jump] = lambda do
          value = jump.arguments ? "(#{jump.arguments.arguments.size == 1 ? text(jump.arguments.arguments[0]) : "[#{render_list(jump)}]"}); " : ""
          gone = "#{value}raise(LocalJumpError, \"#{message}\")"
          live ? "if #{live} then #{inner(jump)} else #{gone} end" : "(#{gone})"
        end
      end
      names.each { |home, live| keep(home, live) }
    rescue GiveUp
      @edits.clear
    end

    def render_list(jump) = inner(jump.arguments)

    # home（def・lambda の本体か、ブロックを渡した呼び出し）が動いている間だけ live を真にする
    def keep(home, live)
      wrap = ->(t) { "#{live} = true; begin; #{t.dup.force_encoding(@enc)}; ensure; #{live} = false; end" }
      return @edits[home] = -> { "(#{wrap[inner(home)]})" } if home.is_a?(Prism::CallNode)

      body = home.body
      raise GiveUp if heredocs_in?(body)

      if body.is_a?(Prism::BeginNode) && body.begin_keyword_loc.nil?
        # この BeginNode の範囲は、`def` か `{`・`do` から `end` まで
        from = body.compact_child_nodes.map { _1.location.start_offset }.min
        head = [body.location.start_offset, from].min
        @edits[body] = lambda do
          kept = render(from, body.end_keyword_loc.start_offset, body.compact_child_nodes)
          "#{@src.byteslice(head, from - head)}#{wrap["begin; #{kept} end"]}; end"
        end
      else
        one_line = home.is_a?(Prism::DefNode) && home.equal_loc
        @edits[body] = -> { one_line ? "(#{wrap[inner(body)]})" : wrap[inner(body)] }
      end
    end

    # LocalJumpError を受け取りうる rescue があるか
    def catches?
      @nodes.of(Prism::RescueModifierNode, Prism::RescueNode).any? do |n|
        n.is_a?(Prism::RescueModifierNode) ||
          (n.is_a?(Prism::RescueNode) && (n.exceptions.empty? || n.exceptions.any? { |e| !e.is_a?(Prism::ConstantReadNode) || CAUGHT.include?(e.name.to_s) }))
      end
    end

    # 値になりうるブロックの中の `return`・`break` と、その戻る先（なければ nil）
    def sites
      @sites ||= @nodes.of(Prism::ReturnNode, Prism::BreakNode).filter_map do |n|
        case n
        when Prism::ReturnNode then return_site(n)
        when Prism::BreakNode then break_site(n)
        end
      end
    end

    def return_site(n)
      kept = false
      up = @parent[n]
      until up.nil? || up.is_a?(Prism::DefNode) || up.is_a?(Prism::LambdaNode)
        return nil if up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode) || up.is_a?(Prism::SingletonClassNode)

        if up.is_a?(Prism::BlockNode)
          call = @parent[up]
          if call.is_a?(Prism::CallNode) && LAMBDAS.include?(call.name)
            raise GiveUp if kept && call.name != :lambda
            break
          end

          kept ||= stored?(call)
        end
        up = @parent[up]
      end
      return nil unless up && kept
      # 既定の引数の中は、戻る先が残っているかの変数を用意する本体より前に動く
      raise GiveUp unless up.body && n.location.start_offset.between?(up.body.location.start_offset, up.body.location.end_offset)

      [n, up]
    end

    def break_site(n)
      up = @parent[n]
      up = @parent[up] until up.nil? || RedoPass::LOOPS.any? { up.is_a?(_1) } || [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode].any? { up.is_a?(_1) }
      return nil unless up.is_a?(Prism::BlockNode)

      call = @parent[up]
      return nil if !stored?(call) || (call.is_a?(Prism::CallNode) && LAMBDAS.include?(call.name))
      raise GiveUp unless call.is_a?(Prism::CallNode) && !heredocs_in?(call)

      return [n, nil] if literal_proc?(call)
      # 同じ場所を同じ変数のまま何度も通ると、前の回の戻る先と見分けられない
      raise GiveUp if repeated?(call)

      [n, call]
    end

    def repeated?(call)
      up = enclosing(call, Prism::WhileNode, Prism::UntilNode, Prism::ForNode, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode)
      [Prism::WhileNode, Prism::UntilNode, Prism::ForNode].any? { |k| up.is_a?(k) } || code.match?(/\b(?:retry|redo)\b/n)
    end

    def literal_proc?(call) = (call.receiver.nil? && call.name == :proc) || (call.name == :new && call.receiver.is_a?(Prism::ConstantReadNode) && call.receiver.name == :Proc)

    # call に渡したブロックが、呼び出しの後まで残りうるか
    def stored?(call)
      return true unless call.is_a?(Prism::CallNode)
      # 別の流れで動くブロックからは、戻る先が残っていても戻れない
      raise GiveUp if call.name == :new && call.receiver.is_a?(Prism::ConstantReadNode) && %i[Thread Fiber Enumerator Ractor].include?(call.receiver.name)

      @defs ||= @nodes.grep(Prism::DefNode).group_by(&:name)
      return true if renamed?(call.name)

      ds = @defs[call.name]
      return !WALKS.include?(call.name) if ds.nil?

      ds.any? { |d| d.parameters&.block || d.parameters&.keyword_rest.is_a?(Prism::ForwardingParameterNode) || yields_later?(d) }
    end

    # `def` のほかの書き方（alias・define_method・method_missing など）で、name の中身が決まりうるか
    def renamed?(name)
      @renamed ||= @nodes.flat_map do |n|
        case n
        when Prism::AliasMethodNode then [n.new_name.is_a?(Prism::SymbolNode) ? n.new_name.unescaped.to_sym : :*]
        when Prism::DefNode then n.name == :method_missing ? [:*] : []
        when Prism::CallNode
          next [] unless %i[alias_method define_method define_singleton_method def_delegator def_delegators].include?(n.name)

          as = n.arguments&.arguments || []
          as = as[0, 1] unless n.name.start_with?("def_")
          as.map { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) ? a.unescaped.to_sym : :* }
        else []
        end
      end.uniq
      @renamed.include?(:*) || @renamed.include?(name)
    end

    # 渡されたブロックを、d が終わった後に動きうるブロックの中から yield で呼ぶか
    def yields_later?(d)
      (@later ||= {}.compare_by_identity)[d] ||= [descendants(d).grep(Prism::YieldNode).any? do |y|
        up = @parent[y]
        up = @parent[up] until up.equal?(d) || up.is_a?(Prism::LambdaNode) || (up.is_a?(Prism::BlockNode) && (call = @parent[up]) && !(call.is_a?(Prism::CallNode) && walks?(call)))
        !up.equal?(d)
      end]
      @later[d][0]
    end

    def walks?(call) = WALKS.include?(call.name) && !@defs.key?(call.name) && !renamed?(call.name)
  end
end
