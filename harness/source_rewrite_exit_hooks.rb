# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # `at_exit { … }` と `END { … }`（docs/decisions/2026-12-25-exit-hooks.md）。ブロックをグローバル変数の配列にためて、
  # トップレベルの文を、終わるときにためたブロックを新しい順に呼ぶ `begin … ensure … end` に入れる。
  #
  #   at_exit { puts "bye" }        $__sr_1.push(proc { puts "bye" })
  #   puts "hi"                     begin; puts "hi"; ensure; __sr_run_hooks; end
  #
  # クラスと def の文は `begin` に入れられないので、その前で区切り、区切った並びは例外が出たときだけブロックを呼んで投げ直す。
  # ブロックの中の例外は、残りのブロックを呼んだ後の `$!` になり、最後の例外でプログラムが終わる。
  class ExitHookPass < Pass
    include Prelude

    # `ensure` を動かさずに終わるものと、終わり方がほかのスレッド・プロセスで決まるもの
    HIDDEN = /\b(?:exit!|fork|exec|trap|Thread|Process|Ractor|Signal|ObjectSpace|caller|caller_locations|backtrace|__method__|binding|eval|autoload)(?!\w)|\$@/n
    DEFINITIONS = [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::PreExecutionNode, Prism::AliasMethodNode, Prism::AliasGlobalVariableNode, Prism::UndefNode].freeze
    LEAVING = [Prism::ReturnNode, Prism::BreakNode, Prism::RedoNode, Prism::YieldNode].freeze

    private

    def plan
      hooks = @nodes.of(Prism::CallNode, Prism::PostExecutionNode).select { |n| hook?(n) || n.is_a?(Prism::PostExecutionNode) }
      return if hooks.empty? || code.match?(HIDDEN) || helpers_redefined?
      return if method_names.intersect?(%i[at_exit proc push pop]) || @nodes.any?(Prism::PreExecutionNode)
      # クラスの文は `begin` に入れられないので、その中の例外では、ためたブロックを呼べない
      return unless @root.statements.body.all? { |s| !definition?(s) || s.location.end_offset < hooks[0].location.start_offset || safe?(s) }
      return unless hooks.all? { |n| hook?(n) ? pushed?(n) : @parent[@parent[n]].is_a?(Prism::ProgramNode) && stays?(n.statements) }
      # ブロックの中で rescue を通ると、CRuby の `$!` は、終わらせた例外でなく nil に戻る
      return if code.match?(/\$!|\bcause\b/n) && @nodes.of(Prism::RescueNode, Prism::RescueModifierNode).any? { |n| (n.is_a?(Prism::RescueNode) || n.is_a?(Prism::RescueModifierNode)) && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::PostExecutionNode) }
      # トップレベルの return は、`ensure` の中からは別の意味になる
      return if @nodes.grep(Prism::ReturnNode).any? { |n| enclosing(n, Prism::DefNode, Prism::LambdaNode).nil? }

      @list = "$#{temp}"
      @run = "#{PREFIX}run_hooks"
      hooks.each { |n| n.is_a?(Prism::PostExecutionNode) ? post(n) : push(n) }
      wrap
      prepend_definitions { "#{@list} = []; def #{@run}; h = #{@list}.pop; unless h.nil?; begin; h.call; ensure; #{@run}; end; end; nil; end;" }
    end

    def hook?(n) = n.is_a?(Prism::CallNode) && n.name == :at_exit && n.receiver.nil? && n.arguments.nil?

    def pushed?(n)
      return false if enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode)&.then { !_1.is_a?(Prism::DefNode) }

      case n.block
      when Prism::BlockNode then n.block.parameters.nil? && stays?(n.block.body)
      when Prism::BlockArgumentNode then n.block.expression.is_a?(Prism::LocalVariableReadNode) && made_proc?(n.block.expression)
      else false
      end
    end

    # 変数に入れる値が、書いた proc か lambda だけか
    def made_proc?(r)
      bs = bindings(r)
      bs&.size == 1 && bs[0].is_a?(Prism::LocalVariableWriteNode) && ((v = bs[0].value).is_a?(Prism::LambdaNode) || v.is_a?(Prism::CallNode) && v.receiver.nil? && %i[proc lambda].include?(v.name) && v.block.is_a?(Prism::BlockNode))
    end

    # ブロックの途中で外に出ないか
    def stays?(body)
      body.nil? || body.is_a?(Prism::StatementsNode) && descendants(body).none? { |x| LEAVING.any? { |k| x.is_a?(k) } }
    end

    def push(n)
      used = !@parent[n].is_a?(Prism::StatementsNode) || !@parent[@parent[n]].is_a?(Prism::ProgramNode)
      @edits[n] = lambda do
        b = n.block.is_a?(Prism::BlockNode) ? "proc #{text(n.block)}" : text(n.block.expression)
        x = temp
        used ? "(#{x} = #{b}; #{@list}.push(#{x}); #{x})" : "#{@list}.push(#{b})"
      end
    end

    def post(n)
      @edits[n] = -> { "#{@list}.push(proc { #{n.statements ? render(n.opening_loc.end_offset, n.closing_loc.start_offset, [n.statements]) : "nil"} })".b }
    end

    # トップレベルの、定義でない文の並びを `begin` に入れる
    def wrap
      runs = @root.statements.body.chunk_while { |a, b| definition?(a) == definition?(b) }.reject { |r| definition?(r[0]) }
      # 終わりが定義なら、ブロックを呼ぶのはその後
      ending = @root.statements.body.last
      around(ending, "", "; #{@run}") if definition?(ending)
      runs.each do |r|
        first, last = r[0], r[-1]
        tail = r[-1].equal?(ending) ? "ensure; #{@run}; end" : "rescue Exception; #{@run}; raise; end"
        around(first, "begin; ", "")
        around(last, "", "; #{tail}")
      end
    end

    def around(n, before, after)
      was = @edits[n]
      @edits[n] = -> { before.b + with_lines(n, was ? instance_exec(&was) : inner(n)) + after.b }
    end

    # 例外を出しえない定義か。定数の値は、リテラルだけ
    def safe?(n)
      return true if n.is_a?(Prism::DefNode)
      return constant?(n.value) && descendants(n.value).none? { |x| x.is_a?(Prism::ConstantReadNode) || x.is_a?(Prism::ConstantPathNode) } if n.is_a?(Prism::ConstantWriteNode) && !record_made?(n)

      quiet?(n) && n.compact_child_nodes.all? { |c| safe?(c) }
    end

    def definition?(n) = DEFINITIONS.any? { n.is_a?(_1) } || record_made?(n) || n.is_a?(Prism::CallNode) && n.receiver.nil? && DEFINING.include?(n.name)

    # `P = Struct.new(:a) { def f … }`。トップレベルの文のままでないと読めない
    def record_made?(n)
      return false unless n.is_a?(Prism::ConstantWriteNode) && n.value.is_a?(Prism::CallNode) && record?(n.value)

      b = n.value.block
      b.nil? || b.is_a?(Prism::BlockNode) && (b.body.nil? || b.body.is_a?(Prism::StatementsNode) && b.body.body.all?(Prism::DefNode))
    end

    # `Struct.new(…)` と `Data.define(…)`
    def record?(n) = n.receiver.is_a?(Prism::ConstantReadNode) && [%i[Struct new], %i[Data define]].include?([n.receiver.name, n.name])
  end
end
