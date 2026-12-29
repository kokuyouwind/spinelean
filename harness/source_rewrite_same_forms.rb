# frozen_string_literal: true

module SourceRewrite
  # 同じに動く、読める書き方があるもの（docs/decisions/2026-12-25-fixed-code.md）。
  #
  #   Proc.new(&b)・proc(&b)      (b || raise(ArgumentError, "…"))     b は、囲む def の `&b`
  #   class C; def C.f            class C; def self.f
  #   Thread::Mutex               Mutex
  #   GC.stress = true            nil                                  値を使わない文
  #   /a#{x}/o                    ($__sr_1 ||= /a#{x}/)
  #   if a..b                     if (…)                               動いている間かどうかを変数で覚える
  #   def self.f = superclass     def self.f = self.superclass
  #   class C < Object            class C
  #   raise String.new("x")       raise "#{String.new("x")}"           作ったばかりの文字列は、ほかから見えない
  class SameFormPass < Pass
    SYNC = %i[Mutex Queue SizedQueue ConditionVariable].freeze
    CONSTANT_DEFINITIONS = [Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode, Prism::ConstantPathWriteNode, Prism::ConstantTargetNode].freeze

    private

    def plan
      @nodes.of(Prism::ClassNode, Prism::CallNode, Prism::DefNode, Prism::ConstantPathNode, Prism::InterpolatedRegularExpressionNode, Prism::FlipFlopNode).each do |n|
        case n
        when Prism::ClassNode then n.superclass.is_a?(Prism::ParenthesesNode) ? bare_superclass(n) : plain_class(n)
        when Prism::CallNode
          case n.name
          when :stress= then stress(n)
          when :superclass then own_superclass(n)
          when :raise then fresh_message(n)
          else block_value(n)
          end
        when Prism::DefNode then n.receiver.is_a?(Prism::ParenthesesNode) ? bare_receiver(n) : own_class(n)
        when Prism::ConstantPathNode then sync(n)
        when Prism::InterpolatedRegularExpressionNode then once(n) if n.once?
        when Prism::FlipFlopNode then flip_flop(n)
        end
      end
    end

    # `class C < (B)` は `class C < B`
    def bare_superclass(c)
      up = c.superclass
      up = up.body.body[0] while up.is_a?(Prism::ParenthesesNode) && up.body.is_a?(Prism::StatementsNode) && up.body.body.size == 1
      return unless (up.is_a?(Prism::ConstantReadNode) || up.is_a?(Prism::ConstantPathNode)) && !c.superclass.slice.include?("\n")

      @edits[c.superclass] = -> { " #{text(up)}" }
    end

    # `def (x).f` は `def x.f`
    def bare_receiver(d)
      r = d.receiver
      r = r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1 ? r.body.body[0] : r.body while r.is_a?(Prism::ParenthesesNode)
      return unless [Prism::SelfNode, Prism::ConstantReadNode, Prism::LocalVariableReadNode].any? { r.is_a?(_1) } && !d.receiver.slice.include?("\n")

      @edits[d.receiver] = -> { r.slice.b }
    end

    # 開き直さないクラスの `< Object`
    def plain_class(c)
      return unless c.superclass.is_a?(Prism::ConstantReadNode) && c.superclass.name == :Object && !defines?(:Object) && !CORE_NAMES.include?(c.name)
      return if @nodes.grep(Prism::ClassNode).count { |x| x.name == c.name } > 1 || @nodes.any? { |x| x.class.name.match?(/ConstantW|Constant(?:Or|And|Operator)W|ConstantT/) && x.name == c.name } || code.match?(/\bconst_set\b/n)

      from = c.constant_path.location.end_offset
      to = c.superclass.location.end_offset
      @edits[c] = -> { render(c.location.start_offset, from, [c.constant_path]) + "\n" * @src.byteslice(from...to).count("\n") + render(to, c.location.end_offset, [c.body].compact) }
    end

    def fresh_message(n)
      as = n.arguments&.arguments || []
      return unless n.receiver.nil? && (1..2).cover?(as.size) && (x = as.last).is_a?(Prism::CallNode) && x.name == :new && x.receiver.is_a?(Prism::ConstantReadNode) && x.receiver.name == :String && !defines?(:String) && x.block.nil? && !method_names.include?(:raise)
      return if heredocs_in?(n) || (x.arguments&.arguments || []).any? { |a| !a.is_a?(Prism::StringNode) && !a.is_a?(Prism::InterpolatedStringNode) }

      @edits[x] = -> { "\"\#{".b + inner(x) + "}\"".b }
    end

    # クラスの本体か、クラスの関数の中の、受け手のない `superclass`
    def own_superclass(n)
      return if n.receiver || n.arguments || n.block || method_names.include?(:superclass) || code.match?(/\binstance_(?:eval|exec)\b/n)

      d = enclosing(n, Prism::DefNode)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      return unless c.is_a?(Prism::ClassNode) && (d.nil? || d.location.start_offset < c.location.start_offset || d.receiver.is_a?(Prism::SelfNode))

      @edits[n] = -> { "self.superclass" }
    end

    def block_value(n)
      return unless n.block.is_a?(Prism::BlockArgumentNode) && n.arguments.nil? && (n.name == :proc && n.receiver.nil? || n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Proc)
      return if method_names.intersect?(%i[proc raise]) || defines?(:Proc)

      b = n.block.expression
      return unless b.is_a?(Prism::LocalVariableReadNode)

      d = enclosing(n, Prism::DefNode)
      return unless d&.parameters&.block.is_a?(Prism::BlockParameterNode) && d.parameters.block.name == b.name && bindings(b).size == 1

      # 値を使わなければ、ブロックがあるかだけを見る
      unused = @parent[n].is_a?(Prism::StatementsNode) && (!@parent[n].body.last.equal?(n) || @parent[@parent[n]].is_a?(Prism::EnsureNode)) && enclosing(n, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode).equal?(d) || discarded_times?(n, d)
      return @edits[n] = -> { "(block_given? || raise(ArgumentError, \"tried to create Proc object without a block\"))" } if unused

      @edits[n] = -> { "(#{b.name} || raise(ArgumentError, \"tried to create Proc object without a block\"))" }
    end

    # `1.times { proc(&b) }` の本体の最後か。times はブロックの値を使わない
    def discarded_times?(n, d)
      return false if @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |x| x.is_a?(Prism::DefNode) && x.name == :times || x.is_a?(Prism::SymbolNode) && x.unescaped == "times" }

      list = @parent[n]
      b = @parent[list]
      list.is_a?(Prism::StatementsNode) && b.is_a?(Prism::BlockNode) && @parent[b].is_a?(Prism::CallNode) && @parent[b].name == :times && @parent[b].receiver.is_a?(Prism::IntegerNode) && enclosing(b, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode).equal?(d)
    end

    def defines?(name) = @nodes.any? { |n| CONSTANT_DEFINITIONS.any? { |k| n.is_a?(k) } && (n.respond_to?(:name) ? n.name : n.target.name) == name }

    # `class C` の本体に直接書いた `def C.f`
    def own_class(d)
      return unless d.receiver.is_a?(Prism::ConstantReadNode)

      c = @parent[@parent[d]]
      return unless (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.constant_path.is_a?(Prism::ConstantReadNode) && c.name == d.receiver.name
      return if @nodes.count { |n| CONSTANT_DEFINITIONS.any? { |k| n.is_a?(k) } && (n.respond_to?(:name) ? n.name : n.target.name) == c.name && !(n.class == c.class && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?) }.positive?

      @edits[d.receiver] = -> { "self" }
    end

    def sync(n)
      return unless n.parent.is_a?(Prism::ConstantReadNode) && n.parent.name == :Thread && SYNC.include?(n.name) && !defines?(n.name) && !defines?(:Thread)
      return if @parent[n].is_a?(Prism::ConstantPathNode) || CONSTANT_DEFINITIONS.any? { @parent[n].is_a?(_1) } && @parent[n].respond_to?(:constant_path)

      @edits[n] = -> { n.name.to_s }
    end

    # ごみ集めの時期は、値に出ない
    def stress(n)
      return unless n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :GC && !defines?(:GC) && !method_names.include?(:stress=) && constant?(n.arguments.arguments[0])
      return unless @parent[n].is_a?(Prism::StatementsNode) && (!@parent[n].body.last.equal?(n) || @parent[@parent[n]].is_a?(Prism::ProgramNode))

      @edits[n] = -> { "nil" }
    end

    # `/…/o` は、書いた場所ごとに、はじめの1度だけ作る
    def once(n)
      x = "$#{temp}"
      close = n.closing_loc
      @edits[n] = -> { "(#{x} ||= #{render(n.location.start_offset, close.start_offset, n.parts)}#{close.slice.delete("o")})" }
    end

    # 条件の `a..b`。始まってから終わるまで真。覚える変数は、書いたメソッドのもの（ブロックの中からも同じもの）
    def flip_flop(n)
      # 数のリテラルの端は、`$.` と比べる
      return if n.left.nil? || n.right.nil? || [n.left, n.right].any?(Prism::IntegerNode)

      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      return if d && (!d.is_a?(Prism::DefNode) || !enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).equal?(d))

      x = d ? temp : "$#{temp}"
      @edits[n] = lambda do
        a, b = text(n.left), text(n.right)
        # 終わりの条件が例外を出しても、始まったことは残る
        start = n.exclude_end? ? "true" : "true; #{x} = !(#{b})"
        "(#{d ? "(#{x} = #{x})" : x} ? (#{x} = !(#{b}); true) : ((#{a}) ? (#{x} = #{start}; true) : false))"
      end
    end
  end
end
