# frozen_string_literal: true

module SourceRewrite
  # Fiber の本体から呼ぶ、自分のメソッドの中の `Fiber.yield`（docs/decisions/2026-12-25-fiber-control.md）。
  # FiberPass は本体に直接書いてある `Fiber.yield` のところでだけ区切れるので、呼び出しをメソッドの本体に置き換える。
  # 呼び先が文面から1つに決まる、`self` の同じ呼び出しだけ。
  class FiberInlinePass < Pass
    # 本体の中にあってよい、ブロックを後まで持たない呼び出し。後まで残るブロックは、呼び出しごとに新しいはずの変数を分け合ってしまう
    PASSING = %i[loop times each each_with_index each_with_object upto downto step each_char each_key each_value each_pair map flat_map select filter reject find
                 inject reduce sum all? any? none? tap then].freeze
    REFUSED = [Prism::ReturnNode, Prism::YieldNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode,
               Prism::SingletonClassNode, Prism::ImplicitNode, Prism::MatchWriteNode, Prism::RedoNode, Prism::BlockArgumentNode, Prism::NumberedParametersNode,
               Prism::ItParametersNode, Prism::ForNode, Prism::DefinedNode].freeze

    private

    def plan
      return unless code.match?(/\bFiber\b/n) && !code.match?(/\b(?:block_given\?|binding|__method__|__callee__|local_variables|define_method|method_missing|instance_eval|class_eval|caller|refine|prepend|alias)\b/n)

      @defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      attrs = @nodes.grep(Prism::SymbolNode).map(&:unescaped)
      @nodes.grep(Prism::CallNode).each do |c|
        next unless @defs[c.name]&.size == 1 && (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode)) && c.block.nil? && !c.safe_navigation?

        d = @defs[c.name][0]
        next if attrs.include?(d.name.to_s) || !(in_fiber?(c) || (by = enclosing(c, Prism::DefNode)) && simple?(by)) || !simple?(d) || !same_self?(c, d) || !defined_before?(c, d) || (args = c.arguments&.arguments || []).size != requireds(d).size
        next if args.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

        @edits[c] = -> { inlined(d, args) }
      end
    end

    # c が動くとき、d の定義が済んでいるか。c がメソッドの中にあれば、d より前の文が、このファイルのメソッドを呼んでいないこと
    def defined_before?(c, d)
      made = statement_of(d)
      return true if enclosing(c, Prism::DefNode).nil? && statement_of(c).location.start_offset > made.location.start_offset

      @root.statements.body.take_while { |s| !s.equal?(made) }.all? do |s|
        [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode].any? { |k| s.is_a?(k) } || [s, *descendants(s)].none? { |x| x.is_a?(Prism::CallNode) && @defs.key?(x.name) }
      end
    end

    # n を含む、いちばん外側の文
    def statement_of(n) = @root.statements.body.find { |s| s.location.start_offset <= n.location.start_offset && n.location.end_offset <= s.location.end_offset }

    def requireds(d) = d.parameters&.requireds || []

    # c がいちばん内側の `Fiber.new { … }` に、ブロックだけをはさんで入っているか
    def in_fiber?(c)
      b = c
      while (b = enclosing(b, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode)).is_a?(Prism::BlockNode)
        call = @parent[b]
        return true if fiber_call?(call, :new)
      end
      false
    end

    def fiber_call?(n, name) = n.is_a?(Prism::CallNode) && n.name == name && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Fiber

    # 置き換えてよいメソッドか。中で呼ぶメソッドが Fiber.yield を持つ形も見る
    def simple?(d)
      @simple ||= {}.compare_by_identity
      return @simple[d] if @simple.key?(d)

      # 自分に戻ってくる呼び出しは、置き換えが終わらない
      @simple[d] = false
      @simple[d] = plain?(d)
    end

    def plain?(d)
      ps = d.parameters
      return false unless d.receiver.nil? && d.body && (ps.nil? || ps.compact_child_nodes.all?(Prism::RequiredParameterNode))

      inner = [d.body, *descendants(d.body)]
      inner.any? { |x| fiber_call?(x, :yield) || (x.is_a?(Prism::CallNode) && x.receiver.nil? && @defs[x.name]&.size == 1 && simple?(@defs[x.name][0])) } && inner.none? do |x|
        REFUSED.any? { |k| x.is_a?(k) } || heredoc?(x) || (x.is_a?(Prism::CallNode) && (x.name == d.name || (x.block && (!PASSING.include?(x.name) || @defs.key?(x.name)))))
      end
    end

    def heredoc?(x) = x.respond_to?(:opening_loc) && x.opening_loc&.slice&.start_with?("<<")

    # どちらも同じクラス（かトップレベル）の、インスタンスのメソッドの中か
    def same_self?(c, d)
      home = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      return false unless @parent[d].equal?(home&.body || @root.statements)
      return true if home.nil? && !defines_elsewhere?(d.name)

      by = enclosing(c, Prism::DefNode)
      home.is_a?(Prism::ClassNode) && by&.receiver.nil? && by && @parent[by].equal?(home.body)
    end

    # トップレベルのメソッドは、同じ名前の組み込みのメソッドを持つ self では呼ばれない
    def defines_elsewhere?(name) = [Integer, Float, String, Array, Hash, Range, Struct, Comparable, Enumerable, Module].any? { |k| k.instance_methods.include?(name) && !Object.method_defined?(name) }

    def inlined(d, args)
      # 互いに呼び合うメソッドは、置き換えが終わらない
      raise GiveUp if (@open ||= []).any? { |x| x.equal?(d) }

      mark = "#{temp}_"
      # `go(go(3))` の中の go も、同じ def の変数の名前を替える。先に作る
      args = args.map { |a| text(a) }
      names = d.locals
      nodes = descendants(d.body)
      nodes.each do |x|
        next unless x.respond_to?(:depth) && x.respond_to?(:name) && x.class.name.include?("LocalVariable") && names.include?(x.name) && variable_home(x).equal?(d)

        kept = @edits[x]
        raise GiveUp if kept

        @edits[x] = x.class.name.match?(/LocalVariable\w*WriteNode/) ? -> { mark.b + x.name.to_s.b + render(x.name_loc.end_offset, x.location.end_offset, x.compact_child_nodes) } : -> { mark.b + x.name.to_s.b }
      end
      params = requireds(d).map(&:name)
      start = params.zip(args).map { |x, a| "#{mark}#{x} = ".b + a + "; ".b } + (names - params).map { |x| "#{mark}#{x} = nil; ".b }
      @open << d
      out = "(".b + start.join.b + body_text(d.body) + ")".b
      @open.pop
      raise GiveUp if Prism.parse(one_line(out).dup.force_encoding(@enc), scopes: [[]]).errors.any? { |e| !e.message.start_with?("Invalid") }

      # 2度目の置き換えは別の名前にする
      nodes.each { |x| @edits.delete(x) if x.respond_to?(:depth) }
      one_line(out)
    end

    def body_text(b)
      return inner(b) unless b.is_a?(Prism::BeginNode) && b.begin_keyword_loc.nil?

      parts = [b.statements, b.rescue_clause, b.else_clause, b.ensure_clause].compact
      "begin; ".b + render(parts[0].location.start_offset, b.end_keyword_loc.start_offset, parts) + " end".b
    end

    def variable_home(x)
      s = x
      (x.depth + 1).times { s = enclosing(s, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode) }
      s
    end
  end
end
