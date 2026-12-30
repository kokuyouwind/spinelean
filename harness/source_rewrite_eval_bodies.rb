# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # `class_eval`・`module_eval`・`class_exec` に渡した、文字列とブロックの本体を、クラスの本体の文にする
  # （docs/decisions/2026-12-25-packed-procs.md）。
  module EvalBodies
    include MethodTable

    NAMES = %i[class_eval module_eval class_exec module_exec].freeze
    # 書いた場所や、いまの変数の一覧を見せるもの
    HIDDEN = /\b(?:binding|local_variables|caller|caller_locations|backtrace|backtrace_locations|source_location|full_message|set_trace_func|TracePoint|Ractor|nesting|refine|using)\b/n
    FRAMES = [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ProgramNode].freeze

    # クラスの本体で、self の `instance_variable_set(:@x, v)` を `@x = v` にした文面。ほかは nil
    def own_ivar(n)
      as = arguments(n)
      return nil if @nodes.grep(Prism::DefNode).any? { |d| d.name == n.name }
      return nil unless as[0].is_a?(Prism::SymbolNode) && as[0].unescaped.match?(/\A@[A-Za-z_]\w*\z/) && n.block.nil? && as.none? { |a| a.is_a?(Prism::SplatNode) }

      case [n.name, as.size]
      when [:instance_variable_set, 2] then "(#{as[0].unescaped} = #{text(as[1])})"
      when [:instance_variable_get, 1] then as[0].unescaped
      end
    end

    # n より前に定義したクラスの種類。後で定義するクラスなら、n は NameError になる
    def defined_kind(r, n)
      places = (spaces[r.name] || []) + @nodes.grep(Prism::ConstantWriteNode).select { |w| w.name == r.name }
      raise GiveUp if places.any? && places.map { _1.location.start_offset }.min > n.location.start_offset

      kind_of(r.name)
    end

    # 1つ直すごとに読み直す。直せない形が残っても、直したところまでは使う
    def run
      return @src.dup.force_encoding(@enc) if !code.match?(/\b(?:class|module)_(?:eval|exec)\b/n) || code.match?(HIDDEN)
      return @src.dup.force_encoding(@enc) if @nodes.grep(Prism::DefNode).any? { |n| NAMES.include?(n.name) }

      lines = @src.count("\n")
      @skipped = 0
      while (n = @nodes.select { |c| target?(c) }[@skipped])
        out = begin
          @edits.clear
          replaced(n)
        rescue GiveUp
          @edits.clear
          as_instance_exec(n)
        end
        if out && out.count("\n") == lines && (r = Prism.parse(out.dup.force_encoding(@enc))).success?
          reload(out, r.value)
        else
          @skipped += 1
        end
      end
      @src.dup.force_encoding(@enc)
    end

    private

    def reload(out, root)
      skipped = @skipped
      initialize(out.dup.force_encoding(@enc), root, @counter)
      @code = @spaces = @bindings = nil
      @skipped = skipped
    end

    # 見えるもの（メソッド・定数・クラス変数）を作らないブロックなら、`K.class_eval { … }` は `K.instance_eval { … }` と同じ
    def as_instance_exec(n)
      r, b = n.receiver, n.block
      return unless b.is_a?(Prism::BlockNode) && (r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode)) && @nodes.any? { |x| space?(x) && x.name == r.name }
      return if code.match?(/\bdef\s+(?:self\.)?instance_(?:eval|exec)\b/n)
      return if descendants(b).any? do |x|
        case x
        when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::AliasMethodNode, Prism::UndefNode then true
        when Prism::CallNode then EvalBlockPass::MAKING.include?(x.name) || %i[send __send__ public_send method instance_method remove_method undef_method].include?(x.name)
        else x.class.name.match?(/::(?:Constant\w*(?:Write|Target)|ClassVariable)/)
        end
      end

      at = n.message_loc
      @src.byteslice(0, at.start_offset) + (%i[class_eval module_eval].include?(n.name) ? "instance_eval" : "instance_exec") + @src.byteslice(at.end_offset..)
    end

    # 文面の [from, to) を new に替える。改行が減った分は後ろに足す
    def splice(node, new)
      new = new.b
      new += "\n" * [node.slice.b.count("\n") - new.count("\n"), 0].max
      @src.byteslice(0, node.location.start_offset) + new + @src.byteslice(node.location.end_offset..)
    end

    def frame(n) = enclosing(n, *FRAMES)

    # `return`・`yield` が、d（def かブロック）を抜けるか、d に渡したブロックを呼ぶか。中の def や lambda、define_method のブロックの `return` は、そこだけを抜ける
    def exits?(n, d)
      up = frame(n)
      until up.equal?(d)
        return false if up.is_a?(Prism::DefNode)

        c = @parent[up]
        own = up.is_a?(Prism::LambdaNode) || (c.is_a?(Prism::CallNode) && (c.name == :define_method || (c.name == :lambda && c.receiver.nil?)))
        return false if n.is_a?(Prism::ReturnNode) && own

        up = frame(up)
      end
      true
    end

    def self_call?(n) = n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

    # n が動くときの self が、n を書いたクラスか。`base.class_eval do … end` の中は、書いた場所と違うクラス
    def own_body(n)
      up = frame(n)
      return [up, true] if up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode) || up.is_a?(Prism::SingletonClassNode)
      return nil unless up.is_a?(Prism::BlockNode)

      c = @parent[up]
      return [up, false] if c.is_a?(Prism::CallNode) && (NAMES.include?(c.name) || (c.receiver.is_a?(Prism::ConstantReadNode) && { new: %i[Class Module Struct], define: %i[Data] }[c.name]&.include?(c.receiver.name)))

      nil
    end

    # 名前 k の定数が、トップレベルのほかにもありうるか
    def scoped_constant?(k)
      @nodes.any? { |n| (n.is_a?(Prism::ConstantWriteNode) || space?(n)) && n.name == k && !top_write?(n) } || code.match?(/\bconst_set\b/n)
    end

    # node の中の、文字列のまま残る本体に、names のどれかが出てくるか。変数の名前を替えると、文字列の中の名前と合わなくなる
    def named_in_text?(node, names)
      texts = descendants(node).select { |x| x.is_a?(Prism::CallNode) && (NAMES + %i[eval instance_eval]).include?(x.name) && x.arguments }.flat_map { |x| descendants(x.arguments).grep(Prism::StringNode).map(&:unescaped) }
      texts.any? { |t| names.any? { |v| t.match?(/(?<!\w)#{Regexp.escape(v.to_s)}(?!\w)/) } }
    end
  end

  #   class_eval "def f = 1"                       class_eval do; def f = 1; end
  #   K.class_eval "X = 1"                         class K; X = 1; end
  #   class_eval <<-RUBY, __FILE__, __LINE__ + 1   class_eval "def #{n}; end"
  #     def #{n}; end
  #   RUBY
  class EvalTextPass < Pass
    include EvalBodies

    # `remove_method "x"` の例外の name は、文面のどこかに `x` という名前があるかで、String か Symbol になる
    def run
      return @src.dup.force_encoding(@enc) if @nodes.grep(Prism::CallNode).any? { |n| %i[remove_method undef_method].include?(n.name) && n.arguments&.arguments&.any?(Prism::StringNode) }

      super
    end

    private

    def target?(n)
      return false unless n.is_a?(Prism::CallNode) && %i[class_eval module_eval].include?(n.name) && n.block.nil? && !n.safe_navigation?

      t, file, line = arguments(n)
      return false unless arguments(n).size.between?(1, 3) && (t.is_a?(Prism::StringNode) || (t.is_a?(Prism::InterpolatedStringNode) && (heredoc?(t) || line)))

      (file.nil? || file.is_a?(Prism::StringNode) || file.is_a?(Prism::SourceFileNode)) && (line.nil? || !line_number(line).nil?)
    end

    def line_number(l)
      case l
      when Prism::IntegerNode then l.value
      when Prism::SourceLineNode then l.location.start_line
      when Prism::CallNode then l.name == :+ && l.receiver.is_a?(Prism::SourceLineNode) && arguments(l)[0].is_a?(Prism::IntegerNode) ? l.location.start_line + arguments(l)[0].value : nil
      end
    end

    def replaced(n)
      t = arguments(n)[0]
      first = arguments(n)[2] ? line_number(arguments(n)[2]) : 1
      t.is_a?(Prism::StringNode) ? plain(n, t, first) : pieces(n, t, first)
    end

    # ヒアドキュメントの本体を消してから、呼び出しを new に替える
    def swap(n, t, new)
      return splice(n, new) unless heredoc?(t)

      from = (t.is_a?(Prism::StringNode) ? t.content_loc : t.parts[0].location).start_offset
      from = @src.rindex("\n", from - 1) + 1
      to = t.closing_loc.end_offset
      at = n.location
      raise GiveUp if from < at.end_offset || descendants(n).any? { |x| !x.equal?(t) && heredoc?(x) }

      gone = @src.byteslice(from, to - from).count("\n")
      @src.byteslice(0, at.start_offset) + new.b + @src.byteslice(at.end_offset, from - at.end_offset) + "\n" * gone + @src.byteslice(to..)
    end

    # 式展開のある文字列を、1行の `"…"` にする
    def pieces(n, t, first)
      line = first
      marks = 0
      out = t.parts.map do |x|
        case x
        when Prism::StringNode
          s = x.unescaped.b.gsub(/\b__LINE__\b/n) { marks += 1; (line + Regexp.last_match.pre_match.count("\n")).to_s }
          line += x.unescaped.count("\n")
          s.dup.force_encoding(@enc).dump[1..-2].b
        when Prism::EmbeddedStatementsNode then x.slice.include?("\n") ? raise(GiveUp) : x.slice.b
        else raise GiveUp
        end
      end
      check = t.parts.map { |x| x.is_a?(Prism::StringNode) ? x.unescaped : "x" }.join
      raise GiveUp if check.include?("__FILE__") || Prism.parse(check).value.then { |r| descendants(r).grep(Prism::SourceLineNode).size } != marks

      recv = n.receiver ? "#{n.receiver.slice}." : ""
      swap(n, t, "#{recv}#{n.name}(\"#{out.join}\")".b)
    end

    def plain(n, t, first)
      names = visible(n)
      body = read(t.unescaped, names, first)
      # 文字列からは、後で代入する変数も見える
      raise GiveUp unless body[:used].all? { |v| introduced?(v, n) }
      raise GiveUp if body[:text].empty?

      if (r = n.receiver) && constant_name?(r) && statement_at_top?(n)
        kind = r.is_a?(Prism::ConstantReadNode) ? defined_kind(r, n) : path_kind(r)
        raise GiveUp if kind.nil? || body[:used].any?

        return swap(n, t, "#{kind} #{r.slice}; #{body[:text]}; end")
      end
      # `each` や関数の中のものは、DefineMethodPass が並べる
      _, own = own_body(n) || raise(GiveUp) if self_call?(n)
      raise GiveUp unless own || body[:constants].none? { |c| c.is_a?(Symbol) ? scoped_constant?(c) : true }

      swap(n, t, "#{"#{n.receiver.slice}." if n.receiver}#{n.name} do; #{body[:text]}; end")
    end

    def constant_name?(r) = r.is_a?(Prism::ConstantReadNode) || (r.is_a?(Prism::ConstantPathNode) && (r.parent.nil? || constant_name?(r.parent)))

    def path_kind(r) = @nodes.find { |x| space?(x) && x.constant_path.slice == r.slice && x.location.end_offset <= r.location.start_offset }.then { |x| x && (x.is_a?(Prism::ClassNode) ? :class : :module) }

    def statement_at_top?(n) = @parent[n].is_a?(Prism::StatementsNode) && @parent[@parent[n]].is_a?(Prism::ProgramNode)

    # n から見える変数の名前
    def visible(n)
      up = frame(n)
      names = []
      loop do
        names |= up.locals
        return names unless up.is_a?(Prism::BlockNode) || up.is_a?(Prism::LambdaNode)

        up = frame(up)
      end
    end

    def introduced?(name, n)
      @nodes.any? { |x| x.location.start_offset < n.location.start_offset && x.respond_to?(:name) && x.name == name && (x.class.name.match?(/::LocalVariable\w*(?:Write|Target)Node\z/) || x.class.name.include?("Parameter")) }
    end

    # 文字列を読む。used は、使うまわりの変数
    def read(source, names, first)
      raise GiveUp if source.include?("__FILE__") || source.include?("__END__") || source.match?(/^=begin/)

      r = Prism.parse(source, scopes: [names])
      raise GiveUp unless r.success?

      all = descendants(r.value)
      raise GiveUp if all.any? { |x| top_jump?(x, r.value) }
      out = source.b
      all.grep(Prism::SourceLineNode).sort_by { -_1.location.start_offset }.each { |x| out[x.location.start_offset, x.location.length] = (first + x.location.start_line - 1).to_s }
      consts = all.filter_map do |x|
        case x
        when Prism::ConstantReadNode then x.name
        when Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode then x
        end
      end
      { text: one_line(out.force_encoding(@enc)).sub(/[;\s]+\z/n, ""), constants: consts, used: all.filter_map { |x| x.name if x.class.name.include?("::LocalVariable") && names.include?(x.name) }.uniq }
    end

    def top_jump?(x, root)
      return false unless [Prism::ReturnNode, Prism::YieldNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::NextNode, Prism::BreakNode, Prism::RedoNode].any? { x.is_a?(_1) }

      parents = {}.compare_by_identity
      descendants(root).each { |a| a.compact_child_nodes.each { |c| parents[c] = a } }
      x = parents[x] until x.nil? || x.is_a?(Prism::DefNode)
      x.nil?
    end
  end

  #   class A; class_eval do def f = 1 end; end     class A; def f = 1; end
  #   x = K.class_eval do; def f = 1; end           class K; def f = 1; end; x = :f
  class EvalBlockPass < Pass
    include EvalBodies

    private

    def target?(n) = n.is_a?(Prism::CallNode) && NAMES.include?(n.name) && n.block.is_a?(Prism::BlockNode) && !n.safe_navigation?

    def replaced(n)
      b = n.block
      raise GiveUp unless b.body.nil? || b.body.is_a?(Prism::StatementsNode)
      raise GiveUp if heredocs_in?(n) || descendants(b).any? { |x| leaves?(x, b) }

      own, = own_body(n) if self_call?(n) || own_name?(n)
      descendants(b).each { |x| @edits[x] = -> { own_ivar(x) } if x.is_a?(Prism::CallNode) && self_call?(x) && frame(x).equal?(b) && own_ivar(x) }
      return inlined(n, b, own) if own && @parent[n].is_a?(Prism::StatementsNode) && @parent[@parent[n]].equal?(own)

      return within(n, b) if self_call?(n) && own.nil?

      reopened(n, b)
    end

    # クラスの関数の中の `class_eval do … end` で、メソッドや定数を作らず、self が同じもの
    def within(n, b)
      raise GiveUp unless class_self?(n)
      raise GiveUp if descendants(b).any? { |x| x.is_a?(Prism::DefNode) || x.is_a?(Prism::SingletonClassNode) || x.is_a?(Prism::AliasMethodNode) || x.is_a?(Prism::UndefNode) || x.class.name.match?(/::(?:Constant|ClassVariable)\w*(?:Write|Target|Read)Node/) && !x.is_a?(Prism::ConstantReadNode) || (x.is_a?(Prism::CallNode) && self_call?(x) && MAKING.include?(x.name)) }

      setup = locals(n, b)
      raise GiveUp if b.body.nil?

      splice(n, "(" + fitted(n, b, setup.b, inner(b.body)) + ")")
    end

    # n の self が、いつもクラスかモジュールか。`class_eval` は、ほかのオブジェクトにはない
    def class_self?(n)
      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      return false if !d.is_a?(Prism::DefNode) || (!frame(n).equal?(d) && code.match?(/\binstance_(?:exec|eval)\b|\bdefine_\w*method\b/n))
      return d.receiver.is_a?(Prism::SelfNode) && space?(@parent[@parent[d]]) if d.receiver

      up = @parent[@parent[d]]
      return space?(@parent[@parent[up]]) if up.is_a?(Prism::SingletonClassNode)

      # クラスが extend するだけのモジュール
      up.is_a?(Prism::ModuleNode) && @nodes.all? do |x|
        next true unless x.is_a?(Prism::ConstantReadNode) && x.name == up.name && !(space?(@parent[x]) && @parent[x].constant_path.equal?(x))

        c = @parent[@parent[x]]
        c.is_a?(Prism::CallNode) && c.name == :extend && (c.receiver ? c.receiver.is_a?(Prism::ConstantReadNode) && !kind_of(c.receiver.name).nil? : space?(@parent[@parent[c]]))
      end
    end

    # 見え方や、書いた場所のクラスで決まるもの
    MAKING = %i[private public protected module_function private_class_method public_class_method attr attr_reader attr_writer attr_accessor define_method alias_method include extend prepend
                block_given? __method__ proc lambda const_get].freeze

    # `class K; K.class_eval do … end; end`
    def own_name?(n)
      up = frame(n)
      n.receiver.is_a?(Prism::ConstantReadNode) && space?(up) && up.constant_path.is_a?(Prism::ConstantReadNode) && up.name == n.receiver.name && !scoped_constant?(up.name)
    end

    def leaves?(x, b)
      case x
      when Prism::ReturnNode then exits?(x, b)
      when Prism::NextNode, Prism::BreakNode, Prism::RedoNode, Prism::YieldNode, Prism::SuperNode, Prism::ForwardingSuperNode
        up = enclosing(x, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
        up.equal?(b) || (!up.is_a?(Prism::DefNode) && !x.is_a?(Prism::NextNode) && !x.is_a?(Prism::BreakNode) && enclosing(x, Prism::DefNode).then { |d| d.nil? || d.location.start_offset < b.location.start_offset })
      else false
      end
    end

    # --- クラスの本体の中 ---

    def inlined(n, b, own)
      raise GiveUp if own.is_a?(Prism::BlockNode) && n.equal?(@parent[n].body.last) && !unused?(own)

      setup = locals(n, b)
      words = @parent[n].body.take_while { !_1.equal?(n) }.select { |s| bare_word?(s) }
      outer = words.last&.name || :public
      inner = (b.body&.body || []).select { |s| bare_word?(s) }
      raise GiveUp if [outer, *inner.map(&:name)].include?(:module_function)

      body = b.body ? inner(b.body) : "".b
      restored = outer != :public || inner.any? { _1.name != :public }
      # 見え方を戻す文が最後に来ると、クラスの本体の値が変わる
      raise GiveUp if restored && @parent[n].body.last.equal?(n) && space?(own) && value_used?(own)

      body = "public; ".b + body if outer != :public
      body += "; #{outer}" if restored
      splice(n, fitted(n, b, "#{setup}".b, body.empty? ? "nil".b : body))
    end

    # クラスの本体の値が使われうるか
    def value_used?(k)
      up = @parent[k]
      return true unless up.is_a?(Prism::StatementsNode)

      up.body.last.equal?(k) && !@parent[up].is_a?(Prism::ProgramNode) && (!space?(@parent[up]) || value_used?(@parent[up]))
    end

    # ブロックの値が使われないか
    def unused?(b)
      c = @parent[b]
      up = @parent[@parent[c]]
      # フックの値は使われない
      return true if up.is_a?(Prism::DefNode) && HOOK_DEFS.include?(up.name)

      NAMES.include?(c.name) ? @parent[c].is_a?(Prism::StatementsNode) && (!@parent[c].body.last.equal?(c) || space?(@parent[@parent[c]]) || @parent[@parent[c]].is_a?(Prism::ProgramNode)) : true
    end

    def bare_word?(s) = s.is_a?(Prism::CallNode) && %i[public private protected module_function].include?(s.name) && s.receiver.nil? && s.arguments.nil?

    # `do` から本体までの改行を残す
    def fitted(n, b, setup, body)
      from = b.body ? b.body.location.start_offset : b.closing_loc.start_offset
      gap = @src.byteslice(n.location.start_offset, from - n.location.start_offset).count("\n")
      setup + "\n" * gap + body
    end

    # ブロックの引数と変数を、まわりにない名前に替える
    def locals(n, b)
      raise GiveUp if b.parameters && !b.parameters.is_a?(Prism::BlockParametersNode)

      ps = b.parameters&.parameters
      raise GiveUp if ps && !(ps.optionals.empty? && ps.rest.nil? && ps.posts.empty? && ps.keywords.empty? && ps.keyword_rest.nil? && ps.block.nil? && ps.requireds.all?(Prism::RequiredParameterNode))

      given = %i[class_eval module_eval].include?(n.name) ? ["self"] : arguments(n).map { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode) ? raise(GiveUp) : text(a) }
      raise GiveUp if %i[class_eval module_eval].include?(n.name) && n.arguments
      want = ps ? ps.requireds.map(&:name) : []
      raise GiveUp if given.size == 1 && want.size > 1

      return "" if b.locals.empty? && given.size <= want.size && want.empty?

      uses = descendants(b).select { |x| x.class.name.include?("::LocalVariable") && home(x).equal?(b) }
      raise GiveUp unless uses.all? { |x| x.respond_to?(:name) && !@parent[x].is_a?(Prism::ImplicitNode) && !enclosing(x, Prism::MatchWriteNode, Prism::CaseMatchNode, Prism::MatchRequiredNode, Prism::MatchPredicateNode) }

      raise GiveUp if named_in_text?(b, b.locals)

      mark = temp
      uses.each { |x| @edits[x] = -> { "#{mark}_#{x.name}".b + render(x.location.start_offset + x.name.to_s.bytesize, x.location.end_offset, x.compact_child_nodes) } }
      sets = b.locals.reject { want.include?(_1) }.map { |v| "#{mark}_#{v} = nil; " }
      sets.concat(want.each_with_index.map { |v, i| "#{mark}_#{v} = #{given[i] || "nil"}; " })
      sets.concat((given[want.size..] || []).reject { _1 == "self" }.map { |g| "#{g}; " })
      sets.join
    end

    def home(x)
      up = frame(x)
      x.depth.times { up = frame(up) }
      up
    end

    # --- 外から ---

    def reopened(n, b)
      r = n.receiver
      raise GiveUp unless r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode)

      top = n
      top = @parent[top] until @parent[top].nil? || (@parent[top].is_a?(Prism::StatementsNode) && !@parent[@parent[top]].is_a?(Prism::ParenthesesNode))
      raise GiveUp unless @parent[@parent[top]].is_a?(Prism::ProgramNode) && (top.equal?(n) || first?(n, top))

      kind = if r.is_a?(Prism::ConstantReadNode)
               defined_kind(r, n)
             else
               @nodes.find { |x| space?(x) && x.constant_path.slice == r.slice && x.location.end_offset <= n.location.start_offset }.then { |x| x && (x.is_a?(Prism::ClassNode) ? "class" : "module") }
             end
      raise GiveUp unless kind

      stmts = b.body&.body || []
      # `Integer.class_eval { 3 }` は 3
      if !top.equal?(n) && stmts.any? && arguments(n).empty? && b.parameters.nil? && !heredocs_in?(n) && stmts.all? { |s| constant?(s) && [s, *descendants(s)].none?(Prism::SelfNode) }
        return splice(n, fitted(n, b, "(".b, inner(b.body)) + ")")
      end

      constants(n, b, r)
      # 渡す値は、クラスの本体の中で読むことになる
      raise GiveUp if arguments(n).any? { |a| descendants(a).any? { |x| x.is_a?(Prism::SelfNode) || x.class.name.include?("::InstanceVariable") || (x.is_a?(Prism::CallNode) && x.receiver.nil?) || (x.is_a?(Prism::ConstantReadNode) && scoped_constant?(x.name)) } }
      captured(n)
      setup = locals(n, b)
      body = b.body ? inner(b.body) : "".b
      value = "nil"
      if !top.equal?(n) && stmts.any?
        last = stmts.last
        if last.is_a?(Prism::DefNode) then value = last.name.inspect
        else
          value = "$#{temp}"
          @edits[last] = -> { "#{value} = (".b + inner(last) + ")" }
          body = inner(b.body)
        end
      end
      return splice(n, fitted(n, b, "#{kind} #{r.slice}; #{setup}".b, body) + "; end") if top.equal?(n)

      raise GiveUp if heredocs_in?(top)
      head = fitted(n, b, "#{kind} #{r.slice}; #{setup}".b, body) + "; end; "
      rest = @src.byteslice(top.location.start_offset, n.location.start_offset - top.location.start_offset) + value + @src.byteslice(n.location.end_offset, top.location.end_offset - n.location.end_offset)
      splice(top, head + rest)
    end

    # top を動かすとき、n が最初に動くか
    def first?(n, top)
      until n.equal?(top)
        up = @parent[n]
        ok = case up
             when Prism::LocalVariableWriteNode, Prism::GlobalVariableWriteNode, Prism::ConstantWriteNode, Prism::ParenthesesNode, Prism::StatementsNode, Prism::InstanceVariableWriteNode then !up.is_a?(Prism::StatementsNode) || up.body.size == 1
             when Prism::CallNode then up.receiver.equal?(n) || false
             when Prism::ArrayNode, Prism::HashNode then up.elements.take_while { !_1.equal?(n) }.all? { |e| constant?(e) }
             when Prism::AssocNode then up.key.equal?(n) || constant?(up.key)
             when Prism::ArgumentsNode then @parent[up].is_a?(Prism::CallNode) && @parent[up].block.nil? && [@parent[up].receiver, *up.arguments.take_while { !_1.equal?(n) }].compact.all? { |e| constant?(e) || steady_global?(e, n) }
             else false
             end
        raise GiveUp unless ok

        n = up.is_a?(Prism::ArgumentsNode) ? @parent[up] : up
      end
      true
    end

    # n の中でも、メソッドやブロックの中でも書き換えないグローバル変数か
    def steady_global?(e, n)
      e.is_a?(Prism::GlobalVariableReadNode) && e.name.match?(/\A\$[A-Za-z]\w+\z/) && @nodes.none? do |w|
        w.class.name.match?(/::GlobalVariable\w*(?:Write|Target)Node\z/) && w.name == e.name && (enclosing(w, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode) || inside?(w, n))
      end
    end

    def inside?(w, n) = w.location.start_offset >= n.location.start_offset && w.location.end_offset <= n.location.end_offset

    # ブロックの中の定数は、ブロックを書いたところ（トップレベル）のもの
    def constants(_n, b, r)
      descendants(b).each do |x|
        case x
        when Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode, Prism::ClassNode, Prism::ModuleNode
          raise GiveUp unless enclosing(x, Prism::ClassNode, Prism::ModuleNode)&.then { |c| c.location.start_offset > b.location.start_offset }
        when Prism::ClassVariableReadNode, Prism::ClassVariableWriteNode, Prism::ClassVariableOrWriteNode, Prism::ClassVariableAndWriteNode, Prism::ClassVariableOperatorWriteNode, Prism::ClassVariableTargetNode
          raise GiveUp
        when Prism::ConstantReadNode
          next if enclosing(x, Prism::ClassNode, Prism::ModuleNode)&.then { |c| c.location.start_offset > b.location.start_offset }

          # ない定数は、例外の文に、探したクラスの名前が入る
          raise GiveUp unless Object.const_defined?(x.name) || @nodes.any? { |w| w.respond_to?(:name) && w.name == x.name && (w.is_a?(Prism::ConstantWriteNode) || space?(w)) }
          raise GiveUp if scoped_constant?(x.name) || (r.is_a?(Prism::ConstantReadNode) && spaces[r.name].nil? && Object.const_defined?(r.name) && r.name != :Object && Object.const_get(r.name).const_defined?(x.name, false))
        end
      end
    end

    # ブロックが使うトップレベルの変数を、グローバル変数にする
    def captured(n)
      names = descendants(n).select { |x| x.class.name.include?("::LocalVariable") && home(x).equal?(@root) }.map(&:name).uniq
      return if names.empty?

      uses = @nodes.select { |x| x.class.name.include?("::LocalVariable") && x.respond_to?(:name) && names.include?(x.name) && home(x).equal?(@root) }
      raise GiveUp if @nodes.of(Prism::DefinedNode, Prism::MatchWriteNode).any? { |x| x.is_a?(Prism::DefinedNode) || x.is_a?(Prism::MatchWriteNode) } || uses.any? { |x| @parent[x].is_a?(Prism::ImplicitNode) || enclosing(x, Prism::CaseMatchNode, Prism::MatchRequiredNode, Prism::MatchPredicateNode, Prism::RescueNode, Prism::ForNode) }

      # まず変数だけを替えて、読み直す
      mark = temp
      @edits.clear
      uses.each { |x| @edits[x] = -> { "$#{mark}_#{x.name}".b + render(x.location.start_offset + x.name.to_s.bytesize, x.location.end_offset, x.compact_child_nodes) } }
      raise Renamed, render(0, @src.bytesize, [@root])
    end

    Renamed = Class.new(StandardError)

    def run
      super
    rescue Renamed => e
      r = Prism.parse(e.message.dup.force_encoding(@enc))
      return @src.dup.force_encoding(@enc) unless r.success?

      reload(e.message.b, r.value)
      retry
    end
    public :run
  end
end
