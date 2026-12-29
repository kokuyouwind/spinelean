# frozen_string_literal: true

module SourceRewrite
  # `class C; …; rescue …; end` を `class C; begin; …; rescue …; end; end` にする
  class BodyRescuePass < Pass
    private

    def plan
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.body.is_a?(Prism::BeginNode) }.each do |n|
        first = n.body.compact_child_nodes[0].location.start_offset
        @edits[n] = lambda do
          head = @src.byteslice(n.location.start_offset, first - n.location.start_offset)
          "#{head}begin; ".b + render(first, n.end_keyword_loc.start_offset, n.body.compact_child_nodes) + "end; end".b
        end
      end
    end
  end

  # クラスの本体の文 `(a; b)` を `a; b` にする。本体の文の値は使われないので、最後の、変数を読むだけの文は消す
  class BodyParenPass < Pass
    private

    def plan
      @nodes.grep(Prism::ParenthesesNode).each do |n|
        list = @parent[n]
        next unless list.is_a?(Prism::StatementsNode) && @parent[list].is_a?(Prism::ClassNode) && !@parent[@parent[list]].nil? && n.body.is_a?(Prism::StatementsNode)
        next if list.body.last.equal?(n) && !@parent[@parent[list]].is_a?(Prism::StatementsNode)

        body = n.body.body
        body = body[0..-2] if body.size > 1 && (read_only?(body.last) || body.last.is_a?(Prism::GlobalVariableReadNode))
        @edits[n] = -> { body.map { text(_1) }.join("; ").then { |t| t + "\n" * [n.slice.b.count("\n") - t.count("\n"), 0].max } }
      end
    end
  end

  # クラス・モジュールの本体に直接書いたローカル変数を、グローバル変数にする（docs/decisions/2026-12-24-module-body.md）。
  # トップレベルに書いた本体は1度しか動かず、中の def からは見えないので、別の名前をつければ同じ変数になる。
  #
  #   class C; n = 3; K = n * 2; end      class C; $__sr_1_n = 3; K = $__sr_1_n * 2; end
  class BodyLocalPass < Pass
    # 変数の名前や、いまの変数の一覧を見せるもの
    HIDDEN = /\b(?:binding|local_variables|eval|global_variables)\b|\b(?:class|module|instance)_eval\b(?!\s*(?:do\b|\{))/n
    SCOPES = [Prism::BlockNode, Prism::LambdaNode].freeze
    BODIES = [Prism::ProgramNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].freeze

    private

    def plan
      bodies = @nodes.of(Prism::ClassNode, Prism::ModuleNode).select { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && !n.locals.empty? && once?(n) }
      return if bodies.empty? || code.match?(HIDDEN)

      bodies.each do |n|
        uses = descendants(n.body).select { |x| x.class.name.include?("::LocalVariable") && home(x).equal?(n) }
        next unless uses.all? { |x| renameable?(x) }

        mark = temp
        uses.each { |x| @edits[x] = -> { renamed(x, "$#{mark}_#{x.name}") } }
        descendants(n.body).grep(Prism::RescueNode).select { |c| uses.include?(c.reference) }.each { |c| caught(c, "$#{mark}_#{c.reference.name}") }
        descendants(n.body).grep(Prism::ImplicitNode).select { |i| uses.include?(i.value) }.each do |i|
          @edits[@parent[i]] = -> { "#{@parent[i].key.slice} $#{mark}_#{i.value.name}" }
        end
      end
    end

    # `rescue K => $v` は、`rescue K; $v = $!`。意味論の rescue は、グローバル変数に入れない
    def caught(c, name)
      from = c.location.start_offset
      cut = c.operator_loc.start_offset
      at = c.reference.location.end_offset
      from_body = (c.then_keyword_loc || c.reference.location).end_offset
      @edits[c] = lambda do
        render(from, cut, c.compact_child_nodes) + @src.byteslice(at...from_body) + "#{c.then_keyword_loc ? "" : ";"} #{name} = $!;" + render(from_body, c.location.end_offset, c.compact_child_nodes)
      end
    end

    # トップレベルから、クラス・モジュールの本体だけをたどって着くか
    def once?(n)
      up = @parent[@parent[n]]
      up.is_a?(Prism::ProgramNode) || ((up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode)) && once?(up))
    end

    # ローカル変数 x を持つところ
    def home(x)
      n = enclosing(x, *SCOPES, *BODIES)
      x.depth.times { n = enclosing(n, *SCOPES, *BODIES) }
      n
    end

    def renameable?(x)
      return false if enclosing(x, Prism::DefinedNode, Prism::MatchWriteNode, Prism::CaseMatchNode, Prism::MatchRequiredNode, Prism::MatchPredicateNode)

      x.respond_to?(:name)
    end

    def renamed(x, name) = name.b + render(x.location.start_offset + x.name.to_s.bytesize, x.location.end_offset, x.compact_child_nodes)
  end

  # `private_constant :K` を消す。K を外から読むと NameError になるだけなので、外から読まず、定数を名前で引かないファイルに限る
  class PrivateConstantPass < Pass
    LOOKUP = /\b(?:const_get|const_defined\?|constants|const_missing|public_constant|const_source_location|remove_const|eval|class_eval|module_eval|instance_eval|defined\?|NameError|method|respond_to\?|instance_exec)(?!\w)/n

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| n.name == :private_constant }
      return if calls.empty? || code.match?(LOOKUP)
      return unless calls.all? { |c| c.receiver.nil? && c.block.nil? && body_statement?(c) && (c.arguments&.arguments || []).any? && c.arguments.arguments.all?(Prism::SymbolNode) }

      names = calls.flat_map { |c| c.arguments.arguments.map { _1.unescaped.to_sym } }
      return if @nodes.grep(Prism::DefNode).any? { |n| n.name == :private_constant }
      # ない定数を渡すと NameError。前に書いた定数だけ
      return unless calls.all? { |c| c.arguments.arguments.all? { |a| written_before?(c, a.unescaped.to_sym) } }
      return if @nodes.grep(Prism::ConstantPathNode).any? { |n| names.include?(n.name) }

      calls.each { |c| @edits[c] = -> { "\n" * c.slice.b.count("\n") } }
    end

    def body_statement?(c)
      up = @parent[@parent[c]]
      @parent[c].is_a?(Prism::StatementsNode) && (up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode))
    end

    def written_before?(c, name)
      @parent[c].body.take_while { !_1.equal?(c) }.any? do |s|
        (s.is_a?(Prism::ConstantWriteNode) && s.name == name) || ((s.is_a?(Prism::ClassNode) || s.is_a?(Prism::ModuleNode)) && s.constant_path.is_a?(Prism::ConstantReadNode) && s.name == name)
      end
    end
  end

  # トップレベルのモジュールの本体で動く文を、モジュールの関数にして、その場で呼ぶ（docs/decisions/2026-12-24-module-body.md）。
  #
  #   module M                        module M
  #     @table = {}                     def self.__sr_1; @table = {}; end; __sr_1()
  #     def self.add(k) = …             def self.add(k) = …
  #     add(:a)                         def self.__sr_2; add(:a); end; __sr_2()
  #   end                             end
  #
  # モジュールの関数の中の self・インスタンス変数・定数の探し方は、本体と同じ。本体の `__sr_1()` は harness/ast.rb が、定数の代入と同じく、
  # モジュールの定義の後に書いた順に動かす。だから、後に続く def が、動く文から見えるかもしれないときは書き換えない。
  # 2つ目からの本体（NamespacePass が分けたものなど）は、次の ReopenPass が前の本体に移すので、`end` の後で `M.__sr_1` と呼ぶ。
  class ModuleBodyPass < Pass
    # 足した関数が見えるもの（`M.method(:x)` は、M に関数があるかどうかで例外の message が変わる）、定義のたびに動くもの
    HIDDEN = /\b(?:singleton_methods|public_methods|methods|singleton_method_added|method_added|caller|caller_locations|backtrace|__method__|source_location|set_trace_func|TracePoint|parameters)(?!\w)|\b[A-Z]\w*\.method\b/n
    # 本体に書くのとメソッドの中に書くのとで意味が違う（か、宣言として読む）、レシーバのない呼び出し
    DECLARING = (Module.private_instance_methods(false) + Module.instance_methods(false) + %i[binding eval local_variables block_given? extend singleton_class define_singleton_method instance_eval instance_exec
                                                                                             require require_relative load using autoload proc lambda] -
                 %i[name to_s inspect == === < <= > >= <=> hash proc lambda]).to_h { [_1, true] }.freeze
    # 文の中に書けないもの
    STRUCTURAL = [Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ReturnNode, Prism::YieldNode, Prism::SuperNode, Prism::ForwardingSuperNode,
                  Prism::AliasMethodNode, Prism::AliasGlobalVariableNode, Prism::UndefNode, Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode,
                  Prism::ConstantOperatorWriteNode, Prism::ConstantTargetNode, Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode,
                  Prism::ConstantPathOperatorWriteNode, Prism::ConstantPathTargetNode, Prism::PreExecutionNode, Prism::PostExecutionNode].freeze
    # 読むだけの文（動かしても何も起きない）
    ATTRS = %i[attr_reader attr_writer attr_accessor].freeze
    VISIBILITY = %i[private public protected module_function private_class_method public_class_method].freeze
    # 値を作るだけの呼び出し
    MAKES = %i[freeze new define []].freeze

    private

    def plan
      mods = @nodes.grep(Prism::ModuleNode).select { |n| @parent[@parent[n]].is_a?(Prism::ProgramNode) && n.constant_path.is_a?(Prism::ConstantReadNode) && n.body.is_a?(Prism::StatementsNode) && !CORE_NAMES.include?(n.name) }
      return if mods.empty? || code.match?(HIDDEN) || @nodes.grep(Prism::DefNode).any? { |n| n.receiver.nil? && enclosing(n, Prism::ClassNode)&.then { |c| %i[Module Object Kernel BasicObject].include?(c.name) } }

      seen = []
      mods.each do |m|
        rewrite(m, inline: !seen.include?(m.name))
        seen << m.name
      end
    end

    def rewrite(m, inline:)
      stmts = m.body.body
      attributes(stmts)
      runs = stmts.chunk_while { |a, b| moves?(a) && moves?(b) }.select { |r| moves?(r[0]) }
      return if runs.empty? || heredocs_in?(m)

      cuts = runs.map do |run|
        rest = stmts.drop(stmts.index { _1.equal?(run.last) } + 1).reject { moves?(_1) || (inline && _1.is_a?(Prism::ConstantWriteNode)) }
        !commutes?(run, rest)
      end
      # その場で呼べなければ、モジュールを閉じて呼び、開き直す
      return rewrite(m, inline: false) if inline && cuts.any?

      waiting = []
      runs.zip(cuts) do |run, cut|
        name = temp
        waiting << name
        calls = if inline then "; #{name}()"
                elsif cut then "; end; #{calls_text(m, waiting)}; module #{m.name}; #{state_at(stmts, run.last)}"
                end
        waiting.clear if cut || inline
        first, last = run.first, run.last
        if first.equal?(last)
          @edits[first] = -> { "def self.#{name}; ".b + inner(first) + "; end#{calls}".b }
        else
          @edits[first] = -> { "def self.#{name}; ".b + inner(first) }
          @edits[last] = -> { inner(last) + "; end#{calls}".b }
        end
      end
      @edits[m] = -> { inner(m) + "; #{calls_text(m, waiting)}".b } unless waiting.empty?
    end

    def calls_text(m, names) = names.map { |x| "#{m.name}.#{x}" }.join("; ")

    # 本体を開き直したとき、もう一度書く `private` など
    def state_at(stmts, last)
      s = stmts.take_while { !_1.equal?(last) }.reverse.find { |x| bare?(x, *VISIBILITY) }
      s ? "#{s.name}; " : ""
    end

    def bare?(s, *names) = s.is_a?(Prism::CallNode) && names.include?(s.name) && s.receiver.nil? && s.arguments.nil? && s.block.nil?

    # `attr_accessor :x` は、同じ働きの def。module_function があれば、どちらの def かが変わるので扱わない
    def attributes(stmts)
      return if stmts.any? { |s| s.is_a?(Prism::CallNode) && (s.name == :module_function || (s.name == :extend && s.receiver.nil?)) }

      stmts.each do |s|
        next unless s.is_a?(Prism::CallNode) && %i[attr_writer attr_accessor].include?(s.name) && s.receiver.nil? && s.block.nil?

        as = s.arguments&.arguments || []
        next unless as.any? && as.all?(Prism::SymbolNode) && as.map(&:unescaped).uniq.size == as.size

        @edits[s] = lambda do
          as.flat_map { |a| [*("def #{a.unescaped}; @#{a.unescaped}; end" if s.name == :attr_accessor), "def #{a.unescaped}=(v); @#{a.unescaped} = v; end"] }.join("; ")
        end
      end
    end

    # 関数の本体に移してよい文か
    def moves?(s)
      (@moves ||= {}.compare_by_identity).fetch(s) do
        @moves[s] = !s.is_a?(Prism::ConstantWriteNode) && !first_value?(s) && descendants(s).none? do |n|
          STRUCTURAL.any? { n.is_a?(_1) } || (n.class.name.include?("::LocalVariable") && body_local?(n)) ||
            (n.is_a?(Prism::CallNode) && n.receiver.nil? && DECLARING[n.name] && !own_names.include?(n.name))
        end
      end
    end

    # `@@x = 0` のような、クラス変数の最初の値。StatementPass がモジュールの前に出す
    def first_value?(s) = s.is_a?(Prism::ClassVariableWriteNode) && constant?(s.value)

    # 本体に直接書いたローカル変数か
    def body_local?(n)
      n = enclosing(n, Prism::BlockNode, Prism::LambdaNode, Prism::ModuleNode).then { |up| n.respond_to?(:depth) && up ? n.depth.times.reduce(up) { |u, _| u && enclosing(u, Prism::BlockNode, Prism::LambdaNode, Prism::ModuleNode) } : up }
      n.is_a?(Prism::ModuleNode)
    end

    # このファイルが定義する名前
    def own_names
      @own_names ||= @nodes.flat_map do |n|
        case n
        when Prism::DefNode then [n.name]
        when Prism::AliasMethodNode then [n.new_name.respond_to?(:unescaped) ? n.new_name.unescaped.to_sym : nil]
        when Prism::CallNode
          %i[define_method alias_method define_singleton_method].include?(n.name) || ATTRS.include?(n.name) || %i[new define].include?(n.name) ? (n.arguments&.arguments || []).grep(Prism::SymbolNode).flat_map { [_1.unescaped.to_sym, :"#{_1.unescaped}="] } : []
        else []
        end
      end.compact.uniq
    end

    # run を、後に続く宣言 rest の後で動かしても同じか
    def commutes?(run, rest)
      # `@f = ->(x) { … }` の本体は、まだ動かない
      ran = run.flat_map { |s| s.is_a?(Prism::InstanceVariableWriteNode) && s.value.is_a?(Prism::LambdaNode) ? [s] : descendants(s) }
      calls = ran.select { |n| n.is_a?(Prism::CallNode) || n.class.name.match?(/::(?:Call|Index)\w*Write|::CallTarget/) }
      still = calls.all? { |n| n.is_a?(Prism::CallNode) && !own_names.include?(n.name) && !(n.name == :new && own_names.include?(:initialize)) && !implicit?(n) } && ran.none? { |n| n.is_a?(Prism::EmbeddedStatementsNode) }
      reflects = ran.any? { |n| n.is_a?(Prism::DefinedNode) || (n.is_a?(Prism::CallNode) && %i[respond_to? send __send__ public_send method method_defined? instance_method const_get const_defined?].include?(n.name)) }
      seen = still ? ran : ran + @nodes.select { |n| enclosing(n, Prism::DefNode) && rest.none? { |r| inside?(n, r) } }
      rest.all? { |r| !reflects && unseen?(r, still, seen, enclosing(r, Prism::ModuleNode).name) }
    end

    # 組み込みのメソッドが、このファイルの to_s・each・== などを呼ぶかもしれない呼び出しか
    def implicit?(n) = !(MAKES.include?(n.name) || %i[lambda proc].include?(n.name)) && own_names.any? { BUILTIN[_1] && _1 != :initialize }

    def inside?(n, s) = n.location.start_offset >= s.location.start_offset && n.location.end_offset <= s.location.end_offset

    # モジュール mod の宣言 r が、seen の文面から見えないか
    def unseen?(r, still, seen, mod)
      case r
      when Prism::DefNode then still || (r.receiver.is_a?(Prism::SelfNode) ? uncalled?(r.name, seen, mod) : hidden_name?(r.name, seen))
      when Prism::SingletonClassNode
        r.expression.is_a?(Prism::SelfNode) && (r.body.nil? || r.body.is_a?(Prism::StatementsNode)) &&
          (r.body&.body || []).all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? ? still || uncalled?(d.name, seen, mod) : still && d.is_a?(Prism::CallNode) && (ATTRS + VISIBILITY).include?(d.name) }
      when Prism::AliasMethodNode then still
      when Prism::ConstantWriteNode
        descendants(r.value).all? { |n| made?(n) } && seen.none? { |n| (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && n.name == r.name }
      when Prism::ClassVariableWriteNode then first_value?(r) && seen.none? { |n| n.respond_to?(:name) && n.name == r.name }
      when Prism::CallNode
        return false unless r.receiver.nil? && r.block.nil?
        return still || (r.arguments&.arguments || []).grep(Prism::SymbolNode).all? { |a| hidden_name?(a.unescaped.to_sym, seen) && hidden_name?(:"#{a.unescaped}=", seen) } if ATTRS.include?(r.name)
        return still || (r.arguments&.arguments || []).none?(Prism::DefNode) if VISIBILITY.include?(r.name)

        still && %i[include extend alias_method].include?(r.name) && (own_names & HOOKS).empty?
      else false
      end
    end

    # モジュール mod の関数 name を呼ばないか。モジュールは値にしないので、受け手は self か mod だけ
    def uncalled?(name, seen, mod)
      return false if %i[method_missing respond_to_missing?].include?(name)

      seen.none? do |n|
        case n
        when Prism::CallNode then n.name == name && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || (n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == mod))
        when Prism::SymbolNode, Prism::StringNode then n.unescaped == name.to_s
        else n.respond_to?(:write_name) && [n.write_name, n.read_name].include?(name)
        end
      end
    end

    def hidden_name?(name, seen)
      return false if BUILTIN[name]

      seen.none? { |n| n.respond_to?(:name) && [name, :"#{name}="].include?(n.name) || (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped == name.to_s }
    end

    # 値を作るだけの式のノードか（クラスの本体の外で、いつ評価しても同じ）
    def made?(n)
      case n
      when Prism::CallNode
        n.name == :freeze || (n.receiver.is_a?(Prism::ConstantReadNode) && { new: %i[Struct Set Hash Array String Mutex], define: %i[Data], :[] => %i[Set Hash] }.fetch(n.name, []).include?(n.receiver.name))
      when Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode, Prism::ClassVariableReadNode then !enclosing(n, Prism::LambdaNode, Prism::DefNode).nil?
      else !n.class.name.match?(/Write|Yield|Super|Match|XString/) && !(n.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(n.name))
      end
    end
  end
end
