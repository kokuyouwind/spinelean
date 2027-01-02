# frozen_string_literal: true

require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_generators"
require_relative "source_rewrite_core_facts"
require_relative "source_rewrite_implicit"

module SourceRewrite
  # `Range#each` の定義し直しと undef（docs/decisions/2026-12-25-range-walk.md）。
  #
  # Range の `map`・`to_a` などは、中で each を呼ぶ。そこで、Range を包む Enumerable のクラスを1つ作り、each を呼ぶメソッドの受け手をそれにする。
  # どの each が効いているかはグローバル変数で覚えるので、呼び出しは、いつでも最後に動いた def（か undef）に従う。
  #
  #   class Range; def each = yield(9); end    $__sr_walk = 1
  #   (1..3).map { |x| x }                     __sr_walk((1..3)).map { |x| x }
  #
  # 中で each を呼ぶ操作（実測した表 IMPLICIT_CALLERS）のうち、ここで扱わないものがファイルにあれば、書き換えない。
  class RangeWalkPass < Pass
    include Prelude
    include CoreFacts
    include ImplicitCalls

    CLASS = "Range#{PREFIX}walk"
    STATE = "$#{PREFIX}walk"
    WALK = "#{PREFIX}walk"
    # 値を1つずつ使い、結果に受け手が出てこないもの
    PLAIN = %i[map collect flat_map collect_concat select filter find_all reject filter_map find detect find_index partition group_by each_with_object inject reduce sort sort_by
               min_by max_by minmax_by tally chunk_while slice_when take take_while drop drop_while any? all? none? one? to_a entries uniq grep grep_v zip].freeze
    # 受け手を返すもの
    SELVES = %i[each each_with_index each_entry each_slice each_cons].freeze
    # 引数もブロックもなければ、両端だけを見るもの
    ENDS = %i[min max minmax count reverse_each].freeze
    OWN = %i[first last sum].freeze
    NAMES = (PLAIN + SELVES + ENDS + OWN).freeze
    # ブロックを書かなければ Enumerator を返すもの
    BLOCKLESS = %i[map collect flat_map collect_concat select filter find_all reject filter_map partition group_by sort_by min_by max_by minmax_by each_with_object each_with_index each_entry each_slice each_cons].freeze
    # 渡した値をまとめずにブロックに渡すもの
    RAW = GeneratorPass::RAW
    # 回す前に、Range の size を読むもの
    SIZED = %i[each_slice each_cons].freeze
    UNDEFS = %i[undef_method remove_method].freeze
    STEPS = %i[next peek].freeze
    STEPPED = "$#{PREFIX}walk_stepped"
    # each の中身を何度動かしても、値を渡すほかに何も起きない文
    QUIET = [Prism::StatementsNode, Prism::YieldNode, Prism::ArgumentsNode, Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::SelfNode, Prism::ReturnNode].freeze
    # 名前や self を通して each に届きうるもの
    REFUSED = /\b(?:lazy|method_missing|respond_to_missing\?|define_method|instance_method|instance_methods|method_defined\?|public_method_defined\?|class_eval|module_eval|class_exec|instance_eval|instance_exec|
                       refine|using|prepend|alias_method|BasicObject|ObjectSpace|TracePoint|binding|eval|super_method|const_get)(?!\w)/xn

    private

    # 足した each を後で消せるので、文面からは決めない
    def answered_here?(_n) = false

    def plan
      changes = @nodes.of(Prism::DefNode, Prism::UndefNode, Prism::CallNode).select { |n| changes_each?(n) }
      return if changes.empty?
      raise GiveUp if code.match?(REFUSED) || helper_named?

      @opens = changes.map { |n| opened(n) }.uniq(&:__id__)
      @versions = []
      @opens.each { |c| open_text(c, changes) }
      @many = changes.grep(Prism::DefNode).flat_map { |d| descendants(d).grep(Prism::YieldNode) }.group_by { |y| arguments(y).size > 1 }
      @answered = @many.values.flatten.any? { |y| answered?(y) }
      check_operations
      error_names
      @used = []
      @nodes.grep(Prism::CallNode).each { |n| walk(n) if NAMES.include?(n.name) }
      steps
      # 1度作ってみて、使う関数を調べる
      @edits.each_value { |e| instance_exec(&e) }
      prepend_definitions { definitions }
    rescue GiveUp
      @edits.clear
    end

    # each の本体が、文 n（yield）の値を使うか。each の値として返すだけのものは除く
    def answered?(n)
      up = @parent[n]
      return false if up.is_a?(Prism::DefNode)
      return !VALUE_HOLDERS.include?(up.class) || (up.respond_to?(:predicate) && up.predicate.equal?(n)) || answered?(up) unless up.is_a?(Prism::StatementsNode)
      return false unless up.body.last.equal?(n)

      case holder = @parent[up]
      when Prism::DefNode, Prism::WhileNode, Prism::UntilNode then false
      when Prism::BlockNode then !(@parent[holder].is_a?(Prism::CallNode) && %i[each times upto downto loop].include?(@parent[holder].name))
      else answered?(holder)
      end
    end

    VALUE_HOLDERS = GeneratorPass::VALUE_HOLDERS

    # 足す文面が呼ぶ組み込みのメソッドを、このファイルが定義し直しているか
    def helper_named? = @nodes.grep(Prism::DefNode).any? { |n| HELPERS.include?(n.name) && !(n.name == :each && range_body?(n)) && CORE_NAMES.include?(owner_name(n) || :Object) }

    def arguments(n) = n.arguments&.arguments || []

    # Range の each を定義するか、なくす文か
    def changes_each?(n)
      case n
      when Prism::DefNode then n.name == :each && n.receiver.nil? && range_body?(n)
      when Prism::UndefNode then n.names.any? { |x| !x.is_a?(Prism::SymbolNode) || x.unescaped == "each" } && range_body?(n)
      when Prism::CallNode then UNDEFS.include?(n.name) && (n.receiver.nil? && range_body?(n) || (n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Range && raise(GiveUp)))
      end
    end

    def range_body?(n) = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::DefNode, Prism::SingletonClassNode).then { |c| c.is_a?(Prism::ClassNode) && c.name == :Range && c.constant_path.is_a?(Prism::ConstantReadNode) }

    # n を含む `class Range`。トップレベルの文だけ
    def opened(n)
      c = enclosing(n, Prism::ClassNode)
      raise GiveUp unless c.superclass.nil? && c.body.is_a?(Prism::StatementsNode) && !heredocs_in?(c) && (top_level?(c) || dropped_value?(c))

      c
    end

    def top_level?(c) = @parent[@parent[c]].is_a?(Prism::ProgramNode)

    # トップレベルの式の中（`f(begin; class Range; undef each; end; 9; end)` など）に書いた、値を使わない文か
    def dropped_value?(c)
      return false if enclosing(c, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode, Prism::LambdaNode)

      n = c
      while (up = @parent[n]).is_a?(Prism::StatementsNode)
        return true unless up.body.last.equal?(n)

        n = @parent[up]
        n = @parent[n] if n.is_a?(Prism::ElseNode)
        return true if n.is_a?(Prism::ProgramNode)
        return false unless [Prism::IfNode, Prism::UnlessNode, Prism::BeginNode, Prism::ParenthesesNode].any? { n.is_a?(_1) }
      end
      false
    end

    # `class Range` から each を外して、番号を変える文にする。条件の中に書いたものは、クラスの外でも同じに動く条件だけ
    def open_text(c, changes)
      body = c.body.body
      mine = changes.select { |n| enclosing(n, Prism::ClassNode).equal?(c) }
      sets = mine.to_h { |n| [n, version(n)] }
      if body.all? { |s| only_changes?(s, mine) }
        mine.each { |n| @edits[n] = -> { "(#{sets[n]}#{"\n" * n.slice.b.count("\n")})" } }
        @edits[c] = -> { "(nil;".b + render(c.constant_path.location.end_offset, c.end_keyword_loc.start_offset, [c.body]) + ")".b }
      else
        raise GiveUp unless top_level?(c) && mine.all? { |n| body.any? { _1.equal?(n) } } && body.all? { |s| s.is_a?(Prism::DefNode) || s.is_a?(Prism::AliasMethodNode) || mine.include?(s) }
        mine.each { |n| @edits[n] = -> { "\n" * n.slice.b.count("\n") } }
        @edits[c] = -> { "#{inner(c).force_encoding("UTF-8")}; #{sets.values.last}".b }
      end
    end

    def only_changes?(s, mine)
      return true if mine.any? { _1.equal?(s) }
      return false unless s.is_a?(Prism::IfNode) || s.is_a?(Prism::UnlessNode)

      raise GiveUp if descendants(s.predicate).any? { |n| n.is_a?(Prism::SelfNode) || n.is_a?(Prism::LocalVariableWriteNode) || (n.is_a?(Prism::CallNode) && n.receiver.nil?) }
      rest = s.is_a?(Prism::IfNode) ? s.subsequent : s.else_clause
      rest = rest.statements if rest.is_a?(Prism::ElseNode)
      [s.statements, rest].compact.all? { |b| b.is_a?(Prism::StatementsNode) ? b.body.all? { only_changes?(_1, mine) } : only_changes?(b, mine) }
    end

    # n が動いた後の each。本体を覚えて、番号を変える文を返す
    def version(n)
      if n.is_a?(Prism::DefNode)
        check_body(n)
      else
        names = n.is_a?(Prism::UndefNode) ? n.names : arguments(n)
        raise GiveUp unless names.size == 1 && names[0].is_a?(Prism::SymbolNode) && names[0].unescaped == "each"
        gone = @versions.each_index.select { |i| @versions[i].nil? }.map(&:succ)
        raise GiveUp if n.is_a?(Prism::CallNode) && n.name == :remove_method && gone.any?
        n = nil
      end
      @versions << n
      set = "#{STATE} = #{@versions.size}"
      # もうない each は、なくせない
      set = "(#{PREFIX}out_of_model(\"Range#each that changes between two calls of next\") if #{STEPPED}; #{set})" if stepped_calls.any?
      gone&.any? ? "(raise(NameError, \"undefined method 'each' for class 'Range'\") if #{gone.map { |i| "#{STATE}.equal?(#{i})" }.join(" || ")}; #{set})" : set
    end

    def check_body(d)
      ps = d.parameters
      raise GiveUp if ps && (ps.block || ps.keywords.any? || ps.keyword_rest || (ps.requireds + ps.posts).any? { !_1.is_a?(Prism::RequiredParameterNode) } || ps.rest.is_a?(Prism::ImplicitRestNode) || heredocs_in?(ps))
      inside = d.body ? descendants(d.body) : []
      raise GiveUp if inside.any? do |x|
        case x
        when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::BlockArgumentNode, Prism::RedoNode, Prism::RetryNode then true
        when Prism::YieldNode then arguments(x).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } || arguments(x).empty? || heredocs_in?(x)
        when Prism::CallNode then x.receiver.nil? && !own_reader?(x) && (x.name == :block_given? || %i[proc lambda].include?(x.name) || NAMES.include?(x.name) || Range.method_defined?(x.name) || !Object.private_method_defined?(x.name) && !top_method?(x.name))
        else x.class.name.match?(/InstanceVariable|ClassVariable/)
        end
      end
      # 本体は1つのメソッドに並べるので、変数の名前が、ほかの本体の呼び出しを隠さないこと
      (@bodies ||= []) << [d.locals, inside.filter_map { |x| x.name if x.is_a?(Prism::CallNode) && x.variable_call? && !own_reader?(x) }]
      raise GiveUp if @bodies.combination(2).any? { |(a, b), (c, e)| (a & e).any? || (c & b).any? }
      inside.grep(Prism::SelfNode).each { |s| @edits[s] = -> { "@r" } }
      inside.each { |x| @edits[x] = -> { "@r.#{x.name}" } if own_reader?(x) }
    end

    # Range の両端などを読む、レシーバのない呼び出し
    def own_reader?(x) = x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[begin end first last min max exclude_end? size].include?(x.name) && x.arguments.nil? && x.block.nil? && !top_method?(x.name)

    def top_method?(name) = @nodes.grep(Prism::DefNode).any? { |d| d.name == name && d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ProgramNode) }

    # 捕まえた例外の `e.name`。each がないときの例外だけに答える（意味論は、ほかの例外の name を持たない）
    def error_names
      return if @versions.none?(&:nil?)

      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :name && only_rescued?(n.receiver) && n.arguments.nil? && n.block.nil? && !n.safe_navigation?

        @edits[n] = -> { "#{help(:name)}(#{n.receiver.name})" }
      end
    end

    # each を中で呼ぶ操作のうち、扱わないものがないこと
    def check_operations
      # Enumerator の size は、Range なら each を呼ばずに決まる
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :size && n.receiver && !n.receiver.is_a?(Prism::ParenthesesNode) } && @nodes.grep(Prism::CallNode).any? { |n| n.block.nil? && BLOCKLESS.include?(n.name) && blockless?(n.name, arguments(n)) }
      raise GiveUp if @nodes.any? do |n|
        case n
        when Prism::DefNode then NAMES.include?(n.name) && !(n.name == :each && range_body?(n)) && (CORE_NAMES.include?(owner_name(n)) || owner_name(n).nil? && !singleton_def?(n))
        when Prism::ClassNode then n.superclass.is_a?(Prism::ConstantReadNode) && n.superclass.name == :Range
        when Prism::SymbolNode, Prism::StringNode
          up = @parent[n]
          up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
          NAMES.include?(n.unescaped.b.to_sym) && (up.is_a?(Prism::BlockArgumentNode) || (up.is_a?(Prism::CallNode) && CoreFacts::NAMED.include?(up.name)))
        when Prism::CallNode
          # 例外の receiver は、意味論が持たない
          next true if n.name == :receiver && n.receiver && n.arguments.nil? && @versions.any?(&:nil?)

          CoreFacts::NAMED.include?(n.name) && !%i[inject reduce].include?(n.name) && n.arguments && !arguments(n)[0].respond_to?(:unescaped)
        when Prism::AliasMethodNode then [n.new_name, n.old_name].any? { |x| !x.is_a?(Prism::SymbolNode) || x.unescaped == "each" } && range_body?(n)
        when Prism::SplatNode then !n.expression.nil? && !n.expression.is_a?(Prism::ArrayNode) && !rest_variable?(n.expression)
        end
      end
      IMPLICIT_CALLERS["each"].each { |ks, ops| raise GiveUp if ks.split.include?("Range") && ops.split.any? { |op| !handled?(op) && used_operation?(op) } }
    end

    # `e.next`・`e.peek`。意味論の Enumerator は初めから回し直すので、each の中身が値を渡すだけで、`next` の後に each が変わらないときだけ読める
    def stepped_calls = @stepped_calls ||= @nodes.grep(Prism::CallNode).select { |n| STEPS.include?(n.name) && n.receiver && n.arguments.nil? && n.block.nil? }

    def steps
      return if stepped_calls.empty? || @edits.empty?
      raise GiveUp unless @versions.compact.all? { |d| d.body.nil? || descendants(d.body).all? { |x| QUIET.any? { |k| x.is_a?(k) } } }

      stepped_calls.each do |n|
        raise GiveUp if n.safe_navigation?

        was = @edits[n]
        @edits[n] = -> { "(#{STEPPED} = true; ".b + (was ? instance_exec(&was) : inner(n)) + ")".b }
      end
    end

    def handled?(op) = STEPS.any? { |s| op == "#{s}@Enumerator" } || NAMES.include?(op.sub(/@Enumerator\z/, "").to_sym) || %w[%splat %rescue include?@Enumerator member?@Enumerator].include?(op) || (op == "new" && !code.match?(/\b(?:Set|Enumerator|Hash)\b/n))

    # `def f(*r)` の r
    def rest_variable?(e) = e.is_a?(Prism::LocalVariableReadNode) && enclosing(e, Prism::DefNode)&.parameters&.rest.then { |r| r.is_a?(Prism::RestParameterNode) && r.name == e.name } && @nodes.grep(Prism::LocalVariableWriteNode).none? { |w| w.name == e.name }

    def owner_name(n) = enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.name

    # --- 呼び出し ---

    def walk(n)
      if n.receiver.nil?
        # 組み込みのクラスやモジュールを開いた中の `map { … }` は、self が Range でありうる
        return unless CORE_NAMES.include?(owner_name(n)) && enclosing(n, Prism::DefNode)
        raise GiveUp if n.variable_call? && !n.name.end_with?("?") && enclosing(n, Prism::DefNode).locals.include?(n.name)
      end
      return if n.receiver ? never?(n.receiver) : @edits.key?(n)

      as = arguments(n)
      raise GiveUp if n.safe_navigation? || heredocs_in?(n) || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) } || n.attribute_write?
      return if as.empty? && n.block.nil? && %i[first last].include?(n.name)
      # 自作の sum には、省いた初めの値が渡ってしまう
      raise GiveUp if n.name == :sum && method_names.include?(:sum)
      # 引数の数の例外は、each を呼ぶ前に起きる
      if n.name == :sum && as.size > 1
        raise GiveUp if n.receiver.nil? || n.block.is_a?(Prism::BlockArgumentNode)

        return @edits[n] = -> { "(#{[n.receiver, *as].map { |x| text(x) }.join("; ")}; raise(ArgumentError, \"wrong number of arguments (given #{as.size}, expected 0..1)\"))" }
      end
      # ブロックを書かなければ Enumerator を返すもののうち、作らないもの
      raise GiveUp if n.block.nil? && %i[find detect find_index take_while drop_while].include?(n.name) && as.empty?
      raise GiveUp if n.name == :zip && (as.empty? || !as.all?(Prism::ArrayNode))
      raise GiveUp if %i[first last].include?(n.name) && (as.size != 1 || n.block)
      # 定義し直した each を、ブロックなしで呼ぶと、Enumerator ではなく本体が動く
      raise GiveUp if n.name == :each && (n.block.nil? || (n.block.is_a?(Prism::BlockArgumentNode) && !n.block.expression.is_a?(Prism::SymbolNode)))
      values(n) if n.block
      @edits[n] = -> { called(n, as) }
    end

    LITERALS = [Prism::ArrayNode, Prism::HashNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::IntegerNode, Prism::FloatNode, Prism::SymbolNode].freeze

    # Range でないと、書いた形からわかる値か。`([a, b]).max` のかっこは外して見る（CRuby も配列を作らずに比べるので、関数に渡すと `<=>` の順が変わる）
    def never?(r)
      inner = r
      inner = inner.body.body[0] while inner.is_a?(Prism::ParenthesesNode) && inner.body.is_a?(Prism::StatementsNode) && inner.body.body.size == 1
      return true if inner.is_a?(Prism::ArrayNode) || LITERALS.any? { |k| r.is_a?(k) }

      r.is_a?(Prism::CallNode) && %i[to_a entries keys values to_s inspect map sort].include?(r.name) && r.receiver && !(r.block.nil? && r.name == :map) &&
        !redefined?(r.name)
    end

    # このファイルが name というメソッドを作るかもしれないか（`def`・`attr_reader :name`・`Struct.new(:name)` など）
    def redefined?(name) = @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |n| n.is_a?(Prism::DefNode) ? n.name == name : n.unescaped == name.to_s }

    def values(n)
      return unless @many[true] && RAW.include?(n.name)

      ps = n.block.is_a?(Prism::BlockNode) ? n.block.parameters : raise(GiveUp)
      return if ps.nil?
      raise GiveUp unless ps.is_a?(Prism::BlockParametersNode) && ps.parameters && ps.parameters.compact_child_nodes.size == ps.parameters.requireds.size
      return if ps.parameters.requireds.size >= 2
      raise GiveUp if @many[false] || !n.receiver.is_a?(Prism::ParenthesesNode)

      # 引数が1つのブロックは、1つ目の値だけを受け取る
      x = temp
      @edits[ps.parameters] = -> { "#{inner(ps.parameters).force_encoding("UTF-8")}, #{x}" }
    end

    def called(n, as)
      recv = n.receiver ? text(n.receiver) : "self".b
      args = as.map { |a| text(a) }
      name = n.name
      given = n.block
      return "#{help(:ends)}(#{recv}).#{name}".b if ENDS.include?(name) && as.empty? && given.nil?
      return "#{help(:ends)}(#{recv}).reverse_each #{text(given)}".b if name == :reverse_each && given.is_a?(Prism::BlockNode)
      raise GiveUp if name == :reverse_each
      return sum(n, recv, args) if name == :sum
      raise GiveUp if (name == :first || (name == :min && given.nil?)) && @many[true] && @many[false]
      return "#{help(:first)}(#{recv}, #{args[0]})".b if name == :first
      return "#{help(:least)}(#{recv}, #{args[0]})".b if name == :min && given.nil?
      return bounded(recv, as, args, n) if BOUNDS.key?(name) || name == :entries

      if given.nil? && blockless?(name, as)
        # 意味論の Enumerator は、`to_a` などのブロックの値に、CRuby と違うものを返す
        raise GiveUp if @answered

        return blockless(name, recv, args)
      end
      return forwarded(n, recv, args) if given.is_a?(Prism::BlockArgumentNode) && !given.expression.is_a?(Prism::SymbolNode)

      plain(name, recv, given.is_a?(Prism::BlockArgumentNode) ? [*args, text(given)] : args, given.is_a?(Prism::BlockNode) ? text(given) : nil)
    end

    def blockless?(name, as) = BLOCKLESS.include?(name) && as.size == ({ each_slice: 1, each_cons: 1, each_with_object: 1 }[name] || 0)

    # 引数を先に読んでから、両端を見る
    def bounded(recv, as, args, n)
      k = n.name == :entries ? :to_a : n.name
      raise GiveUp if n.block.is_a?(Prism::BlockArgumentNode)

      tail = " ".b << text(n.block) if n.block
      kept = as.all? { |a| constant?(a) }
      r, v = temp, temp unless kept
      return "#{help(k)}(#{recv}, #{args[0]})".b if k == :last

      out = "#{help(k)}(#{kept ? recv : r}, #{!n.block.nil?})".b
      out << ".#{n.name}#{"(#{kept ? args.join(", ") : v})" if args.any?}#{tail}".b
      kept ? out : "(#{r} = #{recv}; #{v} = #{args.join(", ")}; #{out})".b
    end

    # 整数の Range の sum は、ブロックがなく、初めの値が Float でなければ、each を呼ばない。ほかは、CRuby の Enumerable#sum と同じ順に足す
    def sum(n, recv, args)
      raise GiveUp if n.block.is_a?(Prism::BlockNode) && descendants(n.block).any? { |x| [Prism::BreakNode, Prism::ReturnNode, Prism::RedoNode, Prism::YieldNode].any? { |k| x.is_a?(k) } }

      f = case n.block
          when nil then "nil"
          when Prism::BlockNode then "proc #{text(n.block).force_encoding("UTF-8")}"
          else block_value(n.block)
          end
      "#{help(:sum)}(#{recv}, #{args[0] || 0}, #{f})".b
    end

    # `&x` の x。Proc か nil だけを扱う
    def block_value(b) = "#{help(:block)}(#{text(b.expression)})"

    # `&x` を受け取る呼び出し。x が nil なら、ブロックのない呼び出しになる
    def forwarded(n, recv, args)
      r, f = temp, temp
      vs = args.map { temp }
      xs = %i[each_with_index each_with_object inject reduce].include?(n.name) ? "x, y" : "x"
      sets = ["#{r} = #{recv}", *vs.zip(args).map { |v, a| "#{v} = #{a}" }, "#{f} = #{block_value(n.block)}"]
      none = blockless?(n.name, args) ? blockless(n.name, r, vs) : plain(n.name, r, vs, nil)
      "(#{sets.join("; ")}; #{f}.nil? ? #{none} : #{plain(n.name, r, vs, "{ |#{xs}| #{f}.call(#{xs}) }")})".b
    end

    def blockless(name, recv, args)
      help(:walk)
      "#{help("enum_#{name}")}(#{[recv, *args].join(", ")})".b
    end

    def plain(name, recv, args, block)
      if SIZED.include?(name) && args.size == 1
        r, v = temp, temp
        help(:size)
        none = "#{WALK}_none(#{r}, #{v}) ? #{r} : " if name == :each_cons
        out = "(#{r} = #{recv}; #{v} = #{args[0]}; #{none}#{help(:walk)}(#{r}).#{name}(#{WALK}_size(#{r}, #{v}))#{" #{block}" if block})".b
      else
        out = "#{help(:walk)}(#{recv}).#{name}#{"(#{args.join(", ")})" if args.any?}#{" #{block}" if block}".b
      end
      SELVES.include?(name) && name != :each ? "#{help(:back)}(#{out})".b : out
    end

    def help(k)
      @used << k
      @used << :walk if k == :sum
      @used << :first if k == :least
      k == :walk ? WALK : "#{WALK}_#{k}"
    end

    # --- 定義 ---

    INTS = "r.begin.is_a?(Integer) && r.end.is_a?(Integer)"

    def definitions
      out = ["#{STATE} = 0", "class #{CLASS}; include Enumerable; def initialize(r); @r = r; end; def #{PREFIX}range = @r; def each; #{branches}; end; end"]
      out << "def #{WALK}(r) = r.is_a?(Range) ? #{CLASS}.new(r) : r"
      out << "def #{WALK}_back(r) = r.is_a?(#{CLASS}) ? r.#{PREFIX}range : r" if @used.include?(:back) || @used.any?(/\Aenum_each_/)
      out << "def #{WALK}_ends(r) = !r.is_a?(Range) || #{INTS} ? r : #{PREFIX}out_of_model(\"a method of a Range without integer ends beside Range#each\")" if @used.include?(:ends)
      out << sum_text if @used.include?(:sum)
      out << "def #{WALK}_block(f) = f.nil? || f.is_a?(Proc) ? f : #{PREFIX}out_of_model(\"a block argument that is not a Proc\")" if @used.include?(:block)
      out << "def #{WALK}_name(e) = e.is_a?(NoMethodError) && e.message == \"#{MISSING}\" ? :each : #{PREFIX}out_of_model(\"the name of another exception\")" if @used.include?(:name)
      # n が Range の size より大きければ、each_cons(n) は each を呼ばず、each_slice(n) の n は size になる。size が 0 なら、each_slice は1つにまとめる（100 万個より多く渡す each は、意味論では動かしきれない）
      if @used.include?(:size) || @used.any?(/\Aenum_each_(?:slice|cons)\z/)
        out << "def #{WALK}_size(r, n); return n if !r.is_a?(Range) || !n.is_a?(Integer) || n <= 0; s = r.size; s.is_a?(Integer) && s < n ? (s.equal?(0) ? 1000000 : s) : n; end"
        out << "def #{WALK}_none(r, n); return false if !r.is_a?(Range) || !n.is_a?(Integer) || n <= 0; s = r.size; s.is_a?(Integer) && s < n; end"
      end
      # Range の min(n) は、ブロックがなければ first(n) と同じ
      out << "def #{WALK}_least(r, n); return r.min(n) unless r.is_a?(Range); raise(RangeError, \"cannot get the minimum of beginless range\") if r.begin.nil?; #{WALK}_first(r, n); end" if @used.include?(:least)
      out << first_text if @used.include?(:first)
      BOUNDS.each_key { |k| out << bound_text(k) if @used.include?(k) }
      # `yield` の値を使うクラスは、Enumerable のクラスより前に置かないと、意味論が受け取らない
      made = @used.uniq.grep(/\Aenum_/).map { |k| enumerator_text(k.delete_prefix("enum_").to_sym) }
      "#{[*made, *out].join("; ")};"
    end

    # ブロックのない呼び出しが返す Enumerator。回すたびに、そのとき効いている each を呼ぶ
    def enumerator_text(name)
      with = { each_slice: true, each_cons: true, each_with_object: true }[name]
      xs, one = %i[each_with_index each_with_object].include?(name) ? ["x, y", "each_with_index"] : %w[x each]
      arg = SIZED.include?(name) ? "(#{WALK}_size(@w.#{PREFIX}range, @a))" : "(@a)"
      call = "@w.#{name}#{arg if with} { |#{xs}| yield(#{xs}) }"
      call = "#{WALK}_back(#{call})" if SELVES.include?(name)
      call = "#{WALK}_none(@w.#{PREFIX}range, @a) ? @w.#{PREFIX}range : #{call}" if name == :each_cons
      "class Enumerator#{PREFIX}walk_#{name}; def initialize(w#{", a" if with}); @w = w; #{"@a = a; " if with}end; def #{one}; #{call}; end; end; " \
        "def #{WALK}_enum_#{name}(r#{", a" if with}) = r.is_a?(Range) ? Enumerator#{PREFIX}walk_#{name}.new(#{WALK}(r)#{", a" if with}).to_enum(:#{one}) : r.#{name}#{"(a)" if with}"
    end

    def branches
      cases = @versions.each_with_index.map { |d, i| "elsif #{STATE}.equal?(#{i + 1}); #{d ? body_text(d) : missing}" }
      "if #{STATE}.equal?(0); @r.each { |x| yield x }; @r; #{cases.join("; ")}; end"
    end

    def body_text(d)
      count = (d.parameters&.requireds || []).size + (d.parameters&.posts || []).size
      if count.positive?
        rest = d.parameters.rest || d.parameters.optionals.any?
        return "raise(ArgumentError, \"wrong number of arguments (given 0, expected #{count}#{"+" if rest})\")"
      end
      set = optional_text(d.parameters)
      return "#{set}nil" if d.body.nil?

      descendants(d.body).grep(Prism::YieldNode).each { |y| @edits[y] = -> { "yield([#{arguments(y).map { |a| text(a) }.join(", ")}])" } if arguments(y).size > 1 }
      t = inner(d.body)
      # rescue や ensure が付いた本体の位置は、def の初めから end まで
      if d.body.is_a?(Prism::BeginNode) && d.body.begin_keyword_loc.nil?
        from = (d.rparen_loc || d.name_loc).end_offset
        t = "begin\n".b + render(from, d.end_keyword_loc.start_offset, d.body.compact_child_nodes) + "\nend".b
      end
      "(#{set}#{one_line(t.force_encoding("UTF-8")).force_encoding("UTF-8")})"
    end

    # 渡されない引数の、はじめの値
    def optional_text(ps)
      return "" if ps.nil?

      out = ps.optionals.map { |o| "#{o.name} = (#{text(o.value).force_encoding("UTF-8")}); " }
      out << "#{ps.rest.name} = []; " if ps.rest&.name
      out.join
    end

    MISSING = "undefined method 'each' for an instance of Range"

    def missing = "raise(NoMethodError, \"#{MISSING}\")"

    # Float を足すところからは、CRuby と同じ、誤差を別に持つ足し方（Kahan-Babuska）にする
    def sum_text
      "def #{WALK}_sum(r, v, f); return f.nil? ? r.sum(v) : r.sum(v) { |x| f.call(x) } if !r.is_a?(Range) || (f.nil? && #{INTS} && !v.is_a?(Float)); on = v.is_a?(Float); c = 0.0; " \
        "#{WALK}(r).each { |x| x = f.call(x) unless f.nil?; if x.is_a?(Float) && v.is_a?(Integer); v = v.to_f; on = true; end; " \
        "if on && (x.is_a?(Float) || x.is_a?(Integer)); x = x.to_f; #{PREFIX}out_of_model(\"sum of a value that is not finite\") unless v.finite? && x.finite?; " \
        "t = v + x; c += v.abs >= x.abs ? (v - t) + x : (x - t) + v; v = t; else; #{PREFIX}out_of_model(\"sum of a Float and a Rational\") if on && x.is_a?(Rational); v = v + x; on = false; end; nil }; on ? v + c : v; end"
    end

    # `r.first(n)`。each から次の値を受け取ったときに、足りているかを見る
    def first_text
      n = "n.is_a?(Integer) ? n : n.is_a?(Float) ? n.to_i : #{PREFIX}out_of_model(\"first with a count that is not a number\")"
      "def #{WALK}_first(r, n); return r.first(n) if !r.is_a?(Range) || #{STATE}.equal?(0); raise(RangeError, \"cannot get the first element of beginless range\") if r.begin.nil?; n = #{n}; " \
        "raise(ArgumentError, \"negative array size (or size too big)\") if n < 0; raise(ArgumentError, \"array size too big\") if n > 1152921504606846975; " \
        "out = []; #{WALK}(r).each { |x| break if n <= 0; out << x#{"[0]" if @many[true]}; n -= 1; nil }; out; end"
    end

    # 両端がないときの例外。Range が自分で持つメソッドが、each を呼ぶ前に見る
    BOUNDS = {
      to_a: [["end", "cannot convert endless range to an array", nil]],
      last: [["end", "cannot get the last element of endless range", nil]],
      min: [["begin", "cannot get the minimum of beginless range", nil], ["end", "cannot get the minimum of endless range with custom comparison method", "f"]],
      max: [["end", "cannot get the maximum of endless range", nil], ["begin", "cannot get the maximum of beginless range with custom comparison method", "f"]]
    }.freeze

    def bound_text(k)
      checks = BOUNDS.fetch(k).map { |side, message, only| "raise(RangeError, \"#{message}\") if r.is_a?(Range) && r.#{side}.nil?#{" && #{only}" if only}; " }
      return "def #{WALK}_last(r, n); return r.last(n) if !r.is_a?(Range) || #{STATE}.equal?(0); #{checks.join}#{WALK}(r).to_a.last(n); end" if k == :last

      # 整数の Range の max(n) は、each を呼ばない
      whole = "return r if r.is_a?(Range) && !f && (r.begin.nil? || r.begin.is_a?(Integer)) && r.end.is_a?(Integer); " if k == :max
      rest = "#{PREFIX}out_of_model(\"max(n) of a Range without integer ends beside Range#each\") if r.is_a?(Range) && !f; " if k == :max
      "def #{WALK}_#{k}(r, f); #{whole}#{checks.join}#{rest}#{WALK}(r); end"
    end
  end
end
