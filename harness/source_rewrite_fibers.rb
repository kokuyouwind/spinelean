# frozen_string_literal: true

require_relative "source_rewrite_added_methods"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_generators"
require_relative "source_rewrite_fiber_control"

module SourceRewrite
  # `Fiber.new { … Fiber.yield v … }`（docs/decisions/2026-12-24-fiber.md）。
  #
  # 意味論は、途中で止めた計算を値として持たない。そこで本体を `Fiber.yield` のところで区切り、続きの場所（pc）と変数を覚える proc にする。
  #
  #   f = Fiber.new { a; x = Fiber.yield(1); b }
  #   → f = proc { pc = 0; x = nil; r = nil
  #                Fiber.new(proc { |v, as|
  #                  out = nil
  #                  while out.nil?
  #                    if pc == 0; a; out = [true, 1]; pc = 1
  #                    elsif pc == 1; x = v; r = (b); pc = 2
  #                    else out = [false, r]
  #                    end
  #                  end
  #                  out }) }.call
  #
  # `resume` は proc を1回呼ぶ。本体の文はもとの順に1回ずつ動くので、出力や代入があってもよい。
  # `Fiber.yield` は、本体の並び・if・while・loop・times・each・begin などの中に、文面で書いてあるもので区切る。
  # ほかの所にある `Fiber.yield` は、動いたら対象外で止める。`resume` のほかの切り替え方は FiberControl（docs/decisions/2026-12-25-fiber-control.md）。
  class FiberPass < Pass
    include Prelude
    include AddedMethods
    include FiberControl

    # 代わりのクラスにない、クラスの関数とメソッド
    OWN = (Fiber.singleton_methods(false) - %i[yield] - FiberControl::CLASS_METHODS).freeze
    MISSING = (Fiber.instance_methods(false) - %i[resume alive? inspect to_s raise] - FiberControl::CONTROLS).freeze
    # 本体を proc に移すと、見えるものが変わるもの（`$!`・cause・`$~` は Fiber ごとに別になる）
    HIDDEN = Regexp.new("\\b(?:#{%w[cause caller caller_locations backtrace full_message binding Thread ObjectSpace to_ary TracePoint set_trace_func
      instance_eval instance_exec class_eval local_variables instance_variables instance_variable_get instance_variable_set methods instance_methods
      last_match callcc BasicObject method_missing define_method].join("|")})\\b|\\$(?:[!@~&'`+1-9]|_\\b)|\\$(?:ERROR_INFO|ERROR_POSITION|LAST_MATCH_INFO)", Regexp::NOENCODING)
    # 作ったブロックを、呼び出しが終わった後にも持つもの
    KEEPS = %i[proc lambda new define_method lazy to_enum enum_for].freeze
    # ブロックの中に `Fiber.yield` を書いてよい、ふつうのループ
    LOOPS = { loop: 0, times: 0, each: 0, each_with_index: 0, upto: 1, downto: 1 }.freeze
    SCOPES = [Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ProgramNode].freeze
    LOCAL_WRITES = [Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode].freeze

    # `a, (b, *@c) = v` の左に書いてよいもの
    TARGETS = [Prism::MultiWriteNode, Prism::MultiTargetNode, Prism::SplatNode, Prism::LocalVariableTargetNode, Prism::InstanceVariableTargetNode, Prism::GlobalVariableTargetNode].freeze

    # 組み立て中の1つの Fiber。id は変数の名前に入れる番号、parts は番号ごとの文面、at は書き足している番号、jumps は break・next の行き先、guard はいま中にいる
    # `begin … rescue` の、例外を受け取る文面（外側から）、guards は番号ごとの guard、retries は retry の行き先
    Machine = Struct.new(:id, :parts, :names, :jumps, :at, :guard, :guards, :retries)
    Jump = Struct.new(:node, :breaks, :nexts, :dest)

    private

    def plan
      passed, fibers = @nodes.grep(Prism::CallNode).select { |n| fiber?(n) }.partition { |n| !n.block.is_a?(Prism::BlockNode) }
      return if fibers.empty? && passed.empty?
      # ThreadPass が代わりのクラスにした後なら、Thread の本体はもう1本のプログラムの一部
      shown = code.include?("class Thread; def __sr_library") ? code.gsub(/\bThread\b/n, "") : code
      raise GiveUp if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| !adds_methods?(n, ::Fiber, %i[resume alive?]) && (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && %w[Fiber Object Kernel Array Integer Range Proc].include?(n.constant_path.slice) }

      @bodies = fibers.to_h { |n| [n.block, n] }.compare_by_identity
      raise GiveUp unless without_value_evals(shown).scan(HIDDEN).uniq.all? { |w| w == "$!" ? rescued_reads? : only_local?(w) }

      @loops = {}.compare_by_identity
      yields = @nodes.grep(Prism::CallNode).select { |n| fiber_yield?(n) }
      yields.each { |y| place_or_refuse(y) }
      place_transfers
      check_uses(fibers)
      check_passed(passed)
      check_control(fibers + passed)
      @scopes = {}.compare_by_identity
      (@bodies.keys + @loops.keys).each { |b| @scopes[b] = @counter.n += 1 }
      @copies = {}.compare_by_identity
      @nodes.each { |n| rename(n) }
      fibers.each { |n| @edits[n] = -> { machine(n) } }
      passed.each { |n| @edits[n] = -> { passed_machine(n) } }
      @copies.each { |k, names| copied(k, names) }
      prepend_definitions { class_text }
    end

    # HIDDEN の語 w を、ローカル変数の名前にだけ使っているか
    def only_local?(w)
      name = w.to_sym
      w.match?(/\A[a-z]\w*\z/) && @nodes.none? do |n|
        n.is_a?(Prism::SymbolNode) ? n.unescaped == w : n.respond_to?(:name) && n.name == name && !n.class.name.match?(/LocalVariable|Parameter/)
      end
    end

    # `$!` を、Fiber の本体の外の rescue の中でだけ読むか。そこでは、いま受け取った例外になる
    def rescued_reads?
      @nodes.of(Prism::GlobalVariableReadNode, Prism::AliasGlobalVariableNode).all? do |n|
        next false if n.is_a?(Prism::AliasGlobalVariableNode)
        next true if n.name != :$!

        at = enclosing(n, *SCOPES, Prism::RescueNode, Prism::RescueModifierNode)
        clause = at.is_a?(Prism::RescueNode) ? at.statements : at.is_a?(Prism::RescueModifierNode) && at.rescue_expression
        clause && inside?(n, clause) && !inside_body?(n)
      end
    end

    def fiber_const?(n) = n.is_a?(Prism::ConstantReadNode) && n.name == :Fiber

    def fiber?(n) = n.is_a?(Prism::CallNode) && n.name == :new && fiber_const?(n.receiver)

    def fiber_yield?(n) = n.is_a?(Prism::CallNode) && n.name == :yield && fiber_const?(n.receiver) && !@stray&.key?(n)

    # yield から本体までの間が、扱えるループだけか
    def place(y)
      b = y
      loop do
        b = enclosing(b, *SCOPES)
        break if @bodies.key?(b)

        call = @parent[b]
        next @loops[b] = call if unthrown_catch?(b, call)
        raise GiveUp unless b.is_a?(Prism::BlockNode) && call.is_a?(Prism::CallNode) && LOOPS[call.name] == arguments(call).size && call.receiver.nil? == (call.name == :loop) && !call.safe_navigation?
        # 同じ名前のメソッドをこのファイルが定義していれば、組み込みのくり返しとは限らない
        raise GiveUp if defined_names.include?(call.name)
        raise GiveUp if call.name == :loop && code.match?(/\bStopIteration\b|\.\s*(?:next|peek)\b/n) && !quiet_loop?(b)

        @loops[b] = call
      end
    end

    # `catch(:t) { … }` で、:t を投げる throw がファイルのどこにもないもの。ブロックの本体をそのまま動かすのと同じになる
    def unthrown_catch?(b, call)
      return false unless call.is_a?(Prism::CallNode) && call.name == :catch && call.receiver.nil? && b.is_a?(Prism::BlockNode) && b.parameters.nil?

      tag = arguments(call)
      return false unless tag.size == 1 && tag[0].is_a?(Prism::SymbolNode) && !defined_names.include?(:catch) && !defined_names.include?(:throw)

      throws = @nodes.of(Prism::CallNode).select { |n| n.name == :throw }
      @nodes.of(Prism::SymbolNode, Prism::StringNode).none? { |n| n.unescaped.b == "throw" } && !code.match?(/\b(?:send|__send__|public_send|method|eval)\b/n) &&
        throws.all? { |n| (t = arguments(n)[0]).is_a?(Prism::SymbolNode) && t.unescaped != tag[0].unescaped }
    end

    # loop のブロックの中で、StopIteration が起こりえないか（loop はそれを受け取って終わる）
    def quiet_loop?(b)
      # `e.first` なども、Enumerator の本体や自作の each から StopIteration を受け取る
      walks = code.match?(/Enumerator|\b(?:to_enum|enum_for)\b|\bdef\s+each\b/n)
      return false if walks && descendants(b).any? { |x| x.is_a?(Prism::CallNode) && !fiber_yield?(x) && x.name.match?(/\A[a-z]/) && x.name != :loop }

      descendants(b).all? { |x| !x.is_a?(Prism::CallNode) || fiber_yield?(x) || (GeneratorPass::PURE.include?(x.name) && (x.receiver || x.name == :loop) && !defined_names.include?(x.name) && !x.block.is_a?(Prism::BlockArgumentNode)) }
    end

    def arguments(n) = n.arguments&.arguments || []

    # 書き換えが足した Enumerator の each か。ブロックを後まで覚えず、受け手が Enumerator なら fiber_list が動いたときに止める
    def written_each?(d) = d.name == :each && enclosing(d, Prism::ClassNode)&.constant_path&.slice&.start_with?("Enumerator#{PREFIX}")

    # def・alias・alias_method で定義する名前
    def defined_names
      @defined_names ||= @nodes.flat_map do |n|
        case n
        when Prism::DefNode then written_each?(n) ? [] : [n.name]
        when Prism::AliasMethodNode then n.new_name.is_a?(Prism::SymbolNode) ? [n.new_name.unescaped.to_sym] : []
        when Prism::CallNode then n.name == :alias_method ? arguments(n).first(1).filter_map { |a| a.unescaped.to_sym if a.respond_to?(:unescaped) } : []
        else []
        end
      end
    end

    # Fiber の値を、別の名前で持ち回らないか（`F = Fiber; F.new { … }` は代わりのクラスの new になってしまう）
    def named_use?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::ClassNode) && up.constant_path.equal?(n)
      return true if up.is_a?(Prism::WhenNode) || ([Prism::CallNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexOperatorWriteNode].any? { up.is_a?(_1) } && n.equal?(up.receiver))

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && %i[is_a? kind_of? instance_of? === == p puts].include?(c.name)
    end

    # Fiber の値と定数の使い方
    def check_uses(fibers)
      fibers.each { |n| raise GiveUp if !n.block.is_a?(Prism::BlockNode) || heredocs_in?(n) }
      @nodes.of(Prism::ConstantPathNode, Prism::ConstantWriteNode, Prism::ConstantReadNode, Prism::CallNode).each do |n|
        case n
        when Prism::ConstantPathNode, Prism::ConstantWriteNode then raise GiveUp if n.name == :Fiber
        when Prism::ConstantReadNode then raise GiveUp if n.name == :Fiber && !named_use?(n)
        when Prism::CallNode
          raise GiveUp if fiber_const?(n.receiver) && OWN.include?(n.name)
          raise GiveUp if MISSING.include?(n.name) || (n.name == :respond_to? && !known_name?(arguments(n)[0]))
          # 引数のない raise は `$!` を投げ直す。`$!` は Fiber ごとに別なので、同じ本体の rescue の中だけ。受け手があれば Fiber#raise（FiberControl）
          raise GiveUp if n.name == :raise && n.receiver.nil? && (n.arguments.nil? && !enclosing(n, *SCOPES, Prism::RescueNode).is_a?(Prism::RescueNode))
          # Fiber の外の catch には届かない
          raise GiveUp if n.name == :throw && !caught?(n) && (enclosing(n, Prism::DefNode, Prism::LambdaNode) || inside_body?(n))
        end
      end
      @bodies.each_key { |b| check_body(b) }
    end

    def known_name?(n) = n.is_a?(Prism::SymbolNode) && !MISSING.include?(n.unescaped.to_sym) 

    # `catch(:t) { … throw :t … }` と、同じ本体の中に書いてあるか
    def caught?(n)
      b = n
      while (b = enclosing(b, *SCOPES)).is_a?(Prism::BlockNode) && !@bodies.key?(b)
        c = @parent[b]
        return true if c.is_a?(Prism::CallNode) && c.name == :catch && [c, n].map { |x| arguments(x)[0] }.then { |x, y| x.is_a?(Prism::SymbolNode) && y.is_a?(Prism::SymbolNode) && x.unescaped == y.unescaped }
      end
      false
    end

    def inside_body?(n)
      n = @parent[n] while n && !@bodies&.key?(n)
      !n.nil?
    end

    # 本体の return・yield と、変数の名前が隠れて使われる書き方
    def check_body(b)
      descendants(b).drop(1).each do |x|
        case x
        when Prism::ForNode then raise GiveUp if descendants(x).any? { |y| (fiber_yield?(y) || @transfers[y]) && !inside?(y, x.collection) }
        when Prism::ReturnNode then raise GiveUp unless [Prism::DefNode, Prism::LambdaNode].any? { |k| (d = enclosing(x, k)) && inside?(d, b) }
        when Prism::ImplicitNode, Prism::MatchWriteNode, Prism::NumberedParametersNode, Prism::ItParametersNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::FlipFlopNode, Prism::RedoNode then raise GiveUp
        end
      end
    end

    def inside?(n, outer)
      n = @parent[n] while n && !n.equal?(outer)
      !n.nil?
    end

    # --- 変数の名前 ---

    def scope_of(n)
      s = n
      (n.depth + 1).times { s = enclosing(s, *SCOPES) }
      s
    end

    def fresh(scope, name) = "#{PREFIX}f#{@scopes[scope]}_#{name}"

    # 本体と、区切るループのブロックの変数は、proc の外に出して覚える。同じ名前の外の変数とぶつからない名前にする
    def rename(n)
      return unless n.respond_to?(:depth) && n.respond_to?(:name) && n.class.name.include?("LocalVariable") && @scopes.key?(s = scope_of(n))

      # くり返しごとに新しい変数を、後まで残るブロックが覚えていれば、1つにまとめられない
      new = fresh(s, n.name)
      if @loops.key?(s) && (b = kept?(n, s))
        k = b.is_a?(Prism::BlockNode) ? @parent[b] : b
        # ブロックの引数で、ほかに書き換えるところがなければ、値を写せばよい
        raise GiveUp unless (n.is_a?(Prism::LocalVariableReadNode) && only_parameter?(n.name, s) || own_copy?(n.name, s, k, b)) && [Prism::CallNode, Prism::LambdaNode].any? { |c| k.is_a?(c) }
        raise GiveUp if descendants(k).any? { |y| (fiber_yield?(y) || @transfers[y]) && !inside?(y, b) }

        (@copies[k] ||= {})[new] = new = "#{new}_#{@scopes[s]}"
      end
      (@renamed ||= {}.compare_by_identity)[n] = new
      @edits[n] = if LOCAL_WRITES.any? { n.is_a?(_1) }
                    -> { new.b + render(n.name_loc.end_offset, n.location.end_offset, n.compact_child_nodes) }
                  else
                    -> { new }
                  end
    end

    # くり返しのブロック s の引数 name を、1回のくり返しに1度だけ作るブロック b（作る式は k）の中だけで使うか。写しを書き換えても、ほかからは見えない
    def own_copy?(name, s, k, b)
      return false if s.parameters.nil? || @nodes.any?(Prism::RetryNode) || !enclosing(k, *SCOPES, Prism::WhileNode, Prism::UntilNode, Prism::ForNode).equal?(s)

      descendants(s.parameters).any? { |x| x.is_a?(Prism::RequiredParameterNode) && x.name == name } &&
        @nodes.none? { |x| x.class.name.include?("LocalVariable") && x.name == name && scope_of(x).equal?(s) && !inside?(x, b) }
    end

    # 変数 name の値が、くり返しのブロック s の引数として入るだけか
    def only_parameter?(name, s)
      s.locals.include?(name) && @nodes.none? { |x| x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) && x.name == name && scope_of(x).equal?(s) } &&
        descendants(s.parameters).any? { |x| x.is_a?(Prism::RequiredParameterNode) && x.name == name }
    end

    # 覚えたブロックを、くり返しごとの値を写した proc で包む
    def copied(k, names)
      made = @edits[k] || -> { inner(k) }
      @edits[k] = -> { "proc { |#{names.values.join(", ")}| ".b + instance_exec(&made) + " }.call(#{names.keys.join(", ")})".b }
    end

    # 変数を後まで覚えるブロックがあれば、そのいちばん外側のもの
    def kept?(n, scope)
      found = false
      b = enclosing(n, *SCOPES)
      until b.equal?(scope)
        call = @parent[b]
        found = b if b.is_a?(Prism::LambdaNode) || !call.is_a?(Prism::CallNode) || KEEPS.include?(call.name) || defined_names.include?(call.name)

        b = enclosing(b, *SCOPES)
      end
      found
    end

    # --- 本体を区切る ---

    def machine(n)
      b = n.block
      outer = @m
      @m = Machine.new(@counter.n += 1, { 0 => [] }, [], [], 0, [], { 0 => [] }, {}.compare_by_identity)
      result = var
      bind(b, "#{PREFIX}as#{@m.id}")
      last = label
      @m.jumps << Jump.new(b, nil, last, result)
      body(b.body, result)
      go(last)
      parts = @m.parts.reject { |i, _| i == last }.map { |i, lines| "#{i.zero? ? "if" : "elsif"} #{pc} == #{i}; #{guarded(lines.join("; "), @m.guards[i])}" }
      vars = @m.names + b.locals.map { |x| fresh(b, x) }
      out = "#{PREFIX}out#{@m.id}"
      "proc { #{pc} = 0; #{vars.uniq.map { |x| "#{x} = nil; " }.join}Fiber.new(proc { |#{PREFIX}v#{@m.id}, #{PREFIX}as#{@m.id}#{", #{PREFIX}err#{@m.id}" if control?}| #{out} = nil; while #{out}.nil?; ".b +
        parts.join("; ").b + "; else; #{out} = [false, #{result}]; end; end; #{out} }".b + option_text(n) + ") }.call".b
    ensure
      @m = outer
    end

    def pc = "#{PREFIX}pc#{@m.id}"

    def var
      @m.names << (x = temp)
      x
    end

    def label
      @m.parts[i = @m.parts.size] = []
      @m.guards[i] = @m.guard
      i
    end

    def guarded(text, guards) = guards.reverse.reduce(text) { |t, g| "begin; ".b + t + "; ".b + g + "; end".b }

    def start(i) = @m.at = i
    def emit(text) = @m.parts[@m.at] << text.b
    def go(i) = emit("#{pc} = #{i}")

    # cond なら yes、そうでなければ no へ
    def branch(cond, yes, no) = emit("if #{cond}; #{pc} = #{yes}; else; #{pc} = #{no}; end")

    # ブロックの引数に、resume の引数（配列 from）を入れる。2つ以上の引数を取る proc は、渡された1つの配列を分ける
    def bind(b, from)
      return if b.parameters.nil?
      raise GiveUp unless b.parameters.is_a?(Prism::BlockParametersNode) && (ps = b.parameters.parameters)
      raise GiveUp unless ps.optionals.empty? && ps.posts.empty? && ps.keywords.empty? && ps.keyword_rest.nil? && ps.block.nil? && ps.requireds.all?(Prism::RequiredParameterNode)
      raise GiveUp unless ps.rest.nil? || (ps.rest.is_a?(Prism::RestParameterNode) && ps.rest.name)

      names = ps.requireds.map { |x| fresh(b, x.name) }
      if names.size > 1 || (names.any? && ps.rest)
        t = var
        emit("#{t} = #{from}.size == 1 && #{from}[0].is_a?(Array) ? #{from}[0] : #{from}")
        from = t
      end
      names.each_with_index { |x, i| emit("#{x} = #{from}[#{i}]") }
      emit("#{fresh(b, ps.rest.name)} = #{from}.drop(#{names.size})") if ps.rest
    end

    # 中に Fiber.yield か、区切ったループの break・next があるか
    def cut?(n)
      return false if n.nil?

      descendants(n).any? { |x| ((fiber_yield?(x) || @transfers[x]) && own?(x)) || ((x.is_a?(Prism::BreakNode) || x.is_a?(Prism::NextNode)) && @m.jumps.any? { |j| j.node.equal?(target(x)) }) || (x.is_a?(Prism::RetryNode) && @m.retries.key?(retried(x))) }
    end

    # いま組み立てている Fiber の yield か（中の Fiber のものでなく）
    def own?(x)
      b = x
      b = enclosing(b, Prism::BlockNode) until @bodies.key?(b)
      b.equal?(@m.jumps[0].node)
    end

    # break・next の行き先のブロックかループ
    def target(x)
      t = enclosing(x, Prism::WhileNode, Prism::UntilNode, Prism::ForNode, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode)
      # `for x in …` の … は、for の外
      t.is_a?(Prism::ForNode) && inside?(x, t.collection) ? target(t) : t
    end

    # retry がやり直す begin
    def retried(x)
      x = enclosing(x, Prism::RescueNode)
      x = @parent[x] while x.is_a?(Prism::RescueNode)
      x
    end

    # n を動かし、dest があれば値を入れる
    def body(n, dest)
      list = n.nil? ? [] : (n.is_a?(Prism::StatementsNode) ? n.body : [n])
      emit("#{dest} = nil") if list.empty? && dest
      list.each_with_index { |s, i| step(s, i == list.size - 1 ? dest : nil) }
    end

    def step(n, dest)
      return emit(dest ? "#{dest} = (#{plain(n)})" : plain(n)) unless cut?(n)
      return yielded(n, dest) if fiber_yield?(n)
      return transferred(n, dest) if @transfers[n]

      case n
      when Prism::ParenthesesNode then body(n.body, dest)
      when Prism::BeginNode
        n.ensure_clause ? ensured(n, dest) { rescued(n, dest) } : rescued(n, dest)
      when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode, Prism::GlobalVariableWriteNode
        t = value(n.value)
        emit("#{written(n)} = #{t}")
        emit("#{dest} = #{t}") if dest
      when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode
        old = var
        emit("#{old} = #{name = written(n)}")
        t = value(n.value)
        emit("#{name} = #{old} #{n.binary_operator} #{t}")
        emit("#{dest} = #{name}") if dest
      when Prism::MultiWriteNode
        raise GiveUp unless descendants(n).all? { |x| inside?(x, n.value) || TARGETS.any? { |k| x.is_a?(k) } }

        t = value(n.value)
        emit(render(n.location.start_offset, n.value.location.start_offset, n.compact_child_nodes - [n.value]) + t.b)
        emit("#{dest} = #{t}") if dest
      when Prism::CaseNode then choose(n, dest)
      when Prism::IfNode, Prism::UnlessNode then conditional(n, dest)
      when Prism::AndNode, Prism::OrNode
        t = value(n.left)
        emit("#{dest} = #{t}") if dest
        right, after = label, label
        n.is_a?(Prism::AndNode) ? branch(t, right, after) : branch(t, after, right)
        start(right)
        step(n.right, dest)
        go(after)
        start(after)
      when Prism::WhileNode, Prism::UntilNode then repeat(n, dest)
      when Prism::BreakNode, Prism::NextNode then jump(n)
      when Prism::ForNode
        raise GiveUp if cut?(n.index) || cut?(n.statements)

        t = value(n.collection)
        list, last = n.collection.location, n.location
        loop_text = render(last.start_offset, list.start_offset, [n.index]) + t.b + render(list.end_offset, last.end_offset, [n.statements].compact)
        emit(dest ? "#{dest} = (".b + loop_text + ")".b : loop_text)
      when Prism::RetryNode
        go(@m.retries.fetch(retried(n)))
        start(label)
      when Prism::ArrayNode
        raise GiveUp if n.elements.any? { |e| e.is_a?(Prism::SplatNode) || e.is_a?(Prism::KeywordHashNode) }

        list = n.elements.map { |e| value(e) }
        emit("#{dest} = [#{list.join(", ")}]") if dest
      when Prism::CallNode then @loops.key?(n.block) ? iterate(n, dest) : call(n, dest)
      else raise GiveUp
      end
    end

    # 本体の続きの番号を、例外を受け取る文面 text で囲む
    def within_guard(text)
      before = @m.guard
      @m.guard = before + [text.b]
      go(i = label)
      start(i)
      yield i
    ensure
      @m.guard = before
    end

    # `begin … rescue … else … end`
    def rescued(n, dest)
      return body(n.statements, dest) if n.rescue_clause.nil?

      clauses = []
      c = n.rescue_clause
      while c
        raise GiveUp unless c.reference.nil? || c.reference.is_a?(Prism::LocalVariableTargetNode)

        clauses << [c, label, var]
        c = c.subsequent
      end
      other, after = label, label
      text = clauses.map { |x, i, e| "rescue #{x.exceptions.map { |y| text(y).force_encoding("UTF-8") }.join(", ")} => #{e}; #{pc} = #{i}" }.join("; ")
      # Fiber#kill は、どの rescue にも止められない
      text = "rescue FiberKill#{PREFIX}end => #{k = var}; raise(#{k}); #{text}" if control? && kills?
      within_guard(text) do |i|
        @m.retries[n] = i
        body(n.statements, n.else_clause ? nil : dest)
        go(other)
      end
      start(other)
      body(n.else_clause.statements, dest) if n.else_clause
      go(after)
      clauses.each do |x, i, e|
        # 引数のない raise は、いま受け取った例外を投げ直す
        descendants(x.statements).each { |y| @edits[y] = -> { "raise(#{e})" } if y.is_a?(Prism::CallNode) && y.name == :raise && y.receiver.nil? && y.arguments.nil? && enclosing(y, Prism::RescueNode).equal?(x) } if x.statements
        start(i)
        emit("#{text(x.reference)} = #{e}") if x.reference
        body(x.statements, dest)
        go(after)
      end
      start(after)
    end

    # `ensure`。例外で抜けたときは、ensure の本体の後で投げ直す
    def ensured(n, _dest)
      inner = descendants(n)
      raise GiveUp if inner.any? { |x| (x.is_a?(Prism::BreakNode) || x.is_a?(Prism::NextNode)) && @m.jumps.any? { |j| j.node.equal?(target(x)) } }
      raise GiveUp if inner.any? { |x| x.is_a?(Prism::RetryNode) && @m.retries.key?(retried(x)) }

      last, e = label, var
      emit("#{e} = nil")
      within_guard("rescue Exception => #{e}; #{pc} = #{last}") do
        yield
        go(last)
      end
      start(last)
      body(n.ensure_clause.statements, nil)
      emit("raise(#{e}) if #{e}")
      go(after = label)
      start(after)
    end

    # 代入する変数の名前
    def written(n) = @renamed&.[](n) || n.name

    # 区切らない文。begin … end のないブロックの本体（do … rescue … end）は、begin を足す
    def plain(n)
      return text(n) unless n.is_a?(Prism::BeginNode) && n.begin_keyword_loc.nil?

      parts = [n.statements, n.rescue_clause, n.else_clause, n.ensure_clause].compact
      "begin; ".b + render(parts[0].location.start_offset, n.end_keyword_loc.start_offset, parts) + " end".b
    end

    # 値を変数に入れ、その名前（後で変わらない定数なら文面）を返す
    def value(n)
      return text(n) if constant?(n) && !cut?(n)

      t = var
      step(n, t)
      t
    end

    # くり返しの受け手。リテラルの配列も、くり返しの間と終わりの値で同じものを使う
    def held(n)
      return value(n) if [n, *descendants(n)].none? { |x| [Prism::ArrayNode, Prism::HashNode, Prism::StringNode, Prism::InterpolatedStringNode].any? { x.is_a?(_1) } }

      t = var
      step(n, t)
      t
    end

    def yielded(n, dest)
      as = arguments(n)
      return spread(n, dest) if as.any?(Prism::SplatNode) && n.block.nil?
      raise GiveUp if n.block || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      list = as.map { |a| cut?(a) || as.size > 1 ? value(a) : "(#{text(a)})" }
      after = label
      suspend("[true, #{list.size > 1 ? "[#{list.join(", ")}]" : list[0] || "nil"}]", after, dest)
    end

    # `Fiber.yield(1, *xs)`
    def spread(n, dest)
      t = var
      emit("#{t} = #{listed(arguments(n))}")
      suspend("[true, #{t}.size > 1 ? #{t} : #{t}[0]]", label, dest)
    end

    def suspend(out, after, dest)
      emit("#{PREFIX}out#{@m.id} = #{control? ? "#{PREFIX}fiber_yielding(#{out})" : out}")
      go(after)
      start(after)
      thrown
      emit("#{dest} = #{PREFIX}v#{@m.id}") if dest
    end

    def conditional(n, dest)
      cond = cut?(n.predicate) ? value(n.predicate) : text(n.predicate)
      yes, no, after = label, label, label
      n.is_a?(Prism::IfNode) ? branch(cond, yes, no) : branch(cond, no, yes)
      start(yes)
      body(n.statements, dest)
      go(after)
      start(no)
      other = n.is_a?(Prism::IfNode) ? n.subsequent : n.else_clause
      other.is_a?(Prism::ElseNode) ? body(other.statements, dest) : body(other, dest)
      go(after)
      start(after)
    end

    def choose(n, dest)
      raise GiveUp if n.conditions.any? { |w| w.conditions.any? { |c| cut?(c) } }

      t = value(n.predicate) if n.predicate
      arms = n.conditions.map { |w| [w, label] }
      other, after = label, label
      emit("case #{t}; #{arms.map { |w, i| "when #{w.conditions.map { |c| text(c).force_encoding("UTF-8") }.join(", ")}; #{pc} = #{i}; " }.join}else; #{pc} = #{other}; end")
      arms.each do |w, i|
        start(i)
        body(w.statements, dest)
        go(after)
      end
      start(other)
      body(n.else_clause&.statements, dest)
      go(after)
      start(after)
    end

    def repeat(n, dest)
      raise GiveUp if n.begin_modifier? || [n.predicate, *descendants(n.predicate)].any? { |x| x.is_a?(Prism::BreakNode) || x.is_a?(Prism::NextNode) }

      top, inside, done, after = label, label, label, label
      go(top)
      start(top)
      cond = cut?(n.predicate) ? value(n.predicate) : text(n.predicate)
      n.is_a?(Prism::WhileNode) ? branch(cond, inside, done) : branch(cond, done, inside)
      start(inside)
      within(Jump.new(n, after, top, dest)) { body(n.statements, nil) }
      go(top)
      start(done)
      emit("#{dest} = nil") if dest
      go(after)
      start(after)
    end

    def within(jump)
      @m.jumps << jump
      yield
      @m.jumps.pop
    end

    def jump(n)
      j = @m.jumps.find { |x| x.node.equal?(target(n)) }
      stop = n.is_a?(Prism::BreakNode)
      to = stop ? j.breaks : j.nexts
      as = arguments(n)
      raise GiveUp if to.nil? || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

      list = as.map { |a| value(a) }
      # ループの next の値は、使われない
      emit("#{j.dest} = #{list.size > 1 ? "[#{list.join(", ")}]" : list[0] || "nil"}") if j.dest && (stop || j.breaks.nil? || j.breaks == j.nexts)
      go(to)
      start(label)
    end

    # ブロックの中に Fiber.yield のある `n.times { … }`・`xs.each { … }` など
    def iterate(n, dest)
      b = n.block
      return caught(b, dest) if n.name == :catch

      top, inside, again, done, after = label, label, label, label, label
      recv = n.receiver && held(n.receiver)
      limit = value(arguments(n)[0]) if arguments(n).any?
      i, size, stop = var, var, var
      list = %i[each each_with_index].include?(n.name)
      case n.name
      when :times then emit("#{PREFIX}fiber_integer(#{recv}); #{i} = 0")
      when :upto, :downto then emit("#{PREFIX}fiber_integer(#{recv}); #{PREFIX}fiber_integer(#{limit}); #{i} = #{recv}")
      when :each, :each_with_index then emit("#{i} = 0; #{size} = #{PREFIX}fiber_list(#{recv}); #{stop} = #{PREFIX}fiber_stop(#{size})")
      end
      go(top)
      start(top)
      cond = { loop: "true", times: "#{i} < #{recv}", upto: "#{i} <= #{limit}", downto: "#{i} >= #{limit}" }[n.name] || "#{size}.is_a?(Array) ? #{i} < #{size}.size : #{stop}.nil? || #{i} < #{stop}"
      branch(cond, inside, done)
      start(inside)
      @m.names.concat(b.locals.map { |x| fresh(b, x) })
      b.locals.each { |x| emit("#{fresh(b, x)} = nil") }
      if list
        item = "#{size}.is_a?(Array) ? #{size}[#{i}] : #{size}.begin + #{i}"
        t = var
        emit("#{t} = [#{item}#{", #{i}" if n.name == :each_with_index}]")
        bind(b, t)
      elsif n.name != :loop || b.parameters
        emit("#{t = var} = [#{i unless n.name == :loop}]")
        bind(b, t)
      end
      within(Jump.new(b, after, again, dest)) { body(b.body, nil) }
      go(again)
      start(again)
      emit("#{i} #{n.name == :downto ? "-" : "+"}= 1") unless n.name == :loop
      go(top)
      start(done)
      emit("#{dest} = #{recv || "nil"}") if dest
      go(after)
      start(after)
    end

    # だれも投げない catch のブロック。本体を1度動かす
    def caught(b, dest)
      after = label
      @m.names.concat(b.locals.map { |x| fresh(b, x) })
      b.locals.each { |x| emit("#{fresh(b, x)} = nil") }
      within(Jump.new(b, after, after, dest)) { body(b.body, dest) }
      go(after)
      start(after)
    end

    # 止まっているあいだに別の値を入れられない定数か
    def class_name?(n) = n.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ConstantWriteNode).none? { |w| w.name == n.name }

    # 受け手か引数に Fiber.yield のある呼び出し。左から順に値を変数に入れてから呼ぶ
    def call(n, dest)
      as = arguments(n)
      raise GiveUp if n.safe_navigation? || n.block || n.attribute_write? || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      recv = n.receiver && (class_name?(n.receiver) ? text(n.receiver) : value(n.receiver))
      list = as.map { |a| value(a) }
      out = if recv.nil? then "#{n.name}(#{list.join(", ")})"
            elsif n.name == :[] then "#{recv}[#{list.join(", ")}]"
            elsif n.name.match?(/\A[a-z_A-Z]/) then "#{recv}.#{n.name}(#{list.join(", ")})"
            elsif list.size == 1 then "#{recv} #{n.name} #{list[0]}"
            elsif n.name == :! then "!#{recv}"
            else raise GiveUp
            end
      emit(dest ? "#{dest} = (#{out})" : out)
    end

    # --- Fiber の代わりのクラス ---

    def class_text
      stop = ->(why) { "#{PREFIX}out_of_model(\"#{why}\")" }
      return control_text(stop) + loop_text(stop) if control?

      "class FiberError < StandardError; end; class Fiber; def __sr_library = nil; def initialize(step); @step = step; @state = 0; end; " \
        "def resume(*as); #{"#{stop["resume of a frozen Fiber"]} if frozen?; " if code.match?(/freeze/n)}" \
        "raise(FiberError, \"attempt to resume a terminated fiber\") if @state == 2; " \
        "raise(FiberError, $#{PREFIX}fiber.equal?(self) ? \"attempt to resume the current fiber\" : \"attempt to resume a resuming fiber\") if @state == 1; " \
        "@state = 1; before = $#{PREFIX}fiber; $#{PREFIX}fiber = self; done = false; " \
        "begin; out = @step.call(as.size > 1 ? as : as[0], as); done = true; ensure; $#{PREFIX}fiber = before; @state = 2 unless done; end; " \
        "@state = out[0] ? 0 : 2; out[1]; end; " \
        "def alive? = @state != 2; " \
        "def inspect = #{stop["a Fiber shown as a String"]}; end; $#{PREFIX}fiber = nil; " + loop_text(stop)
    end

    def loop_text(stop)
      "def #{PREFIX}fiber_integer(n) = n.is_a?(Integer) ? n : #{stop["Fiber.yield in a loop over a value that is not an Integer"]}; " \
        "def #{PREFIX}fiber_list(v); return v if v.is_a?(Array) || (v.is_a?(Range) && v.begin.is_a?(Integer) && (v.end.nil? || v.end.is_a?(Integer))); " \
        "#{stop["Fiber.yield in each of a value other than an Array and a Range of Integers"]}; end; " \
        "def #{PREFIX}fiber_stop(v) = v.is_a?(Range) && v.end ? v.end - v.begin + (v.exclude_end? ? 0 : 1) : nil;"
    end
  end
end
