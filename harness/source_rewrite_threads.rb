# frozen_string_literal: true

require_relative "source_rewrite_thread_effects"
require_relative "source_rewrite_thread_queues"
require_relative "source_rewrite_thread_shared"

module SourceRewrite
  # `Thread.new { … }`（docs/decisions/2026-12-24-thread.md）。
  #
  # 意味論は、いくつもの計算が切り替わりながら進むことを扱わない。どの順に切り替わっても結果が同じだと文面から言えるファイルだけを、
  # `Thread.new` のところで本体を最後まで動かす、1本のプログラムにする。
  #
  #   t = Thread.new(3) { |n| n * n }
  #   → t = (a = 3; Thread.new(proc { proc { |n| n * n }.call(a) }, 2))    # 代わりのクラス。値か例外を覚え、join・value で渡す
  #
  # 読むスレッドは次のどちらか。1本でも外れれば、ファイルの全体を書き換えない。
  #
  # - :now   作ってすぐに待つ（`Thread.new { … }.value`、`t = Thread.new { … }` の次の文が `t.join`）。待つ側は止まっているので、何をしてもよい
  # - :apart 独立（ThreadEffects）。外に書かず、出力もしない。同じ Mutex の中で負でない Integer を足し込むのだけはよい
  #
  # :apart のスレッドを作ってから待ち終わるまでの間に、その本体が読むかもしれないものを、ほかの所が書き換えると、結果は順による。文面からは
  # 決まらないので、書き換えうる式に `__sr_still(…)` の印を付け、待っていないスレッドがある間に通ったら対象外で止める。
  class ThreadPass < Pass
    include Prelude
    include ThreadEffects
    include ThreadQueues
    include ThreadShared

    # 本体を proc に移すか、順によらないと言えなくなるもの
    HIDDEN = Regexp.new("\\b(?:#{%w[cause caller caller_locations backtrace backtrace_locations full_message binding ObjectSpace TracePoint set_trace_func instance_eval
      instance_exec class_eval class_exec module_eval module_exec eval last_match callcc BasicObject refine exit exit! abort at_exit trap throw SystemExit Interrupt SignalException
      Ractor Timeout Monitor MonitorMixin ConditionVariable SizedQueue ThreadGroup Process IO File Dir Socket local_variables instance_variables instance_variable_get
      instance_variable_set instance_methods methods remove_method undef_method remove_const].join("|")})(?![\\w?!])|\\$(?:[@~&'`+1-9<>]|_\\b)|\\$(?:ERROR_POSITION|LAST_MATCH_INFO)", Regexp::NOENCODING)
    STARTS = %i[new start fork].freeze
    # 代わりのクラスにあるクラスの関数
    CLASS_METHODS = %i[current main pass report_on_exception report_on_exception= abort_on_exception abort_on_exception=].freeze
    LOCALS = %i[[] []= key? keys thread_variable_get thread_variable_set thread_variable?].freeze
    # 代わりのクラスで、呼んだら対象外で止めるもの
    MISSING = (Thread.instance_methods(false) - LOCALS - %i[join value alive? status stop? name name= priority priority= report_on_exception report_on_exception= inspect to_s raise]).freeze
    OUTPUTS = %i[puts p print printf putc pp require require_relative attr_reader attr_writer attr_accessor private public protected module_function private_constant private_class_method
                 public_class_method include extend prepend alias_method define_method raise loop report_on_exception= yield call abort_on_exception= flush sync=].freeze
    # オブジェクトのインスタンス変数を見せるもの
    SHOWS = %i[inspect p pp dup clone dump format sprintf printf %].freeze
    LOCKS = %i[synchronize lock unlock try_lock locked? owned?].freeze
    # 自分だけが持つ入れ物（`ts = []`）に使ってよい呼び出し。値が入れ物そのものになるものは、値を使わないときだけ
    ASKS = %i[size length empty? count sum min max first last [] at dig fetch include? any? all? none? map collect flat_map select filter reject find sort sort_by reverse uniq compact zip
              inject reduce join inspect key? keys values values_at take drop].freeze
    FILLS = %i[<< push append []= each each_with_index each_value each_pair reverse_each store concat clear].freeze

    private

    def plan
      return unless code.match?(/\bThread\b/n)

      threads = @nodes.grep(Prism::CallNode).select { |n| thread?(n) }
      return if threads.empty? && @nodes.grep(Prism::ConstantReadNode).none? { |n| n.name == :Thread && !@parent[n].is_a?(Prism::ConstantPathNode) }
      raise GiveUp if visible_code.match?(HIDDEN)

      # `Thread::Mutex`・`Thread::Queue`
      @nodes.grep(Prism::ConstantPathNode).each { |n| @edits[n] = -> { n.name.to_s } if thread_const?(n.parent) && %i[Mutex Queue].include?(n.name) }
      check_uses
      @sites = {}.compare_by_identity
      threads.each { |n| @sites[n] = at_once?(n) ? :now : :apart }
      threads.each { |n| check_body(n.block) if n.block }
      index_effects
      apart = threads.select { |n| @sites[n] == :apart && n.block }
      index_queues(apart)
      apart.each { |n| check_isolated(n.block) }
      check_passing
      check_sums
      shared_edits
      threads.each { |n| @edits[n] = -> { started(n) } }
      owners
      idle_calls
      report_flags
      waiting_loops
      variables_of_threads
      locks if @nodes.grep(Prism::CallNode).any? { |n| mutex_new?(n) }
      guards(apart) if apart.any?
      prepend_definitions { class_text(apart.any?) }
    end

    # SyncPass が置いた、ロックの持ち主を見る2つの def（source_rewrite_sync.rb の OWNERS）
    def owners
      @nodes.grep(Prism::DefNode).each do |d|
        case d.name
        when :"#{PREFIX}me" then @edits[d] = -> { "def #{d.name} = $#{PREFIX}thread" }
        when :"#{PREFIX}alive" then @edits[d] = -> { "def #{d.name}(t) = t.alive?" }
        end
      end
    end

    # SyncPass が置いた代わりのクラスの Monitor と、対象外で止めるときの説明、`m.exit`（Monitor か、対象外で止める Thread#exit）を除いた文面
    def visible_code
      own = code.gsub(/#{PREFIX}out_of_model\("[^"]*"\)/n, "nil").gsub(/(?:(?<!Kernel)\.|\bdef )exit\b(?!!)/n, ".nil?")
      own.include?("class Monitor; def #{PREFIX}library") ? own.gsub(/\bMonitor(?:Mixin)?\b/n, "nil") : own
    end

    def thread_const?(n) = n.is_a?(Prism::ConstantReadNode) && n.name == :Thread

    def thread?(n) = n.is_a?(Prism::CallNode) && STARTS.include?(n.name) && thread_const?(n.receiver)

    # Thread の定数と、代わりのクラスにないものの使い方
    def check_uses
      @nodes.each do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode
          raise GiveUp if %w[Thread Object Kernel Mutex Queue BasicObject Class Module].include?(n.constant_path.slice) || (n.is_a?(Prism::ClassNode) && thread_const?(n.superclass))
        when Prism::ConstantPathNode then raise GiveUp if n.name == :Thread || (thread_const?(n.parent) && !%i[Mutex Queue].include?(n.name))
        when Prism::ConstantWriteNode then raise GiveUp if n.name == :Thread
        when Prism::ConstantReadNode then raise GiveUp if n.name == :Thread && !named_use?(n)
        when Prism::GlobalVariableReadNode
          # `$!` はスレッドごとに別
          raise GiveUp if %i[$! $ERROR_INFO].include?(n.name) && enclosing(n, Prism::DefNode, Prism::LambdaNode, Prism::BlockNode)
        when Prism::CallNode then check_call(n)
        end
      end
    end

    def check_call(n)
      as = arguments(n)
      raise GiveUp if thread_const?(n.receiver) && !STARTS.include?(n.name) && !CLASS_METHODS.include?(n.name)
      raise GiveUp if %i[abort_on_exception=].include?(n.name) && !as[0].is_a?(Prism::FalseNode)
      # 引数のない raise は `$!` を投げ直す。同じ本体の rescue の中だけ。受け手があれば Thread#raise かもしれない
      raise GiveUp if n.name == :raise && (n.receiver || (n.arguments.nil? && !enclosing(n, *SCOPES, Prism::RescueNode).is_a?(Prism::RescueNode)))
      if n.name == :respond_to? && enclosing(n, Prism::DefNode)&.name == :"#{RespondPass::ASK}_by_table"
        # RespondPass が置いた、名前が実行時に決まる問い合わせ。代わりの Thread のクラスには、ないメソッドがある
        o = text(n.receiver)
        @edits[n] = -> { "(#{o}.is_a?(Thread) || #{o} == Thread ? #{PREFIX}out_of_model(\"asking a Thread about a name\") : #{inner(n)})" }
      elsif n.name == :respond_to?
        raise GiveUp unless as[0].is_a?(Prism::SymbolNode) && !Thread.method_defined?(as[0].unescaped.to_sym)
      end
      # Fiber と Enumerator の続きは、作ったスレッドの中だけで動く
      raise GiveUp if %i[next peek next_values peek_values rewind].include?(n.name) && n.receiver && as.empty? && elsewhere?(n)
      raise GiveUp if n.name == :resume && elsewhere?(n) && !own_fiber?(n.receiver)
      raise GiveUp if n.name == :fork && !thread_const?(n.receiver)
      raise GiveUp if thread_const?(n.receiver) && n.name == :current && code.match?(/\bFiber\b/n)
    end

    # いちばん内側の、n を本体に含む Thread.new（なければ nil）
    def thread_of(n)
      n = @parent[n] while n && !thread?(n)
      n
    end

    # main でないスレッドで動くかもしれない所か
    def elsewhere?(n)
      return true if enclosing(n, Prism::DefNode, Prism::LambdaNode) || thread_of(n)

      # スレッドの本体が受け取ったブロックや proc を呼ぶなら、main に書いたブロックもそこで動きうる
      @calls_out = @nodes.of(Prism::YieldNode, Prism::CallNode).any? { |x| (x.is_a?(Prism::YieldNode) || (x.is_a?(Prism::CallNode) && x.name == :call)) && thread_of(x) } if @calls_out.nil?
      @calls_out && !enclosing(n, Prism::BlockNode).nil?
    end

    # `Fiber.new { … }.resume` か、同じスレッドの本体で `Fiber.new` を入れた変数
    def own_fiber?(r)
      made = ->(x) { x.is_a?(Prism::CallNode) && x.name == :new && x.receiver.is_a?(Prism::ConstantReadNode) && x.receiver.name == :Fiber }
      return true if made[r]
      return false unless r.is_a?(Prism::LocalVariableReadNode)

      scope = scope_of(r)
      writes = @nodes.select { |w| LOCAL_WRITES.any? { |k| w.is_a?(k) } && w.name == r.name && scope_of(w).equal?(scope) }
      writes.any? && writes.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && made[w.value] && thread_of(w).equal?(thread_of(r)) }
    end

    def named_use?(n)
      up = @parent[n]
      return true if up.is_a?(Prism::WhenNode) || up.is_a?(Prism::ConstantPathNode) || (up.is_a?(Prism::CallNode) && n.equal?(up.receiver))

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && %i[is_a? kind_of? instance_of? === ==].include?(c.name)
    end

    # 本体の return・break（LocalJumpError になる）と、変数の名前が隠れて使われる書き方
    def check_body(b)
      raise GiveUp unless b.is_a?(Prism::BlockNode) && !heredocs_in?(@parent[b])

      as = arguments(@parent[b])
      raise GiveUp if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      descendants(b).drop(1).each do |x|
        case x
        when Prism::ReturnNode then raise GiveUp unless [Prism::DefNode, Prism::LambdaNode].any? { |k| (d = enclosing(x, k)) && within?(d, b) }
        when Prism::BreakNode, Prism::RedoNode then raise GiveUp if enclosing(x, Prism::WhileNode, Prism::UntilNode, Prism::ForNode, Prism::BlockNode, Prism::LambdaNode).equal?(b)
        when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::FlipFlopNode then raise GiveUp
        end
      end
    end

    # --- すぐに待つスレッド ---

    def waits?(n) = n.is_a?(Prism::CallNode) && %i[join value].include?(n.name) && n.arguments.nil? && n.block.nil? && !n.safe_navigation?

    def at_once?(n)
      up = @parent[n]
      return true if waits?(up) && up.receiver.equal?(n)
      return false unless up.is_a?(Prism::LocalVariableWriteNode) && (list = @parent[up]).is_a?(Prism::StatementsNode)

      # t が本体の中で見えると、代入が済んだかどうかで変わる
      following = list.body[list.body.index { |s| s.equal?(up) } + 1]
      first = following && first_step(following)
      waits?(first) && first.receiver.is_a?(Prism::LocalVariableReadNode) && first.receiver.name == up.name && first.receiver.depth == up.depth &&
        n.block && descendants(n.block).none? { |x| x.respond_to?(:name) && x.name == up.name && x.class.name.include?("LocalVariable") }
    end

    # n を動かすとき、いちばん先に動く `t.join`・`t.value`
    def first_step(n)
      return n if waits?(n) && n.receiver.is_a?(Prism::LocalVariableReadNode)

      case n
      when Prism::CallNode then n.receiver ? first_step(n.receiver) : (arguments(n)[0] && first_step(arguments(n)[0]))
      when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode then first_step(n.value)
      when Prism::ArrayNode then n.elements[0] && first_step(n.elements[0])
      when Prism::ParenthesesNode, Prism::BeginNode
        s = n.is_a?(Prism::BeginNode) ? n.statements : n.body
        s.is_a?(Prism::StatementsNode) ? first_step(s.body[0]) : nil
      when Prism::RescueModifierNode then first_step(n.expression)
      when Prism::InterpolatedStringNode
        part = n.parts.find { |x| !x.is_a?(Prism::StringNode) }
        part.is_a?(Prism::EmbeddedStatementsNode) && part.statements ? first_step(part.statements.body[0]) : nil
      end
    end

    # --- 文面 ---

    def started(n)
      return "raise(ThreadError, \"must be called with a block\")" if n.block.nil?

      names = arguments(n).map { |a| [temp, a] }
      block = n.block
      body = "proc #{block.opening}".b + render(block.opening_loc.end_offset, block.location.end_offset, [block.parameters, block.body].compact)
      body = body.sub(/\Aproc \{/n, "proc {".b)
      run = names.empty? ? body : "proc { ".b + body + ".call(#{names.map(&:first).join(", ")}) }".b
      call = "Thread.new(".b + run + ", #{@sites[n] == :now ? 3 : (@late[n] ? 4 : 2)})".b
      names.empty? ? call : "(".b + names.map { |x, a| "#{x} = (".b + text(a) + "); ".b }.join + call + ")".b
    end

    # 値を使わない `sleep 0.01`。順によらないので、待たなくてよい
    def idle_calls
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.receiver.nil? && n.name == :sleep && !@defs.key?(:sleep)
        raise GiveUp unless timed?(n) && void?(n)

        @edits[n] = -> { "#{PREFIX}pause(#{text(arguments(n)[0])})" }
        @pauses = true
      end
    end

    # `Thread.pass while t.alive?`。独立なスレッドは終わるまで待っても順によらない（ほかの `alive?` は、待っていなければ対象外で止める）
    def waiting_loops
      @nodes.grep(Prism::WhileNode).each do |n|
        next unless n.is_a?(Prism::WhileNode) && (c = n.predicate).is_a?(Prism::CallNode) && c.name == :alive? && arguments(c).empty? && c.receiver.is_a?(Prism::LocalVariableReadNode)
        next unless n.statements.nil? || n.statements.body.all? { |s| s.is_a?(Prism::CallNode) && ((thread_const?(s.receiver) && s.name == :pass) || (s.receiver.nil? && s.name == :sleep)) }

        @edits[c] = -> { "#{PREFIX}thread_running(#{text(c.receiver)})" }
        @waits = true
      end
    end

    # `t[:k]`・`t[:k] = v`・`t[:k] ||= v`。クラス Thread に `def []` を足す書き換えはないので、スレッドかもしれない受け手だけを、ふつうの名前で呼ぶ
    def variables_of_threads
      raise GiveUp if code.match?(/:\[\]/n)

      @nodes.of(Prism::CallNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexOperatorWriteNode, Prism::IndexTargetNode).each do |n|
        case n
        when Prism::CallNode
          next unless %i[[] []=].include?(n.name) && maybe_thread?(n.receiver)

          size = n.name == :[] ? 1 : 2
          as = arguments(n)
          next if as.size > size
          raise GiveUp if as.size < size || n.block || n.safe_navigation? || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }

          @edits[n] = -> { aref(n.receiver, n.name == :[] ? "aref" : "aset", as.map { |a| text(a) }) }
          @indexed = :any unless current?(n.receiver)
          @indexed ||= :current
        when Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexOperatorWriteNode
          next unless maybe_thread?(n.receiver)
          raise GiveUp unless arguments(n).size == 1 && constant?(arguments(n)[0]) && (current?(n.receiver) || read_only?(n.receiver)) && n.block.nil?

          @edits[n] = lambda do
            k = text(arguments(n)[0])
            old = aref(n.receiver, "aref", [k])
            new = ->(v) { aref(n.receiver, "aset", [k, v]) }
            v = text(n.value)
            case n
            when Prism::IndexOrWriteNode then "(#{old} || #{new[v]})"
            when Prism::IndexAndWriteNode then "(#{old} && #{new[v]})"
            else new["(#{old} #{n.binary_operator} (#{v}))"]
            end
          end
          @indexed = :any unless current?(n.receiver)
          @indexed ||= :current
        when Prism::IndexTargetNode then raise GiveUp if maybe_thread?(n.receiver)
        end
      end
    end

    def current?(n) = n.is_a?(Prism::CallNode) && thread_const?(n.receiver) && %i[current main].include?(n.name)

    def aref(receiver, how, args)
      args = args.map { |a| a.dup.force_encoding("UTF-8") }
      # Thread のメソッドの名前は、OperatorPass がトップレベルに置く __sr_aref・__sr_aset と重ならないようにする
      return "#{text(receiver).force_encoding("UTF-8")}.#{PREFIX}local_#{how}(#{args.join(", ")})" if current?(receiver)

      "#{PREFIX}thread_#{how}(#{[text(receiver).dup.force_encoding("UTF-8"), *args].join(", ")})"
    end

    # n の値がスレッドかもしれないか。値を作る文面の中に、スレッドかもしれない変数か式が1つでもあれば真にする
    def maybe_thread?(n)
      @flows ||= flows
      descendants(n).any? { |x| source?(x) || ((k = flow_key(x)) && @flows[k]) || (x.is_a?(Prism::CallNode) && @structs[x.name] && @flows[[:arguments, nil, nil]]) }
    end

    def source?(x) = thread?(x) || current?(x)

    # 値の出どころの名前: 変数の key か、このファイルのメソッドの値、proc を呼んだ値
    def flow_key(x)
      case x
      when Prism::CallNode
        return [:result, nil, nil] if x.name == :call
        return [:ivar, nil, :"@#{x.name}"] if @structs[x.name] && arguments(x).empty? && !@defs.key?(x.name)

        [:def, nil, x.name] if @defs.key?(x.name)
      when Prism::YieldNode then [:result, nil, nil]
      else key_of(x) if x.class.name.end_with?("ReadNode")
      end
    end

    # スレッドが流れ込むかもしれない変数・メソッドの値・引数を、増えなくなるまで集める
    def flows
      found = {}
      @flows = found
      edges = []
      @nodes.each do |n|
        case n
        when Prism::LocalVariableTargetNode, Prism::InstanceVariableTargetNode, Prism::GlobalVariableTargetNode, Prism::ConstantTargetNode
          w = enclosing(n, Prism::MultiWriteNode, Prism::ForNode, Prism::RescueNode, Prism::StatementsNode)
          edges << [flow_target(n), [w]] unless w.is_a?(Prism::StatementsNode)
        when Prism::DefNode then edges << [[:def, nil, n.name], [n.body].compact]
        when Prism::LambdaNode, Prism::BlockNode then edges << [[:result, nil, nil], [n.body].compact]
        when Prism::CallNode
          # 入れ物に入れる: `ts << t`・`h[k] = t`・`o.items = t`
          k = n.receiver && flow_target(unwrap(n.receiver))
          name = n.name == :new ? :initialize : n.name
          edges << [k, arguments(n)] if k
          edges << [[:ivar, nil, :"@#{n.name.to_s.delete_suffix("=")}"], arguments(n)] if n.attribute_write?
          edges << [@defs.key?(name) ? [:arguments, nil, name] : [:arguments, nil, nil], arguments(n)] unless k || (n.receiver.nil? && !@defs.key?(name) && OUTPUTS.include?(name)) || thread?(n)
          edges << [[:arguments, nil, name], arguments(n)] if k && @defs.key?(name)
        when Prism::YieldNode then edges << [[:arguments, nil, nil], arguments(n)]
        else
          k = n.respond_to?(:value) && flow_target(n)
          edges << [k, [n.value]] if k
        end
      end
      loop do
        added = false
        edges.each do |k, froms|
          next if found[k] || froms.none? { |f| maybe_thread?(f) }

          found[k] = added = true
        end
        # ブロックとメソッドの引数。ブロックは受け手からも来る
        @nodes.each do |n|
          next unless n.class.name.include?("ParameterNode") && n.respond_to?(:name) && n.name

          b = enclosing(n, *SCOPES)
          k = [:local, (@scope_ids[b] ||= [b, @scope_ids.size])[1], n.name]
          next if found[k]

          call = @parent[b]
          from = found[[:arguments, nil, nil]] || (b.is_a?(Prism::DefNode) && found[[:arguments, nil, b.name]])
          from ||= !b.is_a?(Prism::DefNode) && call.is_a?(Prism::CallNode) && [call.receiver, *arguments(call)].any? { |x| x && maybe_thread?(x) }
          found[k] = added = true if from
        end
        break unless added
      end
      found
    end

    def flow_target(n)
      case n
      when Prism::ConstantWriteNode, Prism::ConstantTargetNode then [:const, nil, n.name]
      when Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableTargetNode then [:ivar, nil, n.name]
      when Prism::GlobalVariableOrWriteNode, Prism::GlobalVariableAndWriteNode, Prism::GlobalVariableTargetNode then [:gvar, nil, n.name]
      else key_of(n)
      end
    end

    # `Thread.report_on_exception = v` は、`def self.x=` を読めないので、ふつうの名前で呼ぶ
    def report_flags
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && thread_const?(n.receiver) && %i[report_on_exception= abort_on_exception=].include?(n.name)

        @edits[n] = -> { "Thread.#{PREFIX}#{n.name.to_s.delete_suffix("=")}(#{text(arguments(n)[0])})" }
      end
    end

    # スレッドの中から、待っている側が持つ Mutex を使うと、CRuby は止まるか例外になる。1本のプログラムでは、自分が持つ Mutex に見えるので、確かめる
    def locks
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && LOCKS.include?(n.name) && n.receiver

        r = n.receiver
        was = @edits[r]
        @edits[r] = -> { "#{PREFIX}lock(".b + (was ? instance_exec(&was) : inner(r)) + ", :#{n.name})".b }
        @locks = true
      end
    end

    # --- 待っていない独立なスレッドがある間に通ってはいけない式 ---

    def guards(apart)
      check_definitions(apart)
      bodies = apart.map(&:block)
      sums = @sums.values.flat_map { |s| s.nodes.keys }
      @nodes.each do |n|
        next if sums.any? { |x| x.equal?(n) } || !(kind = guarded?(n)) || bodies.any? { |b| within?(n, b) }
        raise GiveUp if heredocs_in?(n) || kind == :never || inside_target?(n)

        was = @edits[n]
        block = n.is_a?(Prism::CallNode) && n.block.is_a?(Prism::BlockNode)
        if (s = @bags&.[](n)) then was = -> { s.table ? "#{PREFIX}shown(#{n.name}, #{s.table})" : "#{PREFIX}bag(#{n.name})" } end
        @edits[n] = -> { "#{"(#{PREFIX}still(nil); " if block}#{PREFIX}still((".b + (was ? instance_exec(&was) : inner(n)) + "))#{")" if block}".b }
      end
      sums.each { |n| @edits[n] = -> { "#{n.name} = #{PREFIX}sum(#{n.name}, ".b + text(n.value) + ")".b } }
    end

    def inside_target?(n) = @parent[n].is_a?(Prism::MultiWriteNode) && !n.equal?(@parent[n].value)

    # 独立な本体が読むものを変えうるか（:never は、印を付けられない形）
    def guarded?(n)
      case n
      when *LOCAL_WRITES
        return false unless @reads.locals[key = local(n)] || @sums.key?(key)

        n.is_a?(Prism::LocalVariableTargetNode) ? :never : true
      when Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode then @sums.key?(key_of(n)) || @owned.key?(key_of(n)) || shared_read?(n)
      when Prism::ConstantReadNode then shared_read?(n)
      when Prism::InstanceVariableWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode, Prism::InstanceVariableTargetNode
        return false unless @reads.ivars[n.name] || @reads.all_ivars || @sums.key?([:ivar, nil, n.name])

        n.is_a?(Prism::InstanceVariableTargetNode) ? :never : true
      when Prism::GlobalVariableWriteNode, Prism::GlobalVariableOperatorWriteNode, Prism::GlobalVariableOrWriteNode, Prism::GlobalVariableAndWriteNode, Prism::GlobalVariableTargetNode
        return false unless @reads.gvars[n.name] || @sums.key?([:gvar, nil, n.name])

        n.is_a?(Prism::GlobalVariableTargetNode) ? :never : true
      when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode
        @reads.heap && !kept?(n.receiver)
      when Prism::CallTargetNode, Prism::IndexTargetNode then @reads.heap && :never
      when Prism::CallNode then shows_sum?(n) || (@reads.heap && changes?(n))
      else false
      end
    end

    # 足し込んでいる途中のインスタンス変数を、attr_reader・attr_writer や、オブジェクトの表示・複製で見るかもしれないか
    def shows_sum?(n)
      return false unless (@sum_names ||= @sums.keys.select { |k| k[0] == :ivar }.to_h { |k| [k[2].to_s.delete_prefix("@").to_sym, true] }).any?

      symbol = n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode) ? n.block.expression.unescaped.to_sym : nil
      return true if @sum_names[n.name.to_s.delete_suffix("=").to_sym] || @sum_names[symbol]

      SHOWS.include?(symbol) || (SHOWS.include?(n.name) && [n.receiver, *arguments(n)].compact.any? { |x| !immediate?(x) && !text?(x) })
    end

    def text?(x) = x.is_a?(Prism::StringNode) || x.is_a?(Prism::InterpolatedStringNode) && x.parts.all? { |y| y.is_a?(Prism::StringNode) || (y.is_a?(Prism::EmbeddedStatementsNode) && y.statements) }

    # 組み込みのメソッドを呼んで、何かを書き換えるかもしれないか。このファイルの def は、中の式に印が付く
    def changes?(n)
      return false if @queue_calls[n]
      return false if @edits[n] && !LOCKS.include?(n.name) && !n.attribute_write?
      return false if thread_const?(n.receiver) || (n.receiver.is_a?(Prism::CallNode) && thread_const?(n.receiver.receiver)) || LOCKS.include?(n.name) || OUTPUTS.include?(n.name)
      return false if @structs[n.name] && arguments(n).empty?
      return true if %i[inject reduce].include?(n.name) && arguments(n).any?(Prism::SymbolNode)
      return true if n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression.is_a?(Prism::SymbolNode) && !harmless?(n.block.expression.unescaped.to_sym)

      !harmless?(n.name) && !kept?(n.receiver)
    end

    def harmless?(name) = @known[name] || @structs[name] || (@defs.key?(name) && !BUILTIN.key?(name))

    # 独立な本体からは見えない入れ物か（スレッドを並べる `ts = []` など）。変数を、入れ物の中身を読み書きする呼び出しの受け手にだけ使う
    def kept?(n)
      key = key_of(n) or return false
      return false if @reads.locals[key] || @reads.ivars[key[2]] || @reads.gvars[key[2]] || @reads.consts[key[2]] || @reads.all_ivars || (key[0] == :ivar && @structs[key[2].to_s.delete_prefix("@").to_sym])

      (@kept ||= {}).fetch(key) do
        @kept[key] = (key[0] != :local || !parameter?(key)) && @writes[key].any? && fresh_writes?(key, nil, []) && @nodes.all? do |r|
          next true unless r.class.name.end_with?("ReadNode") && key_of(r) == key

          seen_only?(r)
        end
      end
    end

    # 入れ物の変数 r を、中身を読み書きする呼び出しの受け手にだけ使っているか
    def contents_only?(r)
      up = @parent[r]
      up.is_a?(Prism::CallNode) && r.equal?(up.receiver) && !@defs.key?(up.name) && !(up.block.is_a?(Prism::BlockArgumentNode) && !up.block.expression.is_a?(Prism::SymbolNode)) &&
        ((ASKS.include?(up.name) && (up.block || !%i[map collect flat_map select filter reject find sort_by].include?(up.name))) || (FILLS.include?(up.name) && void?(up)))
    end

    # 独立な本体が呼ぶメソッドと読む定数は、最初のスレッドを作る前に定義が済んでいるか
    def check_definitions(apart)
      late = @nodes.of(Prism::DefNode, Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode).select do |d|
        case d
        when Prism::DefNode then @visited.key?(d)
        when Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode then @reads.consts[d.is_a?(Prism::ConstantWriteNode) ? d.name : d.constant_path.slice[/\w+\z/].to_sym]
        end
      end
      first = apart.map { |n| n.location.start_offset }.min
      late.select { |d| d.location.start_offset > first }.each do |d|
        stmt = d
        stmt = @parent[stmt] until @parent[@parent[stmt]].is_a?(Prism::ProgramNode)
        raise GiveUp unless defines_only?(stmt)
      end
    end

    # --- 代わりのクラス ---

    # state は 0: main、1: 動いている、2: 動き終わったが、まだだれも待っていない（独立なスレッド）、3: 待ち終わった、
    # 4: まだ動かしていない（Queue から取り出すスレッド。値が要るか、空の Queue から取り出すときに動かす）
    def class_text(apart)
      stop = ->(why) { "#{PREFIX}out_of_model(\"#{why}\")" }
      used = @nodes.grep(Prism::CallNode).to_h { |n| [n.name, true] }
      @nodes.grep(Prism::BlockArgumentNode).each { |n| used[n.expression.unescaped.to_sym] = true if n.expression.is_a?(Prism::SymbolNode) }
      g = ->(x) { "$#{PREFIX}#{x}" }
      out = +"class Thread; def __sr_library = nil; def initialize(step, state); @state = 1; @value = nil; @error = nil; @locals = {}; @variables = {}; "
      out << "@name = nil; @priority = 0; @report = #{g["report"]}; "
      late = @late&.any?
      out << "if state == 4; @state = 4; @step = step; #{g["live"]} += 1; #{g["late"]} << self; else; #{PREFIX}run(step, state); end; end; def #{PREFIX}run(step, state); " if late
      out << "before = #{g["thread"]}; #{g["thread"]} = self; "
      out << "apart = #{g["apart"]}; #{g["apart"]} = true if state == 2; " if apart
      out << "held = #{g["held"]}; #{g["held"]} = []; " if @locks
      out << "begin; @value = step.call; rescue Exception => e; @error = e; ensure; #{g["thread"]} = before; #{"#{g["apart"]} = apart; " if apart}end; "
      out << "#{stop["a Thread that ends with a locked Mutex"]} if #{g["held"]}.any? { |m| m.locked? }; #{g["held"]} = held; " if @locks
      out << "@state = state; #{"#{g["live"]} += 1 if state == 2; " if apart}end; "
      out << "def #{PREFIX}start; if @state == 4; @state = 1; #{g["live"]} -= 1; #{PREFIX}run(@step, 2); end; end; " if late
      out << "def join(limit = nil); #{"#{PREFIX}start if limit.nil?; " if late}#{stop["Thread#join of a Thread that has not ended"]} if @state < 2; "
      if apart
        out << "if @state == 2; #{stop["Thread#join with a time limit"]} unless limit.nil?; #{stop["Thread#join in a Thread that runs side by side"]} if #{g["apart"]}; @state = 3; #{g["live"]} -= 1; end; "
      end
      out << "raise @error if @error; self; end; def value; join; #{"#{stop["a Queue as the value of a Thread"]} if @value == :#{PREFIX}queue; " if @hidden}@value; end; "
      busy = apart ? "#{stop["the state of a Thread that may still run"]} if @state == 2#{" || @state == 4" if late}; " : ""
      out << "def alive?; #{busy}@state < 2; end; " if used[:alive?] || used[:"#{PREFIX}alive"]
      out << "def #{PREFIX}finish; #{"#{PREFIX}start; " if late}#{"if @state == 2; #{stop["waiting in a Thread that runs side by side"]} if #{g["apart"]}; @state = 3; #{g["live"]} -= 1; end; " if apart}alive?; end; " if @waits
      out << "def status; #{busy}return (self.equal?(#{g["thread"]}) ? +\"run\" : #{stop["Thread#status of a waiting Thread"]}) if @state < 2; @error ? nil : false; end; " if used[:status]
      out << "def stop?; #{busy}return (self.equal?(#{g["thread"]}) ? false : #{stop["Thread#stop? of a waiting Thread"]}) if @state < 2; true; end; " if used[:stop?]
      out << "def name = @name; " if used[:name]
      out << "def name=(v); @name = v; end; " if used[:name=]
      out << "def priority = @priority; " if used[:priority]
      out << "def priority=(v); #{stop["Thread#priority="]}; end; " if used[:priority=]
      out << "def report_on_exception = @report; " if used[:report_on_exception]
      out << "def report_on_exception=(v); @report = v ? true : false; end; " if used[:report_on_exception=]
      if @indexed || (LOCALS - %i[[] []=]).any? { used[_1] }
        out << "def #{PREFIX}key(k); #{"#{stop["the variables of a Thread that may still run"]} if @state == 2#{" || @state == 4" if late}; " if @reads.current}return k.to_sym if k.is_a?(Symbol) || k.is_a?(String); raise(TypeError, k.inspect + \" is not a symbol nor a string\"); end; "
        k = "#{PREFIX}key(k)"
        out << "def #{PREFIX}local_aref(k) = @locals[#{k}]; def #{PREFIX}local_aset(k, v); k = #{k}; v.nil? ? @locals.delete(k) : @locals[k] = v; v; end; " if @indexed
        out << "def keys; #{"#{stop["the variables of a Thread that may still run"]} if @state == 2#{" || @state == 4" if late}; " if @reads.current}@locals.keys; end; " if used[:keys]
        out << "def key?(k) = @locals.key?(#{k}); " if used[:key?]
        out << "def thread_variable_get(k) = @variables[#{k}]; " if used[:thread_variable_get]
        out << "def thread_variable_set(k, v); k = #{k}; v.nil? ? @variables.delete(k) : @variables[k] = v; end; " if used[:thread_variable_set]
        out << "def thread_variable?(k) = @variables.key?(#{k}); " if used[:thread_variable?]
      end
      MISSING.each { |m| out << "def #{m}(*as) = #{stop["Thread##{m}"]}; " if used[m] }
      out << "def inspect = #{stop["a Thread shown as a String"]}; "
      out << "def self.current = #{g["thread"]}; def self.main = #{g["main"]}; def self.pass = nil; " if used[:current] || used[:main] || used[:pass] || @shared&.any?
      out << "def self.report_on_exception = #{g["report"]}; def self.#{PREFIX}report_on_exception(v); #{g["report"]} = v ? true : false; v; end; " if code.include?("report_on_exception")
      out << "def self.abort_on_exception = false; def self.#{PREFIX}abort_on_exception(v) = v; def abort_on_exception = false; " if code.include?("abort_on_exception")
      out << "end; "
      out << "#{g["live"]} = 0; #{g["apart"]} = false; " if apart
      out << "#{g["late"]} = []; " if @late&.any?
      out << "#{g["held"]} = []; " if @locks
      out << "#{g["report"]} = true; #{g["thread"]} = nil; #{g["main"]} = Thread.new(proc { nil }, 0); #{g["thread"]} = #{g["main"]};"
      if apart
        out << " def #{PREFIX}still(v); #{stop["a value that a running Thread may read is changed"]} if #{g["live"]} > 0 && !#{g["apart"]}; v; end;"
      end
      out << queue_text(stop) if @queues&.any?
      out << shared_text(stop) if apart
      if @sums.any? || out.include?("#{PREFIX}sum_at")
        out << " def #{PREFIX}sum(a, b); #{stop["a sum of values other than small non-negative Integers under a Mutex"]} unless a.is_a?(Integer) && b.is_a?(Integer) && b >= 0 && a + b < 4611686018427387904; a + b; end;"
      end
      out << " def #{PREFIX}thread_aref(r, k) = r.is_a?(Thread) ? r.#{PREFIX}local_aref(k) : r[k]; def #{PREFIX}thread_aset(r, k, v); r.is_a?(Thread) ? r.#{PREFIX}local_aset(k, v) : r[k] = v; v; end;" if @indexed == :any
      out << " def #{PREFIX}thread_running(t) = t.is_a?(Thread) ? t.#{PREFIX}finish : t.alive?;" if @waits
      out << " def #{PREFIX}pause(n); #{stop["sleep with a negative time"]} if n < 0; nil; end;" if @pauses
      out << lock_text(apart, stop, g) if @locks
      out
    end

    # Mutex の受け手。ほかのクラスの値なら、そのまま返す
    def lock_text(apart, stop, g)
      " def #{PREFIX}lock(m, how); return m unless m.class.name == \"Thread::Mutex\"; " \
        "#{"#{stop["the state of a Mutex that a running Thread may hold"]} if #{g["live"]} > 0 && (how == :locked? || how == :try_lock); " if apart}" \
        "return m if #{g["thread"]}.equal?(#{g["main"]}); " \
        "#{stop["a Mutex held by another Thread"]} if m.locked? && !#{g["held"]}.any? { |x| x.equal?(m) }; " \
        "#{g["held"]} << m if how == :lock || how == :try_lock; m; end;"
    end
  end
end
