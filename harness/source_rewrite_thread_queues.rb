# frozen_string_literal: true

module SourceRewrite
  # 独立なスレッド（ThreadEffects）が使ってよい Queue と、1本だけが書き込む入れ物（docs/decisions/2026-12-24-thread-queue.md）。
  #
  # Queue は、1本が積み（閉じるのも同じ1本）、1本が取り出し、取り出すのが待つ `pop` だけなら、取り出す値の列は切り替わる順によらない。
  # 長さや空かどうかを見る呼び出しは、スレッドの本体にあれば読まず、main にあれば、
  # 待っていないスレッドがある間に通ったとき対象外で止める。値を変数に入れたり渡したりする Queue も、だれが使うかわからないので読まない。
  #
  # 何本ものスレッドが積む Queue は、取り出す順が決まらない。main が、積まれたものを全部取り出し、順によらない値だけを見る形なら読む
  # （`3.times.map { q.pop }.sort`・`n.times { sum += q.pop }`。全部取り出したかと、値の種類は、動かしながら確かめる）。
  module ThreadQueues
    PUSHES = %i[<< push enq].freeze
    POPS = %i[pop shift deq].freeze
    # main が、作ったスレッドを全部待った後にだけ見てよいもの
    LOOKS = %i[size length empty? closed?].freeze

    private

    def index_queues(apart)
      @apart = apart
      @queues = {}
      @owned = {}
      @queue_calls = {}.compare_by_identity
      @late = {}.compare_by_identity
      @mutating = {}.compare_by_identity
      @passing = {}.compare_by_identity
      @many = {}
      apart.each do |site|
        descendants(site.block).each do |n|
          next unless n.is_a?(Prism::LocalVariableReadNode) && queue?(key = local(n))

          @queues[key] ||= queue_calls(key)
        end
      end
      @queues.each do |key, calls|
        calls.each { |n| @queue_calls[n] = true }
        pops, pushes = calls.partition { |n| POPS.include?(n.name) }
        raise GiveUp if sides(pops).size > 1

        if @many[key] || sides(pushes).size > 1
          # 積む側が閉じると、ほかのスレッドが積むのと、どちらが先かわからない
          raise GiveUp if pushes.any? { |n| n.name == :close }

          @many[key] = true
          pops.each { |n| poured(n) }
        end
        pops.each { |n| @late[side(n)] = true if side(n) }
        pops.each { |n| @edits[n] = -> { "#{PREFIX}take(#{text(n.receiver)})" } }
      end
      # まだ動かしていないスレッドが積むかもしれないと、全部取り出したと言えない
      raise GiveUp if @many.any? && @late.any?
    end

    # 1度だけ `Queue.new` を入れたローカル変数か
    def queue?(key)
      ws = @writes[key]
      ws.size == 1 && ws[0].is_a?(Prism::LocalVariableWriteNode) && !parameter?(key) && (v = ws[0].value).is_a?(Prism::CallNode) && v.name == :new && v.arguments.nil? && v.block.nil? &&
        v.receiver.respond_to?(:name) && v.receiver.name == :Queue && (v.receiver.is_a?(Prism::ConstantReadNode) || (v.receiver.is_a?(Prism::ConstantPathNode) && thread_const?(v.receiver.parent)))
    end

    # この Queue を使う呼び出しの全部。それ以外の使い方があれば読まない
    def queue_calls(key)
      reads_of(key).flat_map do |r|
        @many[key] = true unless once?(r, key)

        calls = []
        value = r
        loop do
          up = @parent[value]
          raise GiveUp unless up.is_a?(Prism::CallNode) && value.equal?(up.receiver) && up.block.nil? && !up.safe_navigation?

          size = arguments(up).size
          if LOOKS.include?(up.name) && size.zero? && side(up).nil?
            look(value)
            break
          end
          calls << up
          break if POPS.include?(up.name) && size.zero?
          raise GiveUp unless (PUSHES.include?(up.name) && size == 1 && !arguments(up)[0].is_a?(Prism::SplatNode)) || (up.name == :close && size.zero?)
          break if void?(up) || last_of_thread?(up)

          # `q << 1 << 2`
          value = up
        end
        calls
      end
    end

    # 何本ものスレッドが積む Queue の `q.pop`。取り出したものを、順によらない形で全部使うくり返しの中か
    def poured(pop)
      b = enclosing(pop, *ThreadPass::SCOPES)
      loop_call = @parent[b]
      raise GiveUp if side(pop) || !b.is_a?(Prism::BlockNode) || b.parameters || !loop_call.is_a?(Prism::CallNode) || loop_call.arguments || loop_call.receiver.nil? || loop_call.safe_navigation?
      raise GiveUp unless b.body.is_a?(Prism::StatementsNode) && b.body.body.size == 1 && %i[times map sort sum min max size length].none? { |m| @defs.key?(m) }

      step = b.body.body[0]
      q = pop.receiver.slice
      case loop_call.name
      when :map
        # `3.times.map { q.pop }.sort`
        n, up = loop_call.receiver, @parent[loop_call]
        raise GiveUp unless step.equal?(pop) && n.is_a?(Prism::CallNode) && n.name == :times && n.receiver && n.arguments.nil? && n.block.nil? && !n.safe_navigation?
        raise GiveUp unless up.is_a?(Prism::CallNode) && loop_call.equal?(up.receiver) && %i[sort sum min max size length].include?(up.name) && up.arguments.nil? && up.block.nil?

        @edits[loop_call] = -> { "#{PREFIX}poured(#{q}, ".b + inner(loop_call) + ")".b }
      when :times
        # `n.times { sum += q.pop }`・`n.times { sum += q.pop.size }`
        raise GiveUp unless step.is_a?(Prism::LocalVariableOperatorWriteNode) && step.binary_operator == :+ && !@defs.key?(:+) && void?(loop_call)

        v = unwrap(step.value)
        v = v.receiver if v.is_a?(Prism::CallNode) && %i[size length].include?(v.name) && v.arguments.nil? && v.block.nil? && !v.safe_navigation?
        raise GiveUp unless v.equal?(pop)

        @edits[step] = -> { "#{step.name} = #{PREFIX}poured_sum(#{step.name}, ".b + text(step.value) + ")".b }
        @edits[loop_call] = -> { "(".b + inner(loop_call) + "; #{PREFIX}poured(#{q}, []))".b }
      else raise GiveUp
      end
    end

    # 呼び出しの並びを動かすスレッド
    def sides(calls) = calls.map { |n| side(n)&.node_id }.uniq

    # 長さなどを見る q に印を付け、待っていないスレッドが1本でもあれば止める
    def look(value)
      was = @edits[value]
      @edits[value] = -> { "#{PREFIX}still((".b + (was ? instance_exec(&was) : inner(value)) + "))".b }
    end

    # スレッドの本体の最後の `q.close`・`q << x`。値は Queue そのものなので、`value` で取り出したら対象外で止める
    def last_of_thread?(n)
      return false unless (site = side(n)) && site.block.body.is_a?(Prism::StatementsNode) && site.block.body.body.last.equal?(n)

      @edits[n] = -> { "(".b + inner(n) + "; :#{PREFIX}queue)".b }
      @hidden = true
    end

    def reads_of(key) = @nodes.grep(Prism::LocalVariableReadNode).select { |n| local(n) == key }

    # n を動かす独立なスレッド（main なら nil）。すぐに待つスレッドは、作った側の続きと同じ
    def side(n)
      n = @parent[n] until n.nil? || (thread?(n) && @sites[n] == :apart)
      n
    end

    # r のあるスレッドが、変数1つにつき1本だけか。スレッドを作る所と変数の間に、くり返しやブロックがない
    def once?(r, key)
      site = side(r) or return true
      return false if @nodes.any?(Prism::RetryNode)

      side(@parent[site]).nil? && enclosing(site, *ThreadPass::SCOPES, Prism::WhileNode, Prism::UntilNode, Prism::ForNode).equal?(scope_node(key))
    end

    # 独立な本体の `out << x`。out が、このスレッドだけが書き込み、ほかは待ち終わってから見る入れ物なら真。待つ前に見た所は対象外で止める
    def owned?(n)
      r = unwrap(n.receiver)
      return false unless r.is_a?(Prism::LocalVariableReadNode) && side(r).equal?(@site_call)

      key = local(r)
      return true if @owned[key].equal?(@site_call)
      return false if @owned.key?(key) || parameter?(key) || !once?(r, key)

      ws = @writes[key]
      return false unless ws.size == 1 && ws[0].is_a?(Prism::LocalVariableWriteNode) && [Prism::ArrayNode, Prism::HashNode].any? { |k| ws[0].value.is_a?(k) } && side(ws[0]).nil?
      # main でスレッドを作った後に読むときは、待ち終わってからしか通れないので、別の名前で残してもよい
      done = @site_call.location.end_offset
      return false unless reads_of(key).all? { |x| side(x).nil? ? x.location.start_offset > done || (seen_only?(x) && !within?(@site_call, @parent[x])) : side(x).equal?(@site_call) && contents_only?(x) }

      @owned[key] = @site_call
      true
    end

    # 入れ物そのものを、別の名前で残さない使い方か
    def seen_only?(r)
      up = @parent[r]
      if up.is_a?(Prism::ArgumentsNode)
        call = @parent[up]
        return call.is_a?(Prism::CallNode) && call.receiver.nil? && %i[p puts print].include?(call.name) && !@defs.key?(call.name) && void?(call)
      end
      contents_only?(r)
    end

    # 積んだ後に、積んだ側が中身を書き換えると、取り出した側が見る値は順による
    def check_passing
      @apart.each { |site| raise GiveUp if @passing[site] && @mutating[site] }
    end

    def passes(n)
      x = arguments(n)[0] or return
      @passing[@site_call] = true if descendants(x).any? { |y| (key_of(y) || y.is_a?(Prism::SelfNode) || (y.is_a?(Prism::CallNode) && y.receiver.nil?)) && !immediate?(y) }
    end

    # `pop`。空なら、まだ動かしていないスレッドを順に動かしてから取り出す
    def queue_text(stop)
      wait = stop["Queue#pop that waits for a Thread that cannot go on"]
      wait = "t = $#{PREFIX}late.shift; #{wait} if t.nil?; t.#{PREFIX}start" if @late.any?
      " def #{PREFIX}take(q); while q.empty? && !q.closed?; #{wait}; end; q.pop; end;" + (@many.any? ? pour_text(stop) : "")
    end

    def pour_text(stop)
      " def #{PREFIX}poured(q, a); #{stop["a Queue that several Threads fill and that is not used up"]} unless q.empty?; " \
        "#{stop["values other than Integers or Strings that several Threads push"]} unless a.all? { |x| x.is_a?(Integer) } || a.all? { |x| x.is_a?(String) }; a; end;" \
        " def #{PREFIX}poured_sum(a, b); #{stop["a sum of values other than Integers that several Threads push"]} unless a.is_a?(Integer) && b.is_a?(Integer); a + b; end;"
    end
  end
end
