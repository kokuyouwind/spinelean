# frozen_string_literal: true

module SourceRewrite
  # 独立なスレッド（ThreadEffects）のいくつもが書き込んでよい入れ物（docs/decisions/2026-12-25-sync-classes.md）。
  #
  # - :slot  `out[i] = f(i)`。どの場所も、触るスレッドは1本だけ。どのスレッドがどの場所を触ったかを動かしながら覚え、2本目が触ったら対象外で止める
  # - :sum   同じ Mutex の中の `h[k] += e`。足す値は負でない Integer で、k はもうある場所
  # - :bag   同じ Mutex の中の `out << e`。待ち終わった後は、並びの出ない使い方（`out.sort`・`out.size` など）だけ
  #
  # - `c[i][j] = v` と書き込むだけで、だれも読まない入れ物は、中身が順によってもよい
  #
  # 入れ物は、1度だけ `[]`・`Array.new(n, 0)` などを入れたローカル変数か定数。変数のある所に直接書いた使い方（main で動く）は、待っていない
  # スレッドがある間に通ったら対象外で止める。それ以外の所（スレッドの本体、ブロック、def）には、上の3つのうち1つの形だけを書ける。
  module ThreadShared
    Shared = Struct.new(:kind, :lock, :table)
    INDEX_WRITES = [Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode].freeze
    # 並びの順によらない値になるもの（中身が全部 Integer か、全部 String か、全部 Symbol のとき）
    UNORDERED = %i[sort size length count sum min max empty? any?].freeze

    private

    # key の変数が、上のどれかの入れ物なら Shared
    def shared(key)
      return unless key && %i[local const].include?(key[0])

      (@shared ||= {}).fetch(key) { @shared[key] = shared_kind(key) }
    end

    def shared_kind(key)
      ws = @writes[key]
      return unless ws.size == 1 && [Prism::LocalVariableWriteNode, Prism::ConstantWriteNode].any? { |k| ws[0].is_a?(k) } && !(key[0] == :local && parameter?(key)) && !side(ws[0]) && container?(ws[0].value) && void?(ws[0])
      return if %i[[] []= << +].any? { |m| @defs.key?(m) } || @nodes.of(Prism::RetryNode, Prism::RedoNode).any? { |n| n.is_a?(Prism::RetryNode) || n.is_a?(Prism::RedoNode) }

      home = key[0] == :local ? scope_node(key) : @root
      # くり返しの中で入れ直すと、前の回のスレッドが次の回の入れ物に書き込む
      return unless enclosing(ws[0], *ThreadEffects::SCOPES, Prism::WhileNode, Prism::UntilNode, Prism::ForNode).equal?(home)

      direct, inner = @nodes.of(Prism::LocalVariableReadNode, Prism::ConstantReadNode).select { |n| (n.is_a?(Prism::LocalVariableReadNode) || n.is_a?(Prism::ConstantReadNode)) && key_of(n) == key }.partition { |r| enclosing(r, *ThreadEffects::SCOPES).equal?(home) }
      forms = inner.map { |r| shared_form(r, key) or return }.uniq
      forms = [forms.find { |k, _| k == :slot }] if forms.any? && forms.all? { |k, _| %i[slot read].include?(k) }
      return unless forms.size == 1 && forms[0] && forms[0][0] != :read
      return if forms[0][0] == :bag && !direct.all? { |r| unordered?(r) }

      Shared.new(*forms[0], forms[0][0] == :bag ? nil : temp)
    end

    def container?(v)
      v.is_a?(Prism::ArrayNode) || v.is_a?(Prism::HashNode) || (v.is_a?(Prism::CallNode) && v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) && v.receiver.name == :Array)
    end

    # r の使い方: [種類, Mutex の key]。:read は、場所を読むだけのもの
    def shared_form(r, key)
      up = @parent[r]
      return unless up.respond_to?(:receiver) && r.equal?(up.receiver) && up.block.nil? && !up.safe_navigation?

      as = arguments(up)
      if up.is_a?(Prism::IndexOperatorWriteNode) && up.binary_operator == :+ && void?(up) && (lock = locked_by(up, key))
        return as.size == 1 && !as[0].is_a?(Prism::SplatNode) && [up.value, as[0]].none? { |x| descendants(x).any? { |y| key_of(y) == key } } ? [:sum, lock] : nil
      end
      return [up.is_a?(Prism::CallNode) && up.name == :[] ? :read : :slot, nil] if index_form?(up, as)

      # `out << x` か `out.push(x)`
      return unless up.is_a?(Prism::CallNode) && %i[<< push].include?(up.name) && as.size == 1 && ![Prism::SplatNode, Prism::KeywordHashNode].any? { |k| as[0].is_a?(k) } && void?(up)

      (lock = locked_by(up, key)) && descendants(as[0]).none? { |y| key_of(y) == key } ? [:bag, lock] : nil
    end

    # `out[i]`・`out[i] = x`・`out[i] += x`。i は2度書いてよいもの
    def index_form?(up, as)
      return false unless INDEX_WRITES.any? { |k| up.is_a?(k) } || (up.is_a?(Prism::CallNode) && %i[[] []=].include?(up.name))

      as.size == (up.is_a?(Prism::CallNode) && up.name == :[]= ? 2 : 1) && index?(as[0])
    end

    # 2度書いても同じ値の番号か（`i`・`3`・`i * 2 + 1`）
    def index?(n)
      n = unwrap(n)
      return read_only?(n) && !n.is_a?(Prism::ItLocalVariableReadNode) unless n.is_a?(Prism::CallNode)

      %i[+ - * / %].include?(n.name) && !@defs.key?(n.name) && n.receiver && !n.safe_navigation? && arguments(n).size == 1 && index?(n.receiver) && index?(arguments(n)[0])
    end

    # n が `m.synchronize { … }` のブロックに直接あり、m が入れ物と同じ所に1度だけ作られた Mutex なら、m の key
    def locked_by(n, key)
      b = enclosing(n, *ThreadEffects::SCOPES)
      call = @parent[b]
      return unless b.is_a?(Prism::BlockNode) && call.is_a?(Prism::CallNode) && call.name == :synchronize && !own_synchronize? && (lock = lock_key(call.receiver))

      lock if lock[0] == :const || (lock[0] == :local && scope_node(lock).equal?(key[0] == :local ? scope_node(key) : @root))
    end

    def unordered?(r)
      up = @parent[r]
      up.is_a?(Prism::CallNode) && r.equal?(up.receiver) && UNORDERED.include?(up.name) && !@defs.key?(up.name) && arguments(up).empty? && up.block.nil?
    end

    # 独立な本体の n が、共有の入れ物の決まった使い方なら真
    def shared_effect?(n)
      return true if unread?(n)
      return !shared(key_of(n)).nil? if n.is_a?(Prism::LocalVariableReadNode) || n.is_a?(Prism::ConstantReadNode)
      return false unless n.respond_to?(:receiver) && n.receiver && (s = shared(key_of(n.receiver)))

      @reads.heap = true
      @mutating[@site_call] = true
      s.kind == :slot || s.kind == :sum || %i[<< push].include?(n.name)
    end

    # n が、だれも読まない入れ物 c への `c[i][j] = v` の、c か `c[i]` か全体か
    def unread?(n)
      c = n
      c = c.receiver if c.is_a?(Prism::CallNode) && c.name == :[]=
      c = c.receiver if c.is_a?(Prism::CallNode) && c.name == :[]
      c.is_a?(Prism::LocalVariableReadNode) && unread_table?(local(c))
    end

    def unread_table?(key)
      (@unread ||= {}).fetch(key) do
        ws = @writes[key]
        @unread[key] = ws.size == 1 && ws[0].is_a?(Prism::LocalVariableWriteNode) && void?(ws[0]) && !parameter?(key) && table?(ws[0].value) && %i[[] []=].none? { |m| @defs.key?(m) } &&
                       reads_of(key).all? { |r| row_write?(r) } && reads_of(key).each { |r| check_slot(arguments(@parent[@parent[r]])[0]) }.then { true }
      end
    end

    # `c[i][j] = v` の j。負の数だと、ほかのスレッドが先に行を伸ばしたかで IndexError になるかが変わるので、対象外で止める
    def check_slot(j)
      was = @edits[j]
      @edits[j] = -> { "#{PREFIX}slot((".b + (was ? instance_exec(&was) : inner(j)) + "))".b }
      @checked_slots = true
    end

    # `Array.new(n) { Array.new(m, 0) }`
    def table?(v)
      made = ->(x) { x.is_a?(Prism::ArrayNode) || (x.is_a?(Prism::CallNode) && x.name == :new && x.receiver.is_a?(Prism::ConstantReadNode) && x.receiver.name == :Array) }
      made[v] && v.is_a?(Prism::CallNode) && v.block.is_a?(Prism::BlockNode) && (b = v.block.body).is_a?(Prism::StatementsNode) && b.body.size == 1 && made[b.body[0]] && (b.body[0].is_a?(Prism::ArrayNode) || b.body[0].block.nil?)
    end

    # `c[i][j] = v` の c か（値は使わない）
    def row_write?(r)
      row = @parent[r]
      set = @parent[row]
      row.is_a?(Prism::CallNode) && row.name == :[] && r.equal?(row.receiver) && arguments(row).size == 1 && row.block.nil? && !row.safe_navigation? &&
        set.is_a?(Prism::CallNode) && set.name == :[]= && row.equal?(set.receiver) && arguments(set).size == 2 && !heredocs_in?(set) && !set.safe_navigation? && void?(set)
    end

    # 変数のある所に直接書いた使い方か
    def shared_read?(n)
      s = shared(key = key_of(n)) or return false
      enclosing(n, *ThreadEffects::SCOPES).equal?(key[0] == :local ? scope_node(key) : @root) && (@bags ||= {}.compare_by_identity).tap { |h| h[n] = s if s.kind == :bag || shown?(n) }
    end

    # 入れ物そのものが、変数のほかの名前からも見えるようになるかもしれない使い方か（`b = out`・`f(out)`）
    def shown?(n)
      up = @parent[n]
      return false if INDEX_WRITES.any? { |k| up.is_a?(k) } && n.equal?(up.receiver)
      return false if up.is_a?(Prism::CallNode) && n.equal?(up.receiver) && up.block.nil? && (UNORDERED + %i[[] []= first last join inspect to_s]).include?(up.name) && !@defs.key?(up.name)

      call = @parent[up]
      !(up.is_a?(Prism::ArgumentsNode) && call.is_a?(Prism::CallNode) && call.receiver.nil? && %i[p puts print].include?(call.name) && !@defs.key?(call.name) && void?(call))
    end

    # スレッドの本体だけが使う変数か。変数1つに、スレッドは1本
    def private_variable?(key)
      (@private ||= {}).fetch([key, @site_call]) do |k|
        uses = @nodes.select { |n| (n.is_a?(Prism::LocalVariableReadNode) || ThreadEffects::LOCAL_WRITES.any? { |c| n.is_a?(c) }) && local(n) == key }
        @private[k] = uses.all? { |n| side(n).equal?(@site_call) && within?(n, @site_call.block) } && once?(uses[0], key)
      end
    end

    def shared_edits
      @nodes.of(Prism::LocalVariableReadNode, Prism::ConstantReadNode).each do |n|
        next unless (n.is_a?(Prism::LocalVariableReadNode) || n.is_a?(Prism::ConstantReadNode)) && (s = (@shared || {})[key = key_of(n)])
        next if enclosing(n, *ThreadEffects::SCOPES).equal?(key[0] == :local ? scope_node(key) : @root)

        up = @parent[n]
        case s.kind
        when :slot then @edits[n] = -> { "#{PREFIX}slot(#{n.name}, #{s.table}, ".b + text(arguments(up)[0]) + ")".b }
        when :sum then @edits[up] = -> { "#{PREFIX}sum_at(#{n.name}, #{s.table}, ".b + text(arguments(up)[0]) + ", ".b + text(up.value) + ")".b }
        end
      end
      (@shared || {}).each do |key, s|
        next unless s&.table

        v = @writes[key][0].value
        was = @edits[v]
        # 定数の表は、def からも見えるように定数にする
        s.table = "K#{s.table}" if key[0] == :const
        w = @writes[key][0]
        if key[0] == :const then @edits[w] = -> { "#{s.table} = {}; #{w.name} = ".b + text(v) }
        else @edits[v] = -> { "(#{s.table} = {}; ".b + (was ? instance_exec(&was) : inner(v)) + ")".b }
        end
      end
    end

    def shared_text(stop)
      kinds = (@shared || {}).values.compact.map(&:kind)
      out = +""
      shown = "#{stop["a list that several Threads fill and that has another name"]} if seen[:shown];"
      out << " def #{PREFIX}shown(a, seen); seen[:shown] = true; a; end;" if kinds.include?(:slot) || kinds.include?(:sum)
      if kinds.include?(:slot)
        out << " def #{PREFIX}slot(a, seen, i); t = Thread.current; if t.equal?(Thread.main); #{PREFIX}still(nil); return a; end; #{shown} " \
               "#{stop["a slot outside an Array that several Threads fill"]} unless i.is_a?(Integer) && i >= 0 && a.is_a?(Array) && i < a.size; o = seen[i]; " \
               "#{stop["a slot that two Threads use"]} unless o.nil? || o.equal?(t); seen[i] = t; a; end;"
      end
      if kinds.include?(:sum)
        out << " def #{PREFIX}sum_at(a, seen, k, b); #{shown} #{stop["a new key or slot in a sum under a Mutex"]} unless a.is_a?(Array) ? k.is_a?(Integer) && k >= 0 && k < a.size : a.key?(k); a[k] = #{PREFIX}sum(a[k], b); end;"
      end
      if kinds.include?(:bag)
        out << " def #{PREFIX}bag(a); #{stop["values other than Integers, Strings or Symbols that several Threads collect"]} unless a.all? { |x| x.is_a?(Integer) } || a.all? { |x| x.is_a?(String) } || a.all? { |x| x.is_a?(Symbol) }; a; end;"
      end
      out
    end
  end
end
