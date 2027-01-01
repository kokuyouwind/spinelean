# frozen_string_literal: true

# クラスの本体の読み方のうち、Ruby が定義の途中で動かすもの（docs/decisions/2026-12-23-class-hooks.md。ast.rb が読み込む）。信頼する基盤。
#
# - フック: `def self.inherited`・`method_added`・`singleton_method_added`（クラス）と、`def self.included`・`extended`（モジュール）を、
#   Ruby と同じ時点で呼ぶ
# - クラスの本体の文（`register self`・`puts "..."` など）と、`extend M`
# - クラスの関数の継承、クラスの関数の中の `self`・`new`・`super`・`@x`
#
# クラスの本体の途中で動くコードは、その時点までに済んだ定義だけを見る。本体を動くコードの前で区切り、区切りごとに、はじめからそこまでの
# 定義を持つ `class` の文（2つ目からは `again`。意味論の ClassDef.again）を並べて、その間に動くコードを置く。
module SpinelAst
  # Ruby と同じ時点で呼ぶフック。HOOK_METHOD_NAMES のほかの名前は読まない
  CLASS_HOOKS = %w[inherited method_added singleton_method_added].freeze
  MODULE_HOOKS = %w[included extended].freeze

  # クラスの本体の中の、フックの呼び出し `M.fn(このクラス)`
  HookCall = Struct.new(:mod, :fn, :location) do
    def compact_child_nodes = []
    def slice = "#{mod}.#{fn}"
  end

  module_function

  # 本体の定数の式 `K = e` は、本体の定義が全部済んでから動かす。e が呼ぶメソッドの先で、K より後に書いた `def self.f` を呼べば、Ruby では
  # まだないので NameError。名前だけでたどるので、実際には呼ばない形も断ることがある
  def check_later_functions(n, owner, defined)
    later = class_body(owner).grep(Prism::DefNode).select(&:receiver).map(&:name) - defined.map(&:to_sym)
    seen = []
    names = called_names(n.value)
    until later.empty? || names.empty?
      name = names.pop
      next if seen.include?(name)

      raise Unsupported, "#{owner.name}.#{name} before its definition in the body (#{loc(n)})" if later.include?(name)
      seen << name
      names.concat(@called_defs.fetch(name, []).flat_map { called_names(_1) })
    end
  end

  def called_names(node)
    find_nodes(node, Prism::CallNode, Prism::SymbolNode) { _1.is_a?(Prism::CallNode) || _1.is_a?(Prism::SymbolNode) }.map { |x| x.is_a?(Prism::CallNode) ? x.name : x.unescaped.to_sym }.uniq
  end

  def hooks_init(root)
    @called_defs = find_nodes(root, Prism::DefNode) { _1.is_a?(Prism::DefNode) }.group_by(&:name)
    @class_bodies = {}.compare_by_identity
    @splits = {}
    @node_lex = {}.compare_by_identity
    @hook_pieces = {}
    @fn_tables = {}
    @class_ivars = []
    @fn_cache = {}
    @extended_only = nil
    # 定数でないレシーバ（レシーバなし・self を含む）で呼ぶ名前と、クラスの定数をレシーバに呼ぶ名前。継承したクラスの関数のうち、
    # 下のクラスの関数として呼ばれうるものだけを写すために使う
    calls = find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) }
    @bare_call_names = calls.select { _1.receiver.nil? }.map { _1.name.to_s }.uniq
    consts, others = calls.partition { _1.receiver.is_a?(Prism::ConstantReadNode) }
    # `k.send(:make)`・`ks.map(&:make)` のように、文字で書いた名前でも呼ぶ。動かすまでわからない名前の send があれば、どの名前も呼ばれうる
    named = find_nodes(root, Prism::SymbolNode, Prism::StringNode) { _1.is_a?(Prism::SymbolNode) || _1.is_a?(Prism::StringNode) }.map(&:unescaped)
    @open_call_names = (others.map { |n| n.name.to_s } + named).uniq
    @any_call_name = calls.any? { |n| %i[send __send__ public_send method].include?(n.name) && !((m = n.arguments&.arguments&.first).is_a?(Prism::SymbolNode) || m.is_a?(Prism::StringNode)) }
    @const_call_names = consts.map { |n| [n.receiver.name.to_s, n.name.to_s] }.uniq
  end

  def extend_call?(n)
    n.is_a?(Prism::CallNode) && n.name == :extend && n.receiver.nil? && n.block.nil?
  end

  # `include M`・`extend M` の M（このファイルのモジュール1つ）。ほかの形は nil
  def mixin_name(n)
    a = n.arguments&.arguments || []
    a.size == 1 && a[0].is_a?(Prism::ConstantReadNode) && @module_defs.key?(a[0].name.to_s) ? a[0].name.to_s : nil
  end

  def module_statements(m)
    b = @module_defs[m]&.body
    b.is_a?(Prism::StatementsNode) ? b.body : []
  end

  # モジュール m の `def self.<hook>`
  def module_hook(m, hook)
    module_statements(m).find { |d| d.is_a?(Prism::DefNode) && d.receiver.is_a?(Prism::SelfNode) && d.name.to_s == hook }
  end

  # クラスの本体の文の並び。include・extend の後に、モジュールのフックが動く形にしたもの
  def class_statements(node, raw)
    return raw unless @module_defs && @class_bodies && node.is_a?(Prism::ClassNode)

    @class_bodies[node] ||= expand_hooks(raw)
  end

  # --- 使った後に開き直すクラス（docs/decisions/2026-12-24-method-table.md） ---

  # 同じクラスの `class` の文が2つ以上あるときの、文の並び nodes と、それぞれの本体 bodies。node は、本体を全部つなげた1つの `class`
  ClassStages = Struct.new(:nodes, :bodies, :node) do
    def reopened?(n) = nodes.drop(1).any? { _1.equal?(n) }
  end

  # split_class が読み進めた、クラスの本体の状態
  SplitClass = Struct.new(:items, :members, :shown, :dirty, :read_member, :read_const, :parent)

  # トップレベルに2つ以上書いたクラス。まとめて読める形は、前の書き換え（ReopenPass）がもう1つにまとめている
  def stages_init(stmts)
    plain = stmts.grep(Prism::ClassNode).select { |c| c.constant_path.is_a?(Prism::ConstantReadNode) && !OPEN_CLASSES.key?(c.name.to_s) }
    @stages = plain.group_by { _1.name.to_s }.select { |name, cs| cs.size > 1 && !@module_defs.key?(name) && stageable?(cs) }.to_h do |name, cs|
      raws = cs.map { |c| c.body.nil? ? [] : c.body.body }
      body = cs.map(&:body).compact.first
      node = body.nil? ? cs[0] : cs[0].copy(body: body.copy(body: raws.flatten(1)))
      bodies = raws.map { expand_hooks(_1) }
      @class_bodies[node] = bodies.flatten(1)
      [name, ClassStages.new(cs, bodies, node)]
    end
  end

  def stageable?(cs)
    cs.all? { |c| (c.body.nil? || c.body.is_a?(Prism::StatementsNode)) && c.locals.empty? } &&
      (cs[0].superclass.nil? || cs[0].superclass.is_a?(Prism::ConstantReadNode)) &&
      cs.drop(1).all? { |c| c.superclass.nil? || c.superclass.slice == cs[0].superclass&.slice }
  end

  # 定義が後で増えるクラスか、それを継承するクラスか。どの時点の定義も同じ形になるように、区切って読む
  def staged?(name) = @stages.key?(name) || class_ups(name).any? { @stages.key?(_1) }

  # 2つ目からの `class C`。C の続きの定義と、それを継承するクラスの、継承し直した定義
  def reopened_class(name, node)
    k = @stages[name].nodes.index { _1.equal?(node) }
    st = @splits[name] or raise Unsupported, "class #{name} defined twice (#{loc(node)})"
    body = @stages[name].bodies[k]
    reopened_check(name, body, node)
    @mod = name
    body.each { |n| guard { extend_check(n) } if extend_call?(n) }
    compared = compared_split?(st)
    out = run_split(name, node, body, st)
    @splits.each do |c, sub|
      next unless class_ups(c).include?(name)
      # 意味論は、続きの本体で上のクラスに足した Comparable の `==` や `<` を、前からある下のクラスの比較に使わない
      if sub.shown && !compared && compared_split?(st)
        raise Unsupported, "class #{name} reopened to compare by Comparable after its subclass #{c} (#{loc(node)})"
      end

      sub.dirty = true
      out += run_split(c, @class_nodes[c], [], sub)
    end
    out
  ensure
    @mod = nil
  end

  # いままでに定義した、クラス name とその上のクラスのメソッドの名前
  def names_above(name)
    names = []
    while name && (node = @class_nodes[name])
      st = @splits[name]
      body = st ? st.items : class_body(node)
      names += st ? st.members.map { _1[:name] } : body.grep(Prism::DefNode).reject(&:receiver).map { _1.name.to_s }
      names += body_includes(body).flat_map { |m| @module_defs.key?(m) ? module_method_names(m) : [] }
      name = @class_parents[name]
    end
    names
  end

  def compared_split?(st) = body_includes(st.items).include?("Comparable") && st.members.any? { _1[:name] == "<=>" }

  # レシーバなしの呼び出しは、クラスのメンバーの名前なら self のメソッドに読む。その名前を後で足すなら、足すまではトップレベルのメソッドか
  # Kernel のメソッドを呼ぶので、読まない
  def reopened_check(name, body, node)
    added = body.grep(Prism::DefNode).map { _1.name.to_s } + body_includes(body).flat_map { module_method_names(_1) }
    bad = (added & @bare_call_names).find { |m| @top_methods.include?(m) || (Object.private_method_defined?(m) && m != "initialize") }
    raise Unsupported, "class #{name} reopened to add #{bad}, also a method of Object (#{loc(node)})" if bad
  end

  def expand_hooks(nodes, seen = [])
    nodes.flat_map { single_mixins(_1) }.flat_map do |n|
      hook = include_call?(n) ? "included" : (extend_call?(n) ? "extended" : nil)
      m = hook && mixin_name(n)
      next [n] unless m && module_hook(m, hook)
      raise Unsupported, "hook self.#{hook} of #{m} that includes or extends #{m} again (#{loc(n)})" if seen.include?([m, hook])

      [n] + hook_pieces(m, hook).flat_map do |kind, x|
        next [HookCall.new(m, x, n.location)] if kind == :call

        x.each { @node_lex[_1] ||= m }
        expand_hooks(x, seen + [[m, hook]])
      end
    end
  end

  # `include A, B` は `include B; include A` と同じ順に入れ、フックを呼ぶ
  def single_mixins(n)
    as = (include_call?(n) || extend_call?(n)) && n.arguments&.arguments
    return [n] unless as && as.size > 1 && as.all? { |a| a.is_a?(Prism::ConstantReadNode) && @module_defs.key?(a.name.to_s) }

    as.reverse.map { |a| n.copy(arguments: n.arguments.copy(arguments: [a])) }
  end

  # モジュール m のフックの本体を、呼び出し（:call。関数の名前）と、フックに渡したクラスの本体に書いたのと同じ文（:body。
  # `base.extend(K)`・`base.include(K)`・`base.class_eval do ... end`・`base.attr_accessor :x`）に分ける
  def hook_pieces(m, hook)
    @hook_pieces[[m, hook]] ||= begin
      d = module_hook(m, hook)
      b = hook_param(d)
      stmts = d.body.is_a?(Prism::StatementsNode) ? d.body.body : []
      if b.nil? || stmts.none? { |s| hook_body_nodes(s, b) }
        [[:call, hook]]
      else
        runs = stmts.chunk_while { |x, y| hook_body_nodes(x, b).nil? == hook_body_nodes(y, b).nil? }.to_a
        i = 0
        pieces = runs.filter_map do |run|
          next [:body, run.flat_map { |s| hook_body_nodes(s, b) }] if hook_body_nodes(run[0], b)

          run = run.reject { |s| s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode) }
          run.empty? ? nil : [:call, "__#{hook}#{i += 1}", run]
        end
        hook_runs_check(d, b, pieces.select { _1[0] == :call }.map(&:last))
        pieces
      end
    end
  end

  # フックの必須の引数1つだけなら、その名前
  def hook_param(d)
    ps = d.parameters
    ps && ps.compact_child_nodes.size == 1 && ps.requireds.size == 1 && ps.requireds[0].is_a?(Prism::RequiredParameterNode) ? ps.requireds[0].name : nil
  end

  # 分けた文の並びは別々の関数になるので、ローカル変数と return がまたがらないこと
  def hook_runs_check(d, b, runs)
    names = runs.map { |r| r.flat_map { |s| find_nodes(s) { |n| n.class.name.match?(/::LocalVariable/) } }.map(&:name).uniq - [b] }
    bad = names.flatten.tally.any? { |_, k| k > 1 } || runs.flatten.any? { |s| find_nodes(s, Prism::ReturnNode) { _1.is_a?(Prism::ReturnNode) }.any? } ||
          find_nodes(d.body) { |n| n.class.name.match?(/::LocalVariable\w*(Write|Target)Node\z/) && n.name == b }.any?
    raise Unsupported, "self.#{d.name} that mixes base.extend or base.class_eval with a local variable or return (#{loc(d)})" if bad
  end

  # 文 s が、フックの引数 b のクラスの本体に書いたのと同じ文なら、その並び
  def hook_body_nodes(s, b)
    return nil unless s.is_a?(Prism::CallNode) && s.receiver.is_a?(Prism::LocalVariableReadNode) && s.receiver.name == b

    args = s.arguments&.arguments || []
    case s.name
    when :extend, :include
      return nil unless s.block.nil? && args.any? && args.all? { |a| a.is_a?(Prism::ConstantReadNode) && @module_defs.key?(a.name.to_s) }

      [s.copy(receiver: nil)]
    when :attr_reader, :attr_writer, :attr_accessor
      s.block.nil? && args.any? && args.all?(Prism::SymbolNode) ? [s.copy(receiver: nil)] : nil
    when :class_eval, :module_eval
      blk = s.block
      return nil unless args.empty? && blk.is_a?(Prism::BlockNode) && blk.parameters.nil? && blk.locals.empty?

      blk.body.nil? ? [] : (blk.body.is_a?(Prism::StatementsNode) ? blk.body.body : nil)
    end
  end

  # フック d の本体を run の文だけにした def（引数とローカル変数の解析は d のもの）
  def hook_run_def(d, run)
    copy = d.copy(body: d.body.copy(body: run))
    @cells[copy] = @cells[d] if @cells.key?(d)
    copy
  end

  # モジュールの関数の中の `"#{self}"` の self（モジュールは値にしないが、名前は決まっている）
  def module_self_shown?(nodes)
    nodes.size == 1 && nodes[0].is_a?(Prism::SelfNode) && singleton_self? && !class_self?
  end

  # 書き換え（source_rewrite_namespaces.rb）が中から出したモジュールは、元の名前に戻す
  def module_self_name = @rewritten ? @ctx[:mod].gsub(/(?<=\w)__sr_(?=[A-Z])/, "::") : @ctx[:mod]

  # モジュール m は extend されるだけで、include されないか
  def extended_only?(m)
    @extended_only ||= begin
      bodies = @class_nodes.values.map { class_body(_1) } + @struct_defs.values.map(&:last)
      bodies.flat_map { extended_modules(_1) } - bodies.flat_map { body_includes(_1) }
    end
    @extended_only.include?(m)
  end

  # --- クラスの関数 ---

  # クラス c の関数の名前から、見つかる順の [def, 名前を探す本体]（自分の `def self.f`、extend したモジュールの def（後のものが先）、上のクラス）。
  # items は c の本体のうち、いままでに済んだ文
  def fn_chains(c, items = nil)
    return @fn_tables[c] if items.nil? && @fn_tables.key?(c)

    node = @class_nodes[c] or return {}
    list = items || class_body(node)
    out = Hash.new { |h, k| h[k] = [] }
    # 開き直して定義し直した関数は、後のもの
    list.each { |d| out[d.name.to_s] = [[d, @node_lex[d] || c]] if d.is_a?(Prism::DefNode) && d.receiver.is_a?(Prism::SelfNode) }
    # 上のクラスかこのクラスがもう extend しているモジュールは、場所を変えない
    (extended_modules(list).uniq - class_ups(c).flat_map { extended_modules(class_body(@class_nodes[_1])) }).reverse_each do |m|
      # 同じ名前を定義し直したモジュールでは、後の def
      module_statements(m).grep(Prism::DefNode).select { _1.receiver.nil? }.to_h { [_1.name.to_s, _1] }.each { |f, d| out[f] << [d, m] }
    end
    up = @class_parents[c]
    fn_chains(up, items && @splits[up]&.items).each { |f, ds| out[f].concat(ds) } if up && @class_nodes.key?(up)
    out.default = nil
    @fn_tables[c] = out if items.nil?
    out
  end

  def extended_modules(list) = list.select { extend_call?(_1) }.filter_map { mixin_name(_1) }

  # クラス c の、このファイルで定義した上のクラス（近い順）
  def class_ups(c)
    up = @class_parents[c]
    up && up != c && @class_nodes.key?(up) ? [up] + class_ups(up) : []
  end

  # c の関数の表に入れる名前: 自分の・extend したものと、上のクラスから継承したもののうち c の関数として呼ばれうるもの
  def fn_wanted?(c, f, chain)
    return true if chain[0][1] == c || @node_lex.key?(chain[0][0])
    return true if fn_chains(@class_parents[c] || "")[f]&.first != chain[0]
    return @class_parents.value?(c) if f == "inherited"

    CLASS_HOOKS.include?(f) || @any_call_name || @open_call_names.include?(f) || @const_call_names.include?([c, f])
  end

  # super で呼ぶ、上の k 番目の関数の名前
  def fn_super_name(f, k) = k.zero? ? f : "__super#{k}_#{f}"

  # いままでに済んだ文 items のときの、クラス c の関数の並び
  def fn_jsons(c, items)
    names = fn_chains(c).keys
    fn_chains(c, items).flat_map do |f, chain|
      next [] unless fn_wanted?(c, f, chain)

      out = []
      chain.each_with_index do |(d, lex), k|
        out << guard { @fn_cache[[c, d, k, chain.size]] ||= fn_json(c, f, chain, k, d, lex, names) }
        break unless contains_super?(d)
      end
      out.compact
    end
  end

  def fn_json(c, f, chain, k, d, lex, names)
    member_def_name(d)
    raise Unsupported, "defining self.#{f} in a class (#{loc(d)})" if %w[initialize new allocate].include?(f) || (HOOK_METHOD_NAMES - CLASS_HOOKS).include?(f)
    raise Unsupported, "&block parameter in a class function (#{loc(d)})" if d.parameters&.block

    with_body(c, lex, { members: [], init: false, parent: nil, mname: f, node: d, sfuncs: names, mod: c, fn_super: [f, k, chain.size] }) do
      def_json(d).merge(name: fn_super_name(f, k))
    end
  end

  # 名前を探す本体 lex と、self の情報 ctx で読む
  def with_body(_c, lex, ctx)
    saved = [@mod, @ctx]
    @mod = lex
    @ctx = ctx
    yield
  ensure
    @mod, @ctx = saved
  end

  # クラスの関数の中の super。上の関数があればそれを、同じ self で呼ぶ。フックの最後の super（Class#inherited など）は何もしない
  def fn_super_node(node)
    f, k, size = @ctx[:fn_super]
    raise Unsupported, "super with a block (#{loc(node)})" if node.block
    raise Unsupported, "super inside a block or a proc (#{loc(node)})" if @jump == :block || @in_proc

    args = if node.is_a?(Prism::ForwardingSuperNode)
             ps, _, rest = def_params(@ctx[:node].parameters)
             raise Unsupported, "super without arguments in a method with a rest parameter (#{loc(node)})" if rest

             ps.map { |x| { t: "var", name: x } }
           else
             call_args(node)
           end
    return { t: "call", name: "#{@ctx[:mod]}.#{fn_super_name(f, k + 1)}", args: } if k + 1 < size
    raise Unsupported, "super outside an instance method of a subclass (#{loc(node)})" unless HOOK_METHOD_NAMES.include?(f)
    raise Unsupported, "super with an argument other than a local variable in self.#{f} (#{loc(node)})" unless args.all? { _1[:t] == "var" }

    { t: "nil" }
  end

  # self がクラスかモジュールの関数・本体の中か
  def singleton_self? = !@ctx.nil? && !@ctx[:sfuncs].nil?

  def class_self? = singleton_self? && @class_nodes.key?(@ctx[:mod])

  # クラスの関数・本体の中の self
  def class_self(node)
    class_value_check(node)
    # NamespacePass の印があれば、名前の見えるところはもう直してある
    raise Unsupported, "self of the nested class #{module_self_name} (#{loc(node)})" if module_self_name != @ctx[:mod] && !@names_back
    { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: "%class_const" }, { t: "str", v: @ctx[:mod] }] }
  end

  # クラス・モジュール自身のインスタンス変数は、グローバル変数と同じ隠れた定数（gvar_init）に入れる。クラスごとに別のもの
  def class_ivar(node)
    name = "$@#{@ctx[:mod]}#{node.name}"
    @class_ivars |= [name]
    cell = { t: "const", name: }
    read = { t: "send", recv: cell, name: "[]", args: [{ t: "int", v: "0" }] }
    write = ->(v) { { t: "send", recv: cell, name: "[]=", args: [{ t: "int", v: "0" }, v] } }
    case node
    when Prism::InstanceVariableReadNode then read
    when Prism::InstanceVariableWriteNode then write.(expr(node.value))
    when Prism::InstanceVariableOperatorWriteNode then write.(op_apply(op_assign_name(node), read, expr(node.value)))
    when Prism::InstanceVariableOrWriteNode then { t: "or", lhs: read, rhs: write.(expr(node.value)) }
    when Prism::InstanceVariableAndWriteNode then { t: "and", lhs: read, rhs: write.(expr(node.value)) }
    else raise Unsupported, "class instance variable in #{node.class} (#{loc(node)})"
    end
  end

  # レシーバが self（か、なし）で、クラスの関数の表にない呼び出し。`new` は self のクラスのオブジェクトを作る。読めなければ nil
  def class_self_call(name, args, node)
    return singleton_self? && %w[name to_s inspect].include?(name) && args.empty? ? { t: "str", v: module_self_name } : nil unless class_self?

    if name == "new"
      raise Unsupported, "#{@ctx[:mod]}.new in a constant of a class body (#{loc(node)})" if @ctx[:class_const]
      return { t: "new", class: @ctx[:mod], args: }
    end
    return { t: "send", recv: class_self(node), name:, args: } if %w[name to_s inspect].include?(name) && args.empty?
  end

  # --- クラスの値の比較・superclass・new ---

  CLASS_COMPARES = %w[< <= > >= <=>].freeze

  # 書いた形から、値がクラスだとわかるノードか
  def class_like?(n)
    case n
    when Prism::ConstantReadNode then class_value_name?(n.name.to_s)
    when Prism::SelfNode then class_self?
    when Prism::CallNode then n.receiver && %i[class superclass].include?(n.name) && n.arguments.nil? && !@class_methods.include?(n.name.to_s)
    else false
    end
  end

  def module_const?(n)
    n.is_a?(Prism::ConstantReadNode) && (@module_defs.key?(n.name.to_s) ||
      (%i[Comparable Enumerable Kernel].include?(n.name) && !@const_names.include?(n.name.to_s) && !@class_names.include?(n.name.to_s)))
  end

  # 引数に書いたモジュール n の名前。モジュールの定義より前に動くなら NameError
  def module_name_arg(n)
    name = { t: "str", v: n.name.to_s }
    late_class?(n.name.to_s, n) ? { t: "seq", first: late_const(n.name.to_s, n), second: name } : name
  end

  # クラスの値の `<` など・`include?(M)`・`superclass`・`new`。どれでもなければ nil
  def class_value_call(node)
    r = node.receiver or return nil
    return nil if node.block

    name = node.name.to_s
    args = node.arguments&.arguments || []
    conv = ->(k, *xs) { { t: "send", recv: { t: "nil" }, name: "%conv", args: [{ t: "str", v: k }, *xs] } }
    if CLASS_COMPARES.include?(name) && args.size == 1 && (class_like?(r) || class_like?(args[0]))
      return conv.("%class_cmp_mod", { t: "str", v: name }, expr(r), module_name_arg(args[0])) if module_const?(args[0])
      return nil if module_const?(r)

      return conv.("%class_cmp", { t: "str", v: name }, expr(r), *call_args(node))
    end
    if name == "include?" && args.size == 1 && class_like?(r) && module_const?(args[0]) && !own_class_function?(node)
      return conv.("%class_include", expr(r), module_name_arg(args[0]))
    end
    return conv.("%class_super", expr(r)) if name == "superclass" && args.empty? && !@class_methods.include?(name) && !@class_fn_names.include?(name)

    if name == "new" && ((r.is_a?(Prism::ConstantReadNode) && exc_class_name?(r.name.to_s) && !EXC_CLASSES.include?(r.name.to_s)) || !r.is_a?(Prism::ConstantReadNode)) &&
       !r.is_a?(Prism::ConstantPathNode) && !r.is_a?(Prism::SelfNode)
      # 文面でわかる例外クラスの `C.new`・`C.new(m)` は、組み込みの例外クラスと同じに読む（`expr(r)` は、C が定義の後かを確かめるだけ）
      if @exc_full && r.is_a?(Prism::ConstantReadNode) && args.size <= 1 && !args.any? { _1.is_a?(Prism::SplatNode) || _1.is_a?(Prism::KeywordHashNode) } && node.block.nil?
        expr(r)
        return exc_op("new", { t: "str", v: r.name.to_s }, args.empty? ? { t: "nil" } : expr(args[0]))
      end
      raise Unsupported, "new of a class value in a program that reads $! or cause (#{loc(node)})" if @exc_full
      raise Unsupported, "argument Prism::KeywordHashNode (#{loc(node)})" if args.last.is_a?(Prism::KeywordHashNode)
      return conv.("%class_new", expr(r), *call_args(node)) unless args.any?(Prism::SplatNode)
    end
    nil
  end

  # --- クラスの本体を区切って読む ---

  # 本体の文 n が、クラスの定義を見ずに値だけを決める文か（`@items = []` など。クラスの定義とどちらが先でも同じ）
  def quiet_statement?(n)
    n.is_a?(Prism::InstanceVariableWriteNode) &&
      find_nodes(n.value) { |x| x.is_a?(Prism::CallNode) || x.is_a?(Prism::SelfNode) || x.is_a?(Prism::YieldNode) || x.class.name.include?("Constant") }.empty?
  end

  # 宣言（def・attr_*・include・extend・private・定数の代入）でない、本体で動く文か
  def body_statement?(n)
    case n
    when HookCall then true
    when Prism::DefNode, Prism::ConstantWriteNode then false
    when Prism::CallNode
      return true if n.receiver || n.block

      !(ATTRS.include?(n.name) || include_call?(n) || extend_call?(n) || bare_private?(n))
    when Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableAndWriteNode,
         Prism::InstanceVariableOperatorWriteNode, Prism::IfNode, Prism::UnlessNode, Prism::CaseNode, Prism::BeginNode, Prism::GlobalVariableWriteNode,
         Prism::GlobalVariableOperatorWriteNode then true
    else false
    end
  end

  # クラス name の定義の間に、フックか本体の文が動くか
  def class_runs_code?(name, nodes)
    up = @class_parents[name]
    return true if up && @class_nodes.key?(up) && fn_chains(up).key?("inherited")
    return true if %w[method_added singleton_method_added].any? { fn_chains(name).key?(_1) }

    nodes.any? { |n| body_statement?(n) && !quiet_statement?(n) }
  end

  def body_statement_json(name, n, funcs)
    if n.is_a?(HookCall)
      return { t: "call", name: "#{n.mod}.#{n.fn}", args: [with_body(name, name, { sfuncs: funcs, mod: name }) { class_self(@class_nodes[name]) }] }
    end
    # 本体の self はクラスなので、Module のメソッドは、同じ名前のトップレベルの def より先に見つかる
    if n.is_a?(Prism::CallNode) && n.receiver.nil? && !funcs.include?(n.name.to_s) && !%i[puts p print printf].include?(n.name) &&
       (!@top_methods.include?(n.name.to_s) || CoreMethods::SELF_CLASSES.fetch("Module").include?(n.name.to_s))
      raise Unsupported, "class body call #{n.name} (#{loc(n)})"
    end
    with_body(name, @node_lex[n] || name, { members: [], init: false, parent: nil, mname: nil, node: n, sfuncs: funcs, mod: name }) do
      with_scope(@class_nodes[name], reset: true) { with_flags(in_proc: false) { with_ret(false) { with_jump(nil) { stmt(n, true) } } } }
    end
  end

  # 本体の途中で動くコードのあるクラスを、区切りごとの定義と、その間の文の並びに読む。read_member は宣言1つを members の並びに、
  # read_const は定数の代入を文に読む
  def split_class(name, node, parent, nodes, read_member, read_const)
    raise Unsupported, "local variable in a class body (#{loc(node)})" unless node.locals.empty?

    @splits[name] = SplitClass.new([], [], false, true, read_member, read_const, parent)
    run_split(name, node, nodes, @splits[name])
  end

  # 本体の文 nodes を、いままでの状態 st の続きに読む
  def run_split(name, node, nodes, st)
    parent = st.parent
    funcs = fn_chains(name).keys
    out = []
    flush = lambda do
      next unless st.dirty

      incs = own_includes(name, parent, guard_list { read_includes(st.items) })
      # この本体で後から定義する each・<=> の前の `include Enumerable`・`include Comparable` は、まだ入れない。ほかの所で後から定義するなら、
      # 入れたままにする（意味論の対象外で止まる。その間に使うと、ないのは each でなく map などになってしまう）
      defined = st.members.map { _1[:name] } + incs.flat_map { |m| @module_defs.key?(m) ? module_method_names(m) : [] } + names_above(parent)
      incs -= ["Enumerable"] if !defined.include?("each") && nodes.any? { |n| n.is_a?(Prism::DefNode) && n.name == :each && n.receiver.nil? }
      incs -= ["Comparable"] if !defined.include?("<=>") && nodes.any? { |n| n.is_a?(Prism::DefNode) && n.name == :<=> && n.receiver.nil? }
      h = { t: "class", name:, members: st.members + private_mark }
      h[:parent] = parent if parent
      h[:includes] = incs unless incs.empty?
      fns = fn_jsons(name, st.items)
      h[:smethods] = fns unless fns.empty?
      h[:again] = true if st.shown
      out << h
      st.shown = true
      st.dirty = false
    end
    run = lambda do |e|
      flush.call
      out << { t: "expr", e: }
    end
    klass = -> { with_body(name, name, { sfuncs: funcs, mod: name }) { class_self(node) } }
    # `self.<hook>(値)` を、このクラスの関数にそのフックがあれば呼ぶ。自分の def より前に上のクラスのフックが動く形も、いまの並びから決まる
    notify = lambda do |hook, x|
      run.({ t: "call", name: "#{name}.#{hook}", args: [{ t: "sym", v: x }] }) if fn_chains(name, st.items).key?(hook)
    end
    run.({ t: "call", name: "#{parent}.inherited", args: [klass.call] }) if !st.shown && parent && @class_nodes.key?(parent) && fn_chains(parent).key?("inherited")
    nodes.each do |n|
      guard do
        if body_statement?(n)
          e = body_statement_json(name, n, funcs)
          quiet_statement?(n) ? out << { t: "expr", e: } : run.(e)
        elsif n.is_a?(Prism::ConstantWriteNode)
          c = st.read_const.(n)
          flush.call
          out << c
        else
          st.items << n
          st.dirty = true
          next if include_call?(n) || extend_call?(n) || bare_private?(n)
          raise Unsupported, "def with receiver #{n.receiver.class} (#{loc(n)})" if n.is_a?(Prism::DefNode) && n.receiver && !n.receiver.is_a?(Prism::SelfNode)
          next notify.("singleton_method_added", n.name.to_s) if n.is_a?(Prism::DefNode) && n.receiver

          [st.read_member.(n)].flatten.compact.each do |m|
            st.members << m
            notify.("method_added", m[:t] == "writer" ? "#{m[:name]}=" : m[:name])
          end
        end
      end
    end
    flush.call
    split_mutable(out, incs_mutate: staged?(name) || class_body(node).any? { |n| include_call?(n) && mixin_name(n) && module_statements(mixin_name(n)).any? { ivar_write_inside?(_1) } })
    out
  end

  # クラスのオブジェクトをヒープに置くか（意味論の ClassDef.mutable）は、区切りによらず同じにする。どれかの区切りで置くなら、
  # どの区切りにも印の writer `%frozen` を足す
  def split_mutable(out, incs_mutate:)
    defs = out.select { _1[:t] == "class" }
    mutates = incs_mutate || @freeze_heap || defs.last[:members].any? { |m| m[:t] == "writer" || (m[:t] == "def" && m[:name] != "initialize" && json_tags(m[:body]).include?("ivar_set")) }
    defs.each { |h| h[:members] += [{ t: "writer", name: "%frozen" }] } if mutates
  end
end
