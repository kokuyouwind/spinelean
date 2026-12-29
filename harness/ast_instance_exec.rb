# frozen_string_literal: true

# `instance_exec`・`instance_eval` の読み方（docs/decisions/2026-12-24-instance-exec.md。ast.rb が読み込む）。信頼する基盤。
#
# - `o.instance_exec(a, &k)` は、意味論の内部のメソッド `k.%exec(o, a)`（Proc の環境の self を o に替えて呼ぶ）に読む。
#   ブロックを書いた `o.instance_exec(a) { ... }` は、`&k` を受け取るトップレベルのメソッド `__sr_instance_exec_1(o, a, &k)`
#   （本体は `k.%exec(o, a)`。プログラムの先頭に足す）にブロックを渡す呼び出しに読む。`break`・`return` の行き先は、ふつうの
#   メソッドに書いたブロックと同じになる
# - self が替わりうるブロックの本体では、`self`・`@x`・レシーバなしの呼び出しの行き先が、書いた場所から決まらない。`self` と `@x` は
#   意味論が実行時の環境から読む。レシーバなしの `f(...)` は、f を持つクラスのオブジェクトなら `self.f(...)`、そうでなければ
#   トップレベルのメソッド f（Ruby では Object の private メソッド）の呼び出しに、実行時に分ける
require "stringio"

module SpinelAst
  EXECS = %i[instance_exec instance_eval].freeze
  # 意味論がレシーバなしの形で読む Kernel のメソッド（self のクラスが同じ名前を持ちうるなら kernel_call_check が断る）
  EXEC_KERNEL = %w[puts p print format sprintf printf raise loop catch throw proc lambda block_given? Integer Float String Array
                   Rational Complex method].freeze
  # self が main のときは環境に self がないので、変数として読んで nil になる（`{ t: "self" }` は意味論の対象外で止まる）
  MAYBE_SELF = { t: "var", name: "self" }.freeze

  module_function

  # @exec_used: instance_exec・instance_eval を書いているか。@exec_open: 渡す Proc が書いた場所で決まらないものがあるか
  # （あれば、どのブロックの self も替わりうる）
  def exec_init(root)
    calls = find_nodes(root, Prism::CallNode) { _1.is_a?(Prism::CallNode) && EXECS.include?(_1.name) && _1.block }
    calls = [] if @all_defs.any? { EXECS.include?(_1.name) }
    @exec_used = !calls.empty?
    @exec_open = calls.any? { _1.block.is_a?(Prism::BlockArgumentNode) }
    @exec_in_class = @exec_open && exec_blocks_in_class?(root)
    @exec_defs = {}
    @self_ivars = class_ivar_names(root)
    @exec_top = {}.compare_by_identity
  end

  # クラス・モジュールの本体かクラスの関数で代入する `@x` の名前
  def class_ivar_names(root)
    names = []
    rest = [[root, false]]
    while (node, own = rest.pop)
      case node
      when Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode then own = true
      when Prism::DefNode then own &&= !node.receiver.nil?
      end
      names << node.name if own && node.class.name.start_with?("Prism::InstanceVariable") && !node.is_a?(Prism::InstanceVariableReadNode)
      node.compact_child_nodes.each { rest << [_1, own] }
    end
    names.uniq
  end

  # クラスの関数か、クラス・モジュールの本体に書いたブロックがあるか。その中の self は、環境になければ書いた場所のクラスと読む
  # （exec_by_self）ので、self を nil か main に替えたものと区別できない
  def exec_blocks_in_class?(node, where = nil)
    case node
    when Prism::ClassNode then where = :class
    when Prism::ModuleNode then where = :functions
    # `def f` の self は、クラスの中ならオブジェクト。モジュールの中では、モジュールでありうる（`class << self` は、書き換えた後の木に残らない）
    when Prism::DefNode then where = node.receiver || where == :functions ? :functions : nil
    when Prism::BlockNode, Prism::LambdaNode then return true if where
    end
    node.compact_child_nodes.any? { exec_blocks_in_class?(_1, where) }
  end

  def exec_call?(node) = @exec_used && EXECS.include?(node.name) && !node.block.nil?

  def exec_call(node)
    raise Unsupported, "&. on #{node.name} (#{loc(node)})" if node.safe_navigation?

    recv = exec_main?(node) ? nil : expr(node.receiver || self_node(node))
    as = node.arguments&.arguments || []
    raise Unsupported, "instance_eval with arguments (#{loc(node)})" if node.name == :instance_eval && !as.empty?

    splat = as.last.is_a?(Prism::SplatNode) && as.last.expression
    pre = (splat ? as[0..-2] : as).map do |a|
      raise Unsupported, "argument #{a.class} (#{loc(a)})" if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode)
      expr(a)
    end
    args = splat ? [exec_splat(pre, splat, node)] : pre
    kind = node.name == :instance_eval ? "eval" : (splat ? "splat" : args.size)
    # main を引数に受け取るブロックの値は、意味論にない
    if recv.nil? && (splat || (kind == "eval" && !(node.block.is_a?(Prism::BlockNode) && node.block.parameters.nil?)))
      raise Unsupported, "#{node.name} on main (#{loc(node)})"
    end
    if node.block.is_a?(Prism::BlockNode)
      k = proc_lit(node.block, false, block_lit: true, exec: true)
    else
      x = node.block.expression
      raise Unsupported, "anonymous block argument (#{loc(node)})" if x.nil?
      raise Unsupported, "#{node.name} with & and a Symbol or a Method (#{loc(node)})" if x.is_a?(Prism::SymbolNode) || (x.is_a?(Prism::CallNode) && %i[method instance_method].include?(x.name))
      k = expr(x)
      raise Unsupported, "& with a proc literal (#{loc(node)})" if k[:t] == "proc" && !k[:lambda]
      raise Unsupported, "#{node.name} on main with a block that may come from a class (#{loc(node)})" if recv.nil? && @exec_in_class
      # `%exec` は Proc を先に読むので、引数が Proc の変数を書き換えうるなら使えない
      return exec_send(k, recv, kind, args) if [node.receiver, x].compact.all? { exec_simple?(_1) } && as.all? { exec_simple?(_1) || exec_literal?(_1) }
    end
    { t: "call_proc", name: exec_def(kind, main: recv.nil?), args: [recv, *args].compact, block: k }
  end

  # トップレベルのレシーバなしの呼び出しか（self は main）
  def exec_main?(node)
    return false unless @ctx.nil? && (node.receiver.nil? || node.receiver.is_a?(Prism::SelfNode))
    raise Unsupported, "#{node.name} without a receiver where self may not be main (#{loc(node)})" if @in_nonmain_top

    true
  end

  # 評価しても何も起きず、何度読んでも、ほかの引数の前に読んでも後に読んでも同じもの
  def exec_simple?(n) = n.is_a?(Prism::SelfNode) || n.is_a?(Prism::LocalVariableReadNode) || n.is_a?(Prism::InstanceVariableReadNode)

  def exec_literal?(n) = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode].include?(n.class)

  def exec_send(k, recv, kind, args)
    return { t: "send", recv: k, name: "%exec_main", args: } if recv.nil?

    recv = { t: "if", cond: { t: "is_a", recv:, class: "NilClass" }, then: exec_oom("instance_exec on nil in a program with blocks in a class"), else: recv } if @exec_in_class

    { t: "send", recv: k, name: kind == "splat" ? "%exec_splat" : "%exec", args: [recv, *(kind == "eval" ? [recv] : args)] }
  end

  # `*xs` は、可変長引数 `*r` の変数か、配列リテラルだけ（ほかの値の `*x` は `x.to_a` を呼びうる。配列でなければ意味論の対象外で止まる）
  def exec_splat(pre, x, node)
    unless x.is_a?(Prism::LocalVariableReadNode) || x.is_a?(Prism::InstanceVariableReadNode) || x.is_a?(Prism::ArrayNode)
      raise Unsupported, "*x other than a variable in #{node.name} (#{loc(node)})"
    end
    pre.empty? ? expr(x) : { t: "binop", op: "+", lhs: { t: "array", elems: pre }, rhs: expr(x) }
  end

  # ブロックを `&k` で受けて `k.%exec(...)` を呼ぶトップレベルのメソッド。使うものだけをプログラムの先頭に足す（exec_defs_top）
  def exec_def(kind, main: false)
    name = "#{SourceRewrite::PREFIX}instance_#{kind == "eval" ? "eval" : "exec_#{kind}"}#{"_main" if main}"
    ps = kind == "eval" ? [] : (kind == "splat" ? ["xs"] : (1..kind).map { "a#{_1}" })
    var = ->(x) { { t: "var", name: x } }
    body = exec_send(var["k"], main ? nil : var["s"], kind, ps.map(&var))
    @exec_defs[name] ||= { t: "def", name:, params: [*("s" unless main), *ps], body:, block: "k" }
    name
  end

  def exec_defs_top(out)
    @top_lines.unshift(*[1] * @exec_defs.size)
    @exec_defs.values + out
  end

  def self_node(node) = Prism::SelfNode.new(node.send(:source), 0, node.location, 0)

  # Proc になるブロックの本体を読む間の @ctx。self が替わりえないなら、いまのまま。
  # :object は、self がいつも何かのオブジェクト（クラスは分からない）。:maybe は、self が main のこともある
  def exec_ctx(always)
    return @ctx if !always && (!@exec_open || @ctx&.dig(:rebind) == :object)

    kind =
      if always || (@ctx && !@ctx[:rebind] && !@ctx[:sfuncs]) then :object
      elsif @ctx && @ctx[:sfuncs] then :class
      else :maybe
      end
    { members: [], rebind: kind, outer: @ctx&.dig(:outer) || @ctx }
  end

  # self のクラスが決まらないブロックの中の、レシーバなしの呼び出し。ふつうに読んでよいものは nil
  def exec_implicit(node)
    name = node.name.to_s
    return nil if @exec_top.key?(node) || name.start_with?(SourceRewrite::PREFIX) || (@exec_used && EXECS.include?(node.name))

    if EXEC_KERNEL.include?(name)
      raise Unsupported, "#{name} in a block whose self may be a StringIO (#{loc(node)})" if @required.include?("stringio") && %w[puts print printf].include?(name)
      raise Unsupported, "method in a block whose self may change (#{loc(node)})" if name == "method"
      return nil
    end
    return exec_by_self { call(node) } if @ctx[:rebind] == :class

    owners = exec_owners(name)
    fns = @class_fn_names.include?(name) || @module_defs.keys.any? { |m| module_function_names(m).include?(name) }
    top = @top_methods.include?(name)
    raise Unsupported, "call of #{name} where self may be a class with its own #{name} (#{loc(node)})" if top && fns
    raise Unsupported, "call of #{name} where self may be a builtin object with its own #{name} (#{loc(node)})" if top && SourceRewrite::BUILTIN[node.name]

    mine = -> { call(node.copy(receiver: self_node(node))) }
    if top
      @exec_top[node] = true
      return owners.empty? ? call(node) : exec_if(owners, mine.call, call(node))
    end
    kernel = Object.private_method_defined?(name)
    raise Unsupported, "Kernel method #{name} without a receiver (#{loc(node)})" if kernel && owners.empty?
    return exec_if(owners, mine.call, exec_oom("Kernel##{name} or a method of self")) if kernel
    # 引数も括弧もない `f` は、メソッドがなければ NoMethodError でなく NameError になる
    return mine.call unless node.variable_call?

    owners |= IS_A_CLASSES.select { |c| (k = Object.const_get(c)) && k.method_defined?(name) } - %w[Object Kernel BasicObject]
    return mine.call if Object.method_defined?(name)
    raise Unsupported, "undefined method #{name} without a receiver (#{loc(node)})" if owners.empty? && !fns

    owners << "Class" if fns
    exec_if(owners, mine.call, exec_oom("a local variable or method #{name} that self may not have"))
  end

  # クラスの関数と本体に書いたブロックの中: self が替わっていなければ、書いた場所のとおりに読む
  def exec_by_self
    saved = @ctx
    @ctx = saved[:outer]
    before = yield
    @ctx = saved.merge(rebind: :object)
    after = yield
    { t: "if", cond: { t: "is_a", recv: MAYBE_SELF, class: "NilClass" }, then: before, else: after }
  ensure
    @ctx = saved
  end

  def exec_oom(what) = { t: "send", recv: { t: "nil" }, name: "%oom:#{what}", args: [] }

  def exec_if(owners, a, b)
    me = @ctx[:rebind] == :object ? { t: "self" } : MAYBE_SELF
    cond = owners.map { { t: "is_a", recv: me, class: _1 } }.reduce { |x, y| { t: "or", lhs: x, rhs: y } }
    { t: "if", cond:, then: a, else: b }
  end

  # インスタンスのメソッド name を本体に持つ、このファイルのクラス・Struct・モジュール
  def exec_owners(name)
    structs = @struct_defs.select do |_, (c, body)|
      ms = struct_member_list(c)
      (ms + ms.map { "#{_1}=" } + body.grep(Prism::DefNode).map { |d| d.name.to_s }).include?(name)
    end
    @class_nodes.select { |c, n| !record_call?(n.superclass) && (class_member_names(n).include?(name) || opened_names(c).include?(name)) }.keys + structs.keys +
      @module_defs.keys.select { |m| module_method_names(m).include?(name) }
  end
end
