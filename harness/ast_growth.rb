# frozen_string_literal: true

require "prism"

# `while` の中で増えるローカル変数のうち、Spinel が必ず Bignum の型にするものを見分ける（信頼する基盤。harness/ast.rb の続き。
# docs/decisions/2026-12-25-int-overflow.md）。
#
# Spinel は、`while` の本体（中のブロックを含む）で次の形の代入をする整数のローカル変数を Bignum の型にし、その変数を使った計算を代入された
# 変数にも広げる（src/analyze_pass.c の infer_bigint_loop_locals と src/analyze_capture.c の propagate_bigint_cascade）。
#
#   x *= y・x **= y                             いつも
#   x = a * b・x = a ** b                       a か b が、x の値から来るローカル変数
#   x = a + b                                   a も b も、x の値から来るローカル変数
#   x = (a * 256) + b・x = (a << 8) | b など     a が x の値から来るローカル変数（2の冪の 256 倍以上。回る数がリテラルで決まるループは除く）
#
# ここでは、Bignum の型になると言い切れる計算のノードだけを答える。整数かどうかわからない変数、ブロックの中で代入する変数、`Integer` を開いた
# プログラムなどは答えない。答えなかった計算が 64 ビットを超えれば、意味論の対象外になる（Lean の `Program.grows`）。
class Growth
  OPS = %i[+ - * ** <<].freeze
  # 整数どうしなら整数になる演算
  INT_OPS = %i[+ - * / % & | ^ << >>].freeze
  # 引数によらず Integer を返す組み込みのメソッド（プログラムが同じ名前を定義していれば使わない）
  INT_CALLS = %i[size length bytesize getbyte ord bit_length to_i].freeze
  WORD = (-(2**63)..2**63 - 1)
  # 名前で呼ぶ先を選べるメソッド。あるプログラムでは、引数の型を呼び出しから決めない
  DYNAMIC = %i[send __send__ public_send method instance_method define_method alias_method method_missing to_proc].freeze

  # ノード => 正確に計算する演算の名前。比較はノードの同一性
  attr_reader :exact
  # Bignum の型と言い切れたローカル変数の [メソッドの名前, 変数の名前]
  attr_reader :locals

  def initialize(root)
    @exact = {}.compare_by_identity
    @locals = []
    @writes = Hash.new { |h, k| h[k] = [] }
    @home = {}.compare_by_identity
    @defs = Hash.new { |h, k| h[k] = [] }
    @calls = Hash.new { |h, k| h[k] = [] }
    @loops = []
    @arith = []
    @scopes = []
    @reopened = false
    walk(root, nil)
    return if @reopened

    settle_integers
    grow
    cascade
    @arith.each { |n| @exact[n] = true if exact?(n) }
    @locals = @big.keys.map { |s, name| [s.name, name] }.sort_by(&:inspect)
  end

  # `while` の本体に、変数が増えるかもしれない代入があるか（Lean の `Expr.growStep` と同じく広めに数える）
  def self.possible?(root)
    todo = [[root, false]]
    until todo.empty?
      n, inside = todo.pop
      return true if inside && step?(n)

      n.compact_child_nodes.each { |c| todo << [c, inside || n.is_a?(Prism::WhileNode) && c.equal?(n.statements)] }
    end
    false
  end

  def self.step?(n)
    case n
    when Prism::LocalVariableOperatorWriteNode then %i[* **].include?(n.binary_operator)
    when Prism::LocalVariableWriteNode
      v = strip(n.value)
      v.is_a?(Prism::CallNode) && v.receiver && operand(v) &&
        (%i[* **].include?(v.name) && [v.receiver, operand(v)].any? { local?(_1) } ||
         v.name == :+ && [v.receiver, operand(v)].all? { local?(_1) } || !radix(v).empty?)
    else false
    end
  end

  def self.local?(n) = n.is_a?(Prism::LocalVariableReadNode)

  def self.strip(n)
    n = n.body.body.first while n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1
    n
  end

  # 二項演算の右辺
  def self.operand(call)
    args = call.arguments&.arguments
    args.first if args&.size == 1 && call.block.nil?
  end

  # `(x * 256) + b`・`(x << 8) | b` の x の並び
  def self.radix(call)
    return [] unless %i[+ | ^].include?(call.name) && call.receiver && operand(call)

    [call.receiver, operand(call)].filter_map do |side|
      side = strip(side)
      next unless side.is_a?(Prism::CallNode) && side.receiver && operand(side)

      a, b = strip(side.receiver), strip(operand(side))
      if side.name == :<<
        a if local?(a) && b.is_a?(Prism::IntegerNode) && b.value >= 8
      elsif side.name == :*
        a, b = b, a if a.is_a?(Prism::IntegerNode)
        a if local?(a) && b.is_a?(Prism::IntegerNode) && b.value >= 256 && (b.value & (b.value - 1)).zero?
      end
    end
  end

  private

  # ローカル変数の置き場所（メソッドの本体・トップレベル・ブロック）。`method` はそれを含むメソッド
  Scope = Struct.new(:name, :method, :parent, :params, :node, :names) do
    def ==(other) = equal?(other)
    alias_method :eql?, :==
    def hash = object_id.hash
  end

  def walk(node, scope)
    case node
    when Prism::ProgramNode then scope = enter(:main, node, nil, [])
    when Prism::DefNode
      node.receiver && walk(node.receiver, scope)
      scope = enter(node.name, node, nil, param_names(node.parameters))
      @defs[node.name] << scope
      node.compact_child_nodes.each { |c| walk(c, scope) unless c.equal?(node.receiver) }
      return
    when Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode
      name = node.respond_to?(:constant_path) ? node.constant_path.slice : ""
      @reopened = true if %w[Integer Numeric Comparable Object Kernel BasicObject].include?(name.delete_prefix("::"))
      scope = enter(:class, node, nil, [])
    when Prism::BlockNode, Prism::LambdaNode
      scope = enter(:block, node, scope, node.locals)
    when Prism::WhileNode then @loops << [node, scope] if node.statements
    when Prism::CallNode then call(node, scope)
    when Prism::AliasMethodNode then @reopened = true
    when Prism::SymbolNode then @calls[node.unescaped.to_sym] << [node, scope]
    when Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode then write(node, scope, node.depth, node)
    when Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode then write(node, scope, node.depth, nil)
    when Prism::LocalVariableTargetNode then write(node, scope, node.depth, @tuple&.fetch(node, nil))
    when Prism::MultiWriteNode then tuple(node)
    when Prism::LocalVariableReadNode then @home[node] = home(scope, node.depth)
    end
    node.compact_child_nodes.each { |c| walk(c, scope) }
  end

  def enter(name, node, parent, params)
    s = Scope.new(name, nil, parent, params, node, [])
    s.method = parent ? parent.method : s
    @scopes << s
    s
  end

  def home(scope, depth)
    depth.times { scope = scope.parent }
    scope
  end

  def param_names(params) = params ? params.compact_child_nodes.filter_map { _1.respond_to?(:name) ? _1.name : nil } : []

  def call(node, scope)
    @reopened = true if %i[refine using eval instance_eval class_eval define_method].include?(node.name)
    @calls[node.name] << [node, scope]
    @arith << node if OPS.include?(node.name) && node.receiver && operand(node)
    @arith << node if node.name == :-@ && node.arguments.nil?
  end

  def operand(node) = self.class.operand(node)
  def strip(node) = self.class.strip(node)

  # 代入の右辺。値の式がわからない代入（`||=`・ブロックの中からの代入・`*r` を含む多重代入など）は、型のわからない変数にする
  def write(node, scope, depth, value)
    s = home(scope, depth)
    @home[node] = s
    key = [s, node.name]
    @writes[key] << (depth.zero? ? value : nil)
    @arith << node if node.is_a?(Prism::LocalVariableOperatorWriteNode) && OPS.include?(node.binary_operator)
  end

  def tuple(node)
    @tuple ||= {}.compare_by_identity
    values = node.value.is_a?(Prism::ArrayNode) ? node.value.elements : []
    return if node.rest || !node.rights.empty? || values.size != node.lefts.size || values.any?(Prism::SplatNode)

    node.lefts.zip(values) { |l, r| @tuple[l] = r if l.is_a?(Prism::LocalVariableTargetNode) }
  end

  def key(read) = [@home[read], read.name]

  # 整数しか入らないと言い切れるローカル変数を残す。はじめは全部とみなし、整数でないかもしれない代入のあるものを除いていく
  def settle_integers
    @int = {}
    @writes.each_key { |k| @int[k] = true }
    @scopes.each { |s| s.params.each { |p| @int[[s, p]] = true } }
    # 1つのメソッドの別々のブロックにある同じ名前の変数は、Spinel では1つの型になる
    @int.keys.group_by { |s, name| [s.method, name] }.each_value { |ks| ks.each { @int.delete(_1) } if ks.size > 1 }
    loop do
      bad = @int.keys.reject { |k| integer_local?(k) }
      break if bad.empty?

      bad.each { @int.delete(_1) }
    end
  end

  def integer_local?(key)
    s, name = key
    return false if s.params.include?(name) && !integer_param?(s, name)

    @writes.fetch(key, []).all? { |v| v && (v.is_a?(Prism::LocalVariableOperatorWriteNode) ? op_write_int?(v) : int?(v.is_a?(Prism::LocalVariableWriteNode) ? v.value : v)) }
  end

  def op_write_int?(node) = INT_OPS.include?(node.binary_operator) && int?(node.value) || node.binary_operator == :** && natural?(node.value)

  # 必須の引数だけのメソッドで、どの呼び出しも整数を渡すか
  def integer_param?(scope, name)
    d = scope.node
    return false unless d.is_a?(Prism::DefNode) && @defs[d.name].size == 1 && DYNAMIC.none? { @calls.key?(_1) }

    ps = d.parameters
    return false if ps.rest || ps.keywords.any? || ps.optionals.any? || ps.posts.any? || ps.block || ps.keyword_rest

    i = ps.requireds.index { _1.respond_to?(:name) && _1.name == name }
    calls = @calls.fetch(d.name, [])
    i && !calls.empty? && calls.all? do |c, _|
      args = c.is_a?(Prism::CallNode) && c.arguments&.arguments
      args && args.size == ps.requireds.size && args.none?(Prism::SplatNode) && int?(args[i])
    end
  end

  # 自作のメソッドにもある名前か。`attr_accessor :size`・`Struct.new(:size)` などは、文面にシンボルがある
  def own_name?(name) = @defs.key?(name) || @calls.fetch(name, []).any? { |n, _| n.is_a?(Prism::SymbolNode) }

  def int?(node)
    node = strip(node)
    case node
    when Prism::IntegerNode then true
    when Prism::LocalVariableReadNode then @int.key?(key(node))
    when Prism::LocalVariableWriteNode then int?(node.value)
    when Prism::CallNode
      return false if node.safe_navigation? || INT_CALLS.include?(node.name) && own_name?(node.name)
      return node.name == :-@ && int?(node.receiver) || INT_CALLS.include?(node.name) if node.receiver && node.arguments.nil? && node.block.nil?
      return true if node.name == :getbyte && node.receiver && operand(node)
      return false unless node.receiver && operand(node) && int?(node.receiver)

      INT_OPS.include?(node.name) && int?(operand(node)) || node.name == :** && natural?(operand(node))
    else false
    end
  end

  def natural?(node) = (node = strip(node)).is_a?(Prism::IntegerNode) && node.value >= 0

  def grow
    @big = {}
    @loops.each do |loop, scope|
      pairs = []
      writes = []
      inside(loop.statements) do |n|
        writes << n if n.is_a?(Prism::LocalVariableOperatorWriteNode) || n.is_a?(Prism::LocalVariableWriteNode)
        pairs << [key(n), key(n.value)] if n.is_a?(Prism::LocalVariableWriteNode) && self.class.local?(n.value)
        n.lefts.each { |l| (r = @tuple[l]) && self.class.local?(r) && pairs << [key(l), key(r)] } if n.is_a?(Prism::MultiWriteNode)
      end
      # Spinel が見るのは 256 個まで
      next if pairs.size > 256

      writes.each { |n| promote(key(n)) if grows?(n, pairs, loop, scope) }
    end
  end

  def inside(node, &blk)
    case node
    when Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode then return
    end

    blk.(node)
    node.compact_child_nodes.each { inside(_1, &blk) }
  end

  def grows?(node, pairs, loop, _scope)
    return %i[* **].include?(node.binary_operator) if node.is_a?(Prism::LocalVariableOperatorWriteNode)

    v = node.value
    direct = v.is_a?(Prism::CallNode) && v.receiver && operand(v)
    if direct && %i[* **].include?(v.name)
      [v.receiver, operand(v)].any? { from?(_1, node, pairs) }
    elsif direct && v.name == :+ && [v.receiver, operand(v)].all? { self.class.local?(_1) }
      [v.receiver, operand(v)].all? { from?(_1, node, pairs) }
    else
      v = strip(v)
      v.is_a?(Prism::CallNode) && !@defs.key?(:coerce) && !@defs.key?(:method_missing) && !bounded?(loop) &&
        self.class.radix(v).any? { from?(_1, node, pairs) }
    end
  end

  # 回る数がリテラルで決まるかもしれないループか（`i < 4`。Spinel は桁数から 62 ビットに収まるとわかれば Integer のままにする）
  def bounded?(loop)
    nested = false
    inside(loop.statements) { nested = true if _1.is_a?(Prism::WhileNode) || _1.is_a?(Prism::BlockNode) || _1.is_a?(Prism::UntilNode) }
    p = strip(loop.predicate)
    nested || !p.is_a?(Prism::CallNode) || (operand(p) && strip(operand(p)).is_a?(Prism::IntegerNode))
  end

  # read の値が、`x = y` をたどって、代入 node の変数から来るか（Spinel は 11 回までたどる）
  def from?(read, node, pairs)
    return false unless self.class.local?(read)

    target = key(read)
    seen = [key(node)]
    11.times do
      return true if seen.include?(target)

      seen |= pairs.filter_map { |dst, src| dst if seen.include?(src) }
    end
    seen.include?(target)
  end

  def promote(key) = (@big[key] = true if @int.key?(key))

  # Bignum の型の式を代入した変数も Bignum の型になる
  def cascade
    loop do
      before = @big.size
      @writes.each do |k, vs|
        next if @big.key?(k)

        promote(k) if vs.any? { |v| v && big?(v.is_a?(Prism::LocalVariableWriteNode) || v.is_a?(Prism::LocalVariableOperatorWriteNode) ? v.value : v) }
      end
      break if @big.size == before
    end
  end

  def big?(node)
    node = strip(node)
    case node
    when Prism::IntegerNode then !WORD.cover?(node.value)
    when Prism::LocalVariableReadNode then @big.key?(key(node))
    when Prism::CallNode then constant?(node) || big_call?(node)
    else false
    end
  end

  # 整数どうしの演算は、どちらかが Bignum の型なら結果も Bignum の型（`**`・ずらす演算は左辺だけを見る）
  def big_call?(node)
    return false if node.safe_navigation? || !node.receiver || !int?(node)
    return big?(node.receiver) if %i[-@ ** << >>].include?(node.name)

    INT_OPS.include?(node.name) && (big?(node.receiver) || big?(operand(node)))
  end

  # リテラルどうしの `2 ** 70`・`1 << 70` で、値が 64 ビットを超えるもの
  def constant?(node)
    return false unless %i[** pow <<].include?(node.name) && node.receiver && operand(node)

    a, b = [node.receiver, operand(node)].map { node.name == :<< ? _1 : strip(_1) }
    return false unless [a, b].all?(Prism::IntegerNode) && b.value.between?(0, 100_000) && WORD.cover?(a.value)

    # `1 << 63` だけは、Spinel が Integer の型のまま RangeError にする
    !WORD.cover?(a.value.public_send(node.name, b.value)) && !(node.name == :<< && a.value.abs == 1 && b.value == 63)
  end

  # 整数どうしの計算で、どちらかが Bignum の型か（`**`・`<<` は左辺）
  def exact?(node)
    if node.is_a?(Prism::LocalVariableOperatorWriteNode)
      k = key(node)
      return false unless @int.key?(k)

      return @big.key?(k)
    end

    (OPS.include?(node.name) || node.name == :-@) && big_call?(node)
  end
end

# 読んだ AST（harness/ast.rb の JSON の形）に、正確な計算の印 `exact` をつける
module GrowthMarks
  SENDS = %w[** << -@].freeze
  # `while` の中で変数が増えることだけを示す、呼ばれないメソッド。書き換えで代入の形が変わり、Lean の `Program.grows` が増える変数を
  # 見つけられないときに足す
  WITNESS = begin
    v = { t: "var", name: "x" }
    { t: "def", name: "__sr_grows", params: [],
      body: { t: "while", cond: { t: "false" }, body: { t: "assign", name: "x", value: { t: "binop", op: "*", lhs: v, rhs: v } } } }.freeze
  end

  module_function

  def mark(e)
    case e[:t]
    when "assign", "cassign" then e.merge(value: mark(e[:value]))
    when "binop", "op_call" then %w[+ - *].include?(e[:op]) ? e.merge(exact: true) : e
    when "send" then SENDS.include?(e[:name]) ? e.merge(exact: true) : e
    when "neg" then e.merge(exact: true)
    else e
    end
  end

  # Lean の `Expr.grows` と同じ判定
  def grows?(e, inside = false)
    case e
    when Array then e.any? { grows?(_1, inside) }
    when Hash
      return true if inside && (%w[assign cassign].include?(e[:t]) && step?(e[:value]) || e[:t] == "masgn" && e[:values].any? { step?(_1) })

      e.any? { |k, v| grows?(v, inside || k == :body && %w[while do_while].include?(e[:t])) }
    else false
    end
  end

  def local?(e) = %w[var cvar].include?(e[:t])
  def scales?(e) = %w[binop op_call].include?(e[:t]) && e[:op] == "*" || e[:t] == "send" && %w[* ** pow <<].include?(e[:name])

  def step?(e)
    if %w[binop op_call].include?(e[:t]) then op, a, b = e[:op], e[:lhs], e[:rhs]
    elsif e[:t] == "send" && e[:args].size == 1 then op, a, b = e[:name], e[:recv], e[:args][0]
    else return false
    end
    %w[* ** pow].include?(op) && (local?(a) || local?(b)) || op == "+" && local?(a) && local?(b) ||
      %w[+ | ^].include?(op) && (scales?(a) || scales?(b))
  end
end

if $PROGRAM_NAME == __FILE__
  g = Growth.new(Prism.parse_file(ARGV[0]).value)
  p g.locals
  g.exact.each_key { puts "#{_1.location.start_line}: #{_1.slice}" }
end
