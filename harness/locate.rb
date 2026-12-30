# frozen_string_literal: true

# 意味論で止まった場所（意味論の対象外・fuel 切れ）を、メソッドやブロックの中まで探す（
# docs/decisions/2026-12-01-balas-locate.md）。bin/spinelean check・run が使う。
#
# 評価器は位置を持たないので、意味論の AST に「印」を入れたプログラムを作って意味論で実行し、
# stdout に出た印の並びから、止まったときに実行していた文と、そこまでの呼び出しの並びを組み立てる。
#
#   文の前:            puts "\x01spinelean:s <行>\x01"
#   メソッドの本体の前: puts "\x01spinelean:d <行> <名前>\x01"
#   ブロック・Proc の本体の前: puts "\x01spinelean:b <行> <メソッドの名前>\x01"
#   ユーザーのコードを呼びうる呼び出し e: [puts("\x01spinelean:c <番号>\x01"), e, puts("\x01spinelean:r <番号>\x01")][1]
#
# 印は spinelean の Ruby の中の式（puts と ASCII の文字列、配列のリテラルと [] ）だけで書くので、印を入れたプログラムも
# 意味論で実行できる。印の分だけ fuel を多く使うので、止まり方（例外のクラスと理由）が元のプログラムと同じときだけ使う。
#
# harness/ast.rb（信頼する基盤）は変えない。ここでは SpinelAst のメソッドを、@trace が立っているときだけ包む。
# 場所を知らせるためだけの道具で、定理にも差分テストの判定にも使わない（信頼する基盤の外）。

require_relative "ast"

module SpinelLocate
  MARK = "\u0001spinelean:"
  MARK_RE = /\x01spinelean:([^\x01]*)\x01\n/n

  # 呼び出しの並びの1段。kind は :top・:def・:block、owner はメソッドの名前（トップレベルなら nil）、
  # line はその段でいま実行している文の行
  Frame = Struct.new(:kind, :owner, :start, :line, keyword_init: true) do
    def label
      where = owner ? "#{owner} の" : "トップレベルの"
      kind == :block ? "#{where}ブロックの #{line} 行目" : "#{where} #{line} 行目"
    end
  end
  Pending = Struct.new(:id)

  module_function

  def mark(payload) = { t: "puts", args: [{ t: "str", v: "#{MARK}#{payload}\u0001" }] }
  def seq(a, b) = { t: "seq", first: a, second: b }

  # 印を入れた意味論の AST（JSON にする前のハッシュの並び）
  def program(source, path)
    # 書き換えが置く `hash`・`eql?`（Method の値など）にも印を入れない
    rewritten = SourceRewrite.apply(source)
    SpinelAst.instance_variable_set(:@trace, true)
    SpinelAst.instance_variable_set(:@trace_id, 0)
    SpinelAst.instance_variable_set(:@trace_procs, !source.b.match?(/\.\s*(?:sort!?|min|max)\s*\([^()\n]*&/n) && !quiet_calls_proc?(rewritten))
    SpinelAst.instance_variable_set(:@trace_quiet, quiet_names(rewritten))
    SpinelAst.instance_variable_set(:@trace_next, steps_enumerator?(source))
    SpinelAst.program(source, path)
  ensure
    SpinelAst.instance_variable_set(:@trace, false)
  end

  QUIET = %i[<=> hash eql?].freeze

  # ブロックが出力も変数も変えないときだけ意味論で並べる呼び出しか。ブロックに印を入れない。
  # Array#sort・sort!（docs/decisions/2026-12-13-array-rest.md）と、ブロックつきの sort で並べる Set の min(n)・max(n)
  # （docs/decisions/2026-12-14-set-rest.md）
  def quiet_block?(node)
    return false unless node.is_a?(Prism::CallNode) && node.block

    %i[sort sort!].include?(node.name) || (%i[min max].include?(node.name) && !node.arguments.nil?)
  end

  STEPS = %i[next peek].freeze

  # Enumerator を `next` などで1つずつ進めるプログラムか。回し直す `each` やブロックが出力するときは意味論が止めるので、
  # それらに印を入れない（docs/decisions/2026-12-29-blockless-enumerable.md）
  def steps_enumerator?(source)
    each_node(Prism.parse(source).value) { |n| return true if n.is_a?(Prism::CallNode) && n.receiver && STEPS.include?(n.name) }
    false
  end

  # `Enumerator.new { |y| ... }` か
  def generator_block?(node)
    node.is_a?(Prism::CallNode) && node.block && node.name == :new && node.receiver.is_a?(Prism::ConstantReadNode) &&
      node.receiver.name == :Enumerator
  end

  # `next` が回し直すメソッドの名前: `each` と、`to_enum(:m)` に渡したもの
  def stepped_names(source)
    names = [:each]
    each_node(Prism.parse(source).value) do |n|
      next unless n.is_a?(Prism::CallNode) && %i[to_enum enum_for].include?(n.name)

      first = n.arguments&.arguments&.first
      names << first.unescaped.to_sym if first.is_a?(Prism::SymbolNode)
    end
    names
  end

  # クラスの名前の見せ方を変える、文字列を返すだけの `def self.name` か
  def shown_name?(node)
    node.name == :name && node.receiver && node.body.is_a?(Prism::StatementsNode) && node.body.body.map(&:class) == [Prism::StringNode]
  end

  # 印を入れないメソッドが Proc を呼ぶか。どの Proc かは文面から決まらない
  def quiet_calls_proc?(source)
    each_node(Prism.parse(source).value) do |n|
      each_node(n) { |m| return true if m.is_a?(Prism::CallNode) && m.name == :call } if n.is_a?(Prism::DefNode) && QUIET.include?(n.name)
    end
    false
  end

  # 印を入れないメソッドの名前: `<=>`・`hash`・`eql?` と、その本体や、並べ替えのブロックから（いくつか先まで）呼ばれうるもの
  def quiet_names(source)
    calls = Hash.new { |h, k| h[k] = [] }
    sorting = []
    each_node(Prism.parse(source).value) do |n|
      if quiet_block?(n)
        each_node(n.block) { |m| sorting << m.name if m.is_a?(Prism::CallNode) }
        next
      end
      next unless n.is_a?(Prism::DefNode)

      called = calls[n.name]
      each_node(n) { |m| called << m.name if m.is_a?(Prism::CallNode) }
    end
    quiet = QUIET | (sorting & calls.keys)
    quiet |= stepped_names(source) & calls.keys if steps_enumerator?(source)
    quiet.each { |name| quiet.concat((calls.fetch(name, []) & calls.keys) - quiet) }
  end

  def each_node(node, &)
    yield node
    node.compact_child_nodes.each { each_node(_1, &) }
  end

  # 印の並びを読んで、[印を除いた stdout, 止まったときの呼び出しの並び（内側から）] を返す
  def frames(stdout)
    events = []
    clean = stdout.b.gsub(MARK_RE) { events << ::Regexp.last_match(1); "" }
    stack = [Frame.new(kind: :top)]
    events.each do |ev|
      kind, *rest = ev.split(" ")
      case kind
      when "s" then stack.reverse_each.find { _1.is_a?(Frame) }.line = rest[0].to_i
      when "d" then stack << Frame.new(kind: :def, start: rest[0].to_i, owner: rest[1])
      when "b"
        # 組み込みのメソッド（each など）はブロックを何度も呼ぶ。呼び出しの印 c と r は組み込みのメソッドの呼び出しの外側にしか
        # ないので、終わったブロックの段がすぐ上に残っている。ブロックはいつも印のついた呼び出しから呼ばれるので、
        # すぐ上のブロックの段は終わったもの
        stack.pop while stack.last.is_a?(Frame) && stack.last.kind == :block
        stack << Frame.new(kind: :block, start: rest[0].to_i, owner: rest[1])
      when "c" then stack << Pending.new(rest[0])
      when "r"
        # 対応する c までを取り除く（その間の段は、終わったメソッドやブロック。break で抜けたものも含む）
        if stack.any? { _1.is_a?(Pending) && _1.id == rest[0] }
          stack.pop until stack.last.is_a?(Pending) && stack.last.id == rest[0]
          stack.pop
        end
      end
    end
    [clean, stack.grep(Frame).select(&:line).reverse]
  end

  # SpinelAst のメソッドを包む。@trace が立っていなければ元のまま
  module Tracer
    CALL_TAGS = %w[call call_block call_proc yield new send_block send_proc].freeze

    def stmts(nodes, discard: false)
      return super unless @trace
      return { t: "nil" } if nodes.empty?
      # 値を使わない位置（discard）の文は stmt で読む（多重代入を読むため）
      traced = ->(n, d) { SpinelLocate.seq(SpinelLocate.mark("s #{n.location.start_line}"), stmt(n, d)) }
      nodes[0..-2].reverse.reduce(traced.(nodes.last, discard)) { |acc, n| { t: "seq", first: traced.(n, true), second: acc } }
    end

    def top(node)
      j = super
      # モジュールの定義はクラスの文と定数の代入の文の並び
      return j unless @trace && j.is_a?(Hash) && j[:t] == "expr"
      j.merge(e: SpinelLocate.seq(SpinelLocate.mark("s #{node.location.start_line}"), j[:e]))
    end

    def class_node(node)
      return super unless @trace
      saved = @trace_class
      @trace_class = node.constant_path.name.to_s
      super
    ensure
      @trace_class = saved if @trace
    end

    # モジュールの関数の持ち主は `M.f`、インスタンスメソッドは `M#f`
    def module_node(node)
      return super unless @trace
      saved = @trace_class
      @trace_class = node.constant_path.name.to_s
      super
    ensure
      @trace_class = saved if @trace
    end

    def def_json(node)
      return super unless @trace
      # `<=>` の本体には印を入れない。Array#sort は `<=>` が出力もヒープも変えないときだけ意味論で並べる
      # （docs/decisions/2026-12-08-user-cmp-sort.md）ので、印の puts と呼び出しを包む配列で止まり方が変わってしまう
      # `hash`・`eql?` も同じ（Hash のキーを探すときは、出力もヒープも変えないものだけを呼ぶ。docs/decisions/2026-12-24-value-object-keys.md）。
      # それらが呼ぶメソッドにも入れない（quiet_names）
      # `def self.name = "K"` も同じ（NoMethodError の文は、本体が文字列だけの `name` だけを読む。docs/decisions/2026-12-27-runtime-calls.md）
      return untraced { super } if @trace_quiet.include?(node.name) || SpinelLocate.shown_name?(node)
      saved = @trace_owner
      @trace_owner = if @trace_class
                       node.receiver ? "#{@trace_class}.#{node.name}" : "#{@trace_class}##{node.name}"
                     else
                       node.name.to_s
                     end
      h = super
      h.merge(body: SpinelLocate.seq(SpinelLocate.mark("d #{node.location.start_line} #{@trace_owner}"), h[:body]))
    ensure
      @trace_owner = saved if @trace
    end

    def block(node, discard: false)
      h = super
      return h unless @trace
      h.merge(body: SpinelLocate.seq(block_mark(node), h[:body]))
    end

    # Array#sort などは、渡された Proc も、出力も変数も変えないときだけ意味論で並べる。どの Proc が渡るかは文面から決まらないので、
    # `sort(&f)` などがあるプログラムでは、どの Proc の本体にも印を入れない
    def proc_lit(node, lam, **)
      return untraced { super } if @trace && !@trace_procs

      h = super
      return h unless @trace
      h.merge(body: SpinelLocate.seq(block_mark(node), h[:body]))
    end

    def untraced
      @trace = false
      yield
    ensure
      @trace = true
    end

    def block_mark(node) = SpinelLocate.mark(["b", node.location.start_line, @trace_owner].compact.join(" "))

    def expr(node)
      return untraced { super } if @trace && (SpinelLocate.quiet_block?(node) || (@trace_next && SpinelLocate.generator_block?(node)))
      j = super
      return j unless @trace && (node.is_a?(Prism::CallNode) || node.is_a?(Prism::YieldNode)) && user_code?(j)
      id = (@trace_id += 1)
      { t: "send", name: "[]", args: [{ t: "int", v: "1" }],
        recv: { t: "array", elems: [SpinelLocate.mark("c #{id}"), j, SpinelLocate.mark("r #{id}")] } }
    end

    # ユーザーのメソッド・ブロック・Proc を呼びうる呼び出しか（組み込みのメソッドだけを呼ぶものは包まない）
    def user_code?(j)
      case j[:t]
      when *CALL_TAGS then true
      when "send" then j[:name] == "call" || @class_methods.include?(j[:name])
      when "binop" then @class_methods.include?(j[:op])
      else false
      end
    end
  end

  SpinelAst.singleton_class.prepend(Tracer)
end
