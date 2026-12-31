# frozen_string_literal: true

require "prism"
require_relative "iseq_cache"
require "stringio" # CORE_NAMES の名前を Object.const_get で見る
require_relative "core_methods"
require_relative "fresh_strings"

# 意味論の AST に直接の形がない書き方を、同じに動く spinelean の Ruby に書き換える（docs/decisions/2026-12-23-source-rewrite.md）。
# 文面から文面への変換で、SpinelAst.program が、そのままでは読めなかったファイルにだけ使う。行の数は変えない（知らせる行番号がずれないように）。
#
#   $CRUBY harness/source_rewrite.rb FILE.rb   # 書き換えた後の Ruby を stdout に出す
#
# 書き換えるものと順は、このファイルの終わりの PASSES に並べる（クラスごとの説明と、決定の記録の表を見る）。
#
# どれも、書き換えて同じに動くと文面から言い切れるときだけ書き換える。言い切れなければそのまま残し、あとで harness/ast.rb が
# 読めない書き方として断る。変換は証明の外（信頼する基盤）なので、前後を CRuby で動かして比べる（harness/source_rewrite_check.rb）。
module SourceRewrite
  # 書き換えて足す名前の頭。元の文面にあれば何も書き換えない
  PREFIX = "__sr_"
  # 書き換えが入れる名前（`Files__sr`・`__sr_x`）。元のファイルにあれば書き換えない
  MADE_NAME = /__sr(?![a-z0-9])/n
  # 引数がいくつでも、1つの配列で受け取る lambda の引数の名前。harness/ast.rb がそのまま読む（docs/decisions/2026-12-27-runtime-calls.md）
  MANY = "#{PREFIX}many".freeze
  # 渡されなかったキーワード引数の印
  UNSET = ":#{PREFIX}unset".freeze

  # 何も読み込まない CRuby の、トップレベルのクラスとモジュール（動いているプロセスに聞くと、読み込んだライブラリで変わる）
  CORE_ERRORS = %i[ArgumentError ClosedQueueError EOFError EncodingError Exception FiberError FloatDomainError FrozenError IOError IndexError
                   Interrupt KeyError LoadError LocalJumpError NameError NoMatchingPatternError NoMatchingPatternKeyError NoMemoryError NoMethodError
                   NotImplementedError RangeError RegexpError RuntimeError ScriptError SecurityError SignalException StandardError StopIteration
                   SyntaxError SystemCallError SystemExit SystemStackError ThreadError TypeError UncaughtThrowError ZeroDivisionError].freeze
  CORE_NAMES = (CORE_ERRORS + %i[Array BasicObject Binding Class Comparable Complex ConditionVariable Data Dir Encoding Enumerable Enumerator Errno
                                 FalseClass Fiber File FileTest Float GC Hash IO Integer Kernel Marshal MatchData Math Method Module Mutex NilClass
                                 Numeric Object ObjectSpace Pathname Proc Process Queue Ractor Random Range Rational Refinement Regexp Ruby RubyVM Set
                                 Signal SizedQueue String Struct Symbol Thread ThreadGroup Time TracePoint TrueClass UnboundMethod UnicodeNormalize
                                 Warning ErrorHighlight DidYouMean SyntaxSuggest Gem StringIO]).freeze

  # 値を見て、呼ぶメソッドの名前を実行時に決めるもの
  DYNAMIC = %i[send __send__ public_send method public_method instance_method define_method alias_method enum_for to_enum instance_eval
               class_eval module_eval eval].freeze
  BUILTIN = ([BasicObject, Object, Kernel, Module, Class, Comparable, Enumerable, Array, Hash, String, Symbol, Integer, Float, Rational,
              Complex, Range, Proc, Method, UnboundMethod, Exception, NameError, KeyError, StopIteration, Struct, Data, Regexp, MatchData, Enumerator,
              Enumerator::Lazy, Enumerator::Yielder, Enumerator::Chain, Time, IO, NilClass, TrueClass, FalseClass, Random, Thread, Fiber, Set, Mutex, Queue,
              SizedQueue, ConditionVariable, Encoding].flat_map { |c|
                c.instance_methods + c.private_instance_methods
              } + %i[rewind string read write getc ungetc truncate reopen date year month day call new]).uniq.to_h { [_1, true] }.freeze

  module_function

  # 組み込みのメソッドのうち Ruby で書かれていて、引数を1つまでしか受け取らないもの
  RUBY_BUILTINS = { first: 1, last: 1, sample: 1, unpack: 1, unpack1: 1, truncate: 1, ceildiv: 1 }
                  .merge(%i[shuffle shuffle! abs magnitude zero? even? odd? positive? negative? to_i to_int to_f to_sym size ord integer? numerator
                            denominator bit_length times tap then yield_self class frozen? clone].to_h { [_1, 0] }).freeze

  # メソッドの名前と、受け取れる引数の数の上限（同じ名前の def のうち、いちばん少ないもの。`*r` を持つ def は数えない）
  def capacities(nodes)
    out = {}
    fit = ->(name, n) { out[name] = [out[name], n].compact.min }
    nodes.each do |n|
      case n
      when Prism::DefNode
        ps = n.parameters
        max = ps ? ps.requireds.size + ps.optionals.size + ps.posts.size : 0
        fit[n.name == :initialize ? :new : n.name, max] unless ps&.rest
      when Prism::CallNode
        next unless n.receiver.nil? && %i[attr_reader attr_accessor].include?(n.name)

        (n.arguments&.arguments || []).each { |a| fit[a.unescaped.to_sym, 0] if a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) }
      end
    end
    RUBY_BUILTINS.merge(out)
  end

  # `*x` の前だけで、受け取れる数より2つ以上多い呼び出し。CRuby 4.0.4 は ArgumentError の「given」に、渡した数より多い数を書くことがある
  # （`def m(a)` に `m(1, 2, 3, *[])` で given 4。`&b` を持つ def や Method#call では正しい）
  def overfull?(call, capacities)
    as = call.arguments&.arguments || []
    front = as.index { _1.is_a?(Prism::SplatNode) } or return false
    name = call.name
    if %i[send __send__ public_send].include?(name) && (as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode))
      name = as[0].unescaped.to_sym
      front -= 1
    end
    capacities.key?(name) && front >= capacities[name] + 2
  end

  # 同じファイルを、読み方を変えて何度か読む（harness/ast.rb の read_first・handed_program）ので、最後の1つを覚えておく
  def apply(source, passes = PASSES)
    now = [source, source.encoding, passes, @text_kept, merged?(source)]
    key, out = @last
    key, out = @last = [[source.dup, *now.drop(1)], apply_passes(source, passes).dup] unless key == now
    out == source ? source : out.dup
  end

  # いくつかのファイルを合わせた文面か。`File.read(__FILE__)` の読み方が変わるので、覚えておく答えの鍵に入れる
  def merged?(source) = defined?(RequiredFiles) ? RequiredFiles.merged?(source) : false

  # 文字列の中身も、呼び出しかもしれないものとして調べる（Pass#code が空白にしない）読み方で、ブロックを動かす
  def keeping_text
    @text_kept = true
    yield
  ensure
    @text_kept = false
  end

  def text_kept? = @text_kept ? true : false

  def apply_passes(source, passes, undefined = nil)
    # ロケールによっては US-ASCII の印がついて渡ってくる。中身が UTF-8 として正しければ UTF-8 として読む
    utf8 = source.dup.force_encoding(Encoding::UTF_8)
    return source if !utf8.valid_encoding? || made_name?(utf8)
    # 自分のソースの続きを DATA で読むプログラムは、書き換えると結果が変わる。`File.read(__FILE__)` は、FilePass が元の文面を渡す
    return source if source.b.match?(/^__END__$/n)

    utf8 = states(utf8).start { ready(utf8) } or return source

    passes = FIRST.select { _1.seen?(source) } + (passes - FIRST)
    out = rewrite(utf8, passes, undefined)
    out == source.dup.force_encoding(Encoding::UTF_8) ? source : out
  end

  # 書き換えが入れる形の名前があるか。コメントの中は、PREFIX のつくものだけを数える
  def made_name?(utf8)
    return true if utf8.include?(PREFIX)
    return false unless utf8.b.match?(MADE_NAME)

    code = utf8.b
    Prism.parse(utf8).comments.each { |c| code[c.location.start_offset, c.location.length] = " " * c.location.length }
    code.match?(MADE_NAME)
  end

  # どこにも定義がなく、BareCallPass が例外に書き換える名前の [行番号, 名前, 例外のクラス] の並び（bin/spinelean check の警告）
  def undefined_names(source)
    apply_passes(source, PASSES.take(PASSES.index(BareCallPass) + 1), found = [])
    lines = source.b.lines
    found.uniq.select { |line, name,| lines[line - 1]&.include?(name.b) }.sort
  end

  # 書き換えを始める文面。書き換えられない形があれば nil
  def ready(utf8)
    root = Prism.parse(utf8).value
    if superclass_mismatch?(root)
      utf8 = rewrite(utf8, [MismatchPass])
      root = Prism.parse(utf8).value
      return if superclass_mismatch?(root)
    end
    utf8 unless HiddenSelf.new(utf8, root, nil).any?
  end

  # Struct や Data をふつうのクラスに書き換えてから、ほかの書き換えをする（harness/source_rewrite_struct_bases.rb・
  # source_rewrite_data_bases.rb）。どちらもなければ source のまま
  def structs(source) = with_bases(source, [StructBasePass])
  def records(source) = with_bases(source, [DataBasePass])
  def structs_and_records(source) = with_bases(source, [StructBasePass, DataBasePass])

  def with_bases(source, passes)
    kinds = { StructBasePass => "Struct", DataBasePass => "Data" }
    return source unless passes.all? { |c| source.b.include?(kinds[c]) && apply(source, [c]) != apply(source, []) }

    rewrite(source.dup.force_encoding(Encoding::UTF_8), [*FIRST.select { _1.seen?(source) }, *passes, *(PASSES - FIRST)])
  end

  # 開き直すクラスに、前と違う上のクラスを書いているか、クラスとモジュールに同じ名前を使っているか。Ruby はそこで TypeError になるので、
  # クラスを1つにまとめる書き換えをどれもしない
  def superclass_mismatch?(node, path = [], seen = {})
    if node.is_a?(Prism::ClassNode) || node.is_a?(Prism::ModuleNode)
      path += [node.constant_path.slice]
      up = node.superclass&.slice if node.is_a?(Prism::ClassNode)
      kind, before = seen[path]
      return true if kind && kind != node.class
      return true if up && kind && (before != up || !up.match?(/\A[\w:]+\z/))

      seen[path] = [node.class, before || up]
    end
    node.compact_child_nodes.any? { superclass_mismatch?(_1, path, seen) }
  end

  # 段の途中の状態: 文面と、Counter の中身。tree は文面を読んだもの（最初に使うときに読む。読めなければ nil）。
  # after は、この状態に段を1つ動かした後の状態。段の答えは状態だけで決まるので、段の並びを変えて何度か書き換えるとき（harness/ast.rb の
  # read_first・handed_program）、同じところは動かし直さない
  State = Struct.new(:src, :n, :lists, :after, :parsed, :tree) do
    def tree = self[:tree] ||= (self.parsed ||= Prism.parse(src, freeze: true)).then { |r| Tree.of(r.value, r.comments) if r.success? }

    def step(pass, states)
      after[pass] ||= begin
        count = Counter.new(n, lists.dup, states.source, states.undefined)
        run = pass.new(src, tree.root, count, tree)
        out = run.run
        states.reach(out, count.n, count.lists).tap { |s| s.parsed ||= run.parsed if run.parsed&.source&.source == out }
      end
    end
  end

  # 1つのファイルを書き換える間に出てきた状態。同じ文面と Counter は、同じ State にまとめる
  class States
    # source: 最初の文面。undefined: 段が見つけた、定義のない名前を足していく並び（集めないなら nil）
    attr_reader :source, :undefined

    def initialize(source, undefined = nil)
      @source = source
      @undefined = undefined
      @found = {}
    end

    # 最初の文面についての答え（nil もありうる）を、1度だけ block で求める
    def start = defined?(@start) ? @start : @start = yield

    def reach(src, n, lists)
      @found[[src, src.encoding, n, lists]] ||= State.new(src, n, lists.freeze, {}.compare_by_identity)
    end
  end

  # source から始める書き換えの状態。最後の1つだけを覚えておく。Pass#code は文字列の中身を残すかで変わるので、残す読み方の状態は分ける
  def states(source)
    now = [source, text_kept?, merged?(source)]
    key, found = @states
    key, found = @states = [now, States.new(source)] unless key == now
    found
  end

  # 定義のない名前を集めるときは、段をはじめから動かす（覚えてある答えには、集めたものがない）
  def rewrite(source, passes, undefined = nil)
    states = undefined ? States.new(source, undefined) : states(source)
    passes.reduce(states.reach(source, 0, {})) do |state, pass|
      return source unless state.tree

      state.step(pass, states)
    end.src
  end

  # 木のノードの並び（上から、左から）と、それぞれの親。段は読むだけで、書き換えない
  # comments はコメントの並び（知らなければ nil）、code は Pass#code が最初に作ったもの
  # below は、ノードごとの Pass#descendants の答え
  Tree = Struct.new(:root, :nodes, :parent, :comments, :code, :below) do
    def self.of(root, comments = nil)
      parent = {}.compare_by_identity
      nodes = Nodes.new
      stack = [root]
      while (n = stack.pop)
        nodes << n
        n.compact_child_nodes.reverse_each { |c| parent[c] = n; stack << c }
      end
      new(root, nodes, parent.freeze, comments, nil, {}.compare_by_identity)
    end
  end

  # Pass#code の文面。正規表現を渡す match? の答えは覚えておく（同じ段が、メソッドごとに同じ正規表現で全体を探す）
  class Code < String
    def initialize(text)
      super
      @matched = {}
    end

    def match?(pattern, *at) = at.empty? && pattern.is_a?(Regexp) ? @matched.fetch(pattern) { @matched[pattern] = super } : super
  end

  # ノードの並び。どの段も同じクラスのノードを探すので、クラスごとの並びを1度だけ作る
  class Nodes < Array
    # Prism のノードのクラスは、Prism::Node のほかに下のクラスを持たない
    def grep(pattern, &) = block_given? || !pattern.is_a?(Class) || pattern == Prism::Node ? super : of(pattern)

    # classes のどれかのノードだけの並び。順はもとのまま
    def of(*classes)
      @kinds ||= group_by(&:class)
      (@found ||= {})[classes] ||= merged(@kinds.values_at(*classes).compact).freeze
    end

    private def merged(lists)
      return lists[0] || [] if lists.size < 2

      @place ||= each_with_index.with_object({}.compare_by_identity) { |(n, i), at| at[n] = i }
      lists.flatten(1).sort_by { |n| @place[n] }
    end

    def any?(*pattern, &) = pattern[0].is_a?(Class) ? !grep(pattern[0]).empty? : super
  end

  # 書き換えるノードと、その後の文面を作る手続き
  class Edits < Hash
    def initialize
      super
      compare_by_identity
    end

    def []=(node, edit)
      @above = nil unless key?(node)
      super
    end

    def update(*)
      @above = nil
      super
    end

    def replace(other)
      @above = nil
      super
    end

    # 書き換えるノードと、それを中に持つノードの表。文面を作るときに、書き換えのない枝をたどらずに済む。
    # 木の外のノードを書き換えるときは、上にあるものがわからないので false
    def above(parent, root)
      return @above unless @above.nil?

      @above = false
      return @above unless each_key.all? { |n| n.equal?(root) || parent.key?(n) }

      @above = {}.compare_by_identity
      each_key do |n|
        until n.nil? || @above[n]
          @above[n] = true
          n = parent[n]
        end
      end
      @above
    end
  end

  # 足した変数の番号と、RestPass が `*r` をふつうの引数にした def の r（いつも配列が入る）と、書き換える前のソースと、
  # 定義の見つからない名前を集める配列（集めないときは nil。undefined_names）
  Counter = Struct.new(:n, :lists, :original, :undefined)

  # 書き換えると同じに動くと言い切れない
  class GiveUp < StandardError; end

  # キーワード引数を持つ def の形。requireds・optionals は名前の数、kws は [名前, 必須か, 既定値のノード]、kwrest は `**o` の名前（なければ nil）
  Signature = Struct.new(:requireds, :optionals, :rest, :kws, :kwrest) do
    def keywords? = !kws.empty? || !kwrest.nil?
    def same_keywords?(other) = kws.map { _1[0, 2] } == other.kws.map { _1[0, 2] } && kwrest.nil? == other.kwrest.nil?
  end

  # 同じ名前で呼ばれうる def の集まり。initialize だけはクラスごとに分ける
  Group = Struct.new(:key, :defs, :calls, :ok) do
    def keywords? = defs.any? { _1[1].keywords? }
  end

  # 名前の並び。呼び出しごとに include? を尋ねても、名前の数だけかからない
  class Names < Array
    def initialize(names)
      super
      @index = to_h { [_1, true] }
      freeze
    end

    def include?(name) = @index.key?(name)
  end

  # 1回の書き換え。`plan` が、書き換えるノードとその後の文面を作る手続きを @edits に入れる
  class Pass
    def initialize(source, root, counter, tree = Tree.of(root))
      @src = source.b
      @enc = source.encoding
      @root = root
      @tree = tree
      @nodes = tree.nodes
      @parent = tree.parent
      @edits = Edits.new
      @counter = counter
    end

    # run が、書き換えた文面を確かめるときに読んだもの（なければ nil）
    attr_reader :parsed

    def run
      plan
      # `defined?(e)` の値は e の書き方で決まる
      @nodes.grep(Prism::DefinedNode).each { |d| descendants(d).drop(1).each { @edits.delete(_1) } }
      return @src.dup.force_encoding(@enc) if @edits.empty?

      out = render(0, @src.bytesize, [@root]).force_encoding(@enc)
      # 書き換えた文面が読めないとき（括弧の付き方が変わるなど）は、何も書き換えない
      @parsed = Prism.parse(out, freeze: true)
      @parsed.success? && out.count("\n") == @src.count("\n") ? out : @src.dup.force_encoding(@enc)
    rescue GiveUp, EncodingError
      # 文面を作るときに、書き換えられない形だとわかった。EncodingError は、名前と比べる文字列が、名前にできないバイト列のとき
      @src.dup.force_encoding(@enc)
    end

    private

    # クラスの本体とトップレベルで、このファイルのメソッドを動かさない呼び出し
    DEFINING = %i[attr_reader attr_writer attr_accessor private public protected module_function private_constant include extend require
                  alias_method def_delegator def_delegators def_instance_delegator def_instance_delegators def_single_delegator def_single_delegators].freeze
    HOOKS = %i[append_features extend_object prepend_features included extended inherited method_added singleton_method_added const_missing prepended].freeze

    # トップレベルの文 stmt までが、クラス・メソッド・値の決まった定数を定義するだけで、このファイルのメソッドを動かさないか
    def defines_only?(stmt)
      return false if stmt.nil? || hooks?

      @root.statements.body.take_while { _1.location.start_offset <= stmt.location.start_offset }.all? { |s| quiet?(s) }
    end

    def hooks? = @nodes.grep(Prism::DefNode).any? { |n| HOOKS.include?(n.name) }

    def quiet?(n)
      case n
      when Prism::DefNode then n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)
      when Prism::EmbeddedStatementsNode, Prism::EmbeddedVariableNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::YieldNode then false
      when Prism::CallNode
        known = n.receiver.nil? ? DEFINING.include?(n.name) : (n.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[n.name] == n.receiver.name) || (n.name == :freeze && n.arguments.nil?)
        known && n.compact_child_nodes.all? { quiet?(_1) }
      else
        !n.class.name.match?(/OperatorWrite|OrWrite|AndWrite|MultiWrite|Index/) && n.compact_child_nodes.all? { quiet?(_1) }
      end
    end

    # 前の段が足した関数に例外を渡すところと、その関数の中。文面は `message` でだけ読む
    def noted?(n)
      c = @parent[@parent[n]]
      (c.is_a?(Prism::CallNode) && c.receiver.nil? && c.name.match?(NOTES)) || enclosing(n, Prism::DefNode)&.name.to_s.match?(NOTES)
    end

    NOTES = /\A#{PREFIX}(?:error_(?:note|call|receiver|of_\w+)|quit)\z/

    # rescue で例外を受け取る変数か。同じ名前でも、別のメソッドの変数は別のもの
    def rescue_variable?(r) = r.is_a?(Prism::LocalVariableReadNode) && bindings(r)&.any? { |b| @parent[b].is_a?(Prism::RescueNode) }

    # rescue で受け取った例外のほかに、値を入れるところがないか
    def only_rescued?(r) = r.is_a?(Prism::LocalVariableReadNode) && bindings(r)&.all? { |b| @parent[b].is_a?(Prism::RescueNode) }

    # 変数に値を入れるノードと、引数のノード
    BINDERS = Prism.constants.grep(/\A(?:LocalVariable\w*(?:Write|Target)|\w*Parameter)Node\z/).map { Prism.const_get(_1) }.select { _1.method_defined?(:name) }.freeze

    # 変数 r を読むメソッド（かクラスの本体・トップレベル）の中で、同じ名前に値を入れるところ
    def bindings(r)
      @bindings ||= @nodes.of(*BINDERS).select(&:name).group_by { |n| [variable_scope(n), n.name] }
      @bindings[[variable_scope(r), r.name]]
    end

    def variable_scope(n) = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).object_id

    # --- 文面を作る ---

    def text(node)
      return node if node.is_a?(String)

      @edits[node] ? with_lines(node, instance_exec(&@edits[node])) : inner(node)
    end

    # def の引数の形を値にするところがあるか。MethodPass が使われていれば、Method の値の答えは文面に書いてある
    def asks_shape? = code.match?(/\b(?:parameters|arity|curry)\b/n) && !code.include?(MethodPass::BOUND)

    def inner(node) = render(node.location.start_offset, node.location.end_offset, node.compact_child_nodes)

    # def かブロックの本体 b を、block が文面から作る文面にする。`rescue` のある本体は `begin … end` にして渡す。
    # Prism では、その本体の範囲が `def` や `{` から始まるので、外側のノードごと書き換える
    def reword_body(owner, b, &block)
      return @edits[b] = -> { block.call(inner(b)) } unless b.is_a?(Prism::BeginNode) && b.begin_keyword_loc.nil?
      raise GiveUp if @edits.key?(owner)

      from = (b.statements || b.rescue_clause || b.ensure_clause).location.start_offset
      to = b.end_keyword_loc.start_offset
      @edits[owner] = lambda do
        children = owner.compact_child_nodes
        render(owner.location.start_offset, from, children) + block.call("begin; ".b + render(from, to, b.compact_child_nodes) + "end".b).b + " ".b + render(to, owner.location.end_offset, children)
      end
    end

    # [from, to) の文面。children の下の、書き換えるノードのうちいちばん外側のものを置き換える
    def render(from, to, children)
      out = +"".b
      pos = from
      outermost(children, from, to).sort_by { _1.location.start_offset }.each do |n|
        out << @src.byteslice(pos, n.location.start_offset - pos) << text(n)
        pos = n.location.end_offset
      end
      out << @src.byteslice(pos, to - pos)
    end

    def outermost(nodes, from, to)
      above = @edits.above(@parent, @root)
      nodes.flat_map do |n|
        next [] if above && !above[n] || n.location.end_offset <= from || n.location.start_offset >= to

        @edits[n] ? [n] : outermost(n.is_a?(Prism::MatchWriteNode) ? [match_call(n)] : n.compact_child_nodes, from, to)
      end
    end

    # `/(?<a>.)(?<b>.)/ =~ s` の a と b は、どれも正規表現と同じ場所を指すノードなので、別の文面にはできない
    def match_call(n)
      raise GiveUp if n.targets.any? { |t| @edits[t] && ![t.slice.b, t.name.to_s.b].include?(text(t).b) }

      n.call
    end

    # 組み込みの例外の文に、代わりのクラスの名前（names）が出たら、意味論の対象外で止める（`Integer(ENV)` など）
    def guard_messages(names)
      caught = @nodes.grep(Prism::RescueNode).filter_map { |n| n.reference.name if n.reference.is_a?(Prism::LocalVariableTargetNode) }
      asked = ->(x) { "(#{names.map { |k| "#{x}.include?(\"#{k}\")" }.join(" || ")})" }
      why = "#{PREFIX}out_of_model(\"an exception with the name of a class that the rewriting added\")"
      @nodes.each do |n|
        e = n.is_a?(Prism::CallNode) && n.name == :message && n.arguments.nil? && !n.safe_navigation? ? n.receiver : n
        next unless e.is_a?(Prism::GlobalVariableReadNode) && e.name == :$! || e.is_a?(Prism::LocalVariableReadNode) && caught.include?(e.name)
        next if @edits[n] || e.equal?(n) && !printed?(n)

        t = temp
        @edits[n] = -> { e.equal?(n) ? "(#{asked.("#{inner(n)}.to_s")} ? #{why} : #{inner(n)})" : "((#{t} = #{inner(n)}).is_a?(String) && #{asked.(t)} ? #{why} : #{t})" }
      end
    end

    # `"#{n}"`・`puts n`
    def printed?(n)
      up = @parent[n]
      return @parent[up].is_a?(Prism::EmbeddedStatementsNode) if up.is_a?(Prism::StatementsNode)

      up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) && c.receiver.nil? && %i[puts print p].include?(c.name)
    end

    LOUD = %i[puts print p pp putc printf warn display].freeze
    THROWS = %i[raise fail throw exit abort].freeze

    # 自作の to_s（か inspect）が、（ほかのメソッドを通してでも）出力したり例外を投げたりしうるか。`puts a, b` は、a を出してから b の to_s を呼ぶ
    def loud_to_s? = loud_text?(:to_s)

    def loud_text?(m)
      @loud_texts ||= {}
      return @loud_texts[m] if @loud_texts.key?(m)

      defs = @nodes.grep(Prism::DefNode).group_by(&:name)
      # [メソッドの名前, m そのものか、そこからレシーバなしで直接呼ぶものか]。遠くの例外は、起きる値を調べてから投げるものがほとんどなので数えない
      reach = [[m, true]]
      reach.each do |name, own|
        (defs[name] || []).each do |d|
          descendants(d).each do |x|
            return @loud_texts[m] = true if x.is_a?(Prism::GlobalVariableReadNode) && %i[$stdout $stderr $>].include?(x.name)
            next unless x.is_a?(Prism::CallNode)

            near = name == m && (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode))
            next reach << [x.name, near] if defs.key?(x.name) && !reach.include?([x.name, near])
            return @loud_texts[m] = true if !defs.key?(x.name) && (LOUD.include?(x.name) || own && THROWS.include?(x.name))
          end
        end
      end
      @loud_texts[m] = false
    end

    # 出力する to_s があるとき、`puts x` の x が配列なら対象外で止める文面
    def one_text(x)
      return x unless loud_to_s?

      t = temp
      "(#{t} = (#{x}); #{t}.is_a?(Array) ? #{PREFIX}out_of_model(\"puts of an array with a to_s that writes\") : #{t})"
    end

    # 前の段が足したクラスの def か
    def added?(d) = enclosing(d, Prism::ClassNode)&.name.to_s.include?(PREFIX)

    # クラス c の定義より前に、その名前を読みうるか（CRuby では NameError になるので、クラスを先に作れない）
    def named_before?(c)
      used = @nodes.grep(Prism::ConstantReadNode).find { |x| x.name == c.name }
      used.location.start_offset < c.location.start_offset &&
        @root.statements.body.any? { |s| s.location.end_offset > used.location.start_offset && s.location.start_offset < c.location.start_offset && !quiet?(s) }
    end

    # トップレベルの def
    def top_defs = @top_defs ||= @nodes.grep(Prism::DefNode).select { |x| x.receiver.nil? && enclosing(x, Prism::ClassNode, Prism::ModuleNode).nil? }

    # トップレベルの関数 name が、ブロックの選ぶ呼び出しから（ほかの関数を通してでも）レシーバなしで呼ばれうるか。関数の中の self は、呼んだ所の self と同じ
    def called_from?(name, &from)
      reach = [name]
      loop do
        callers = @nodes.grep(Prism::CallNode).select { |x| (x.receiver.nil? || x.receiver.is_a?(Prism::SelfNode)) && reach.include?(x.name) }
        return true if callers.any?(&from)

        more = top_defs.select { |t| callers.any? { |x| enclosing(x, Prism::DefNode).equal?(t) } }.map(&:name) - reach
        return false if more.empty?

        reach += more
      end
    end

    # 元と同じ数の改行を持たせる。書き換えた式は `)` で終わるので、その前に足せる
    def with_lines(node, new)
      new = new.b
      missing = @src.byteslice(node.location.start_offset, node.location.length).count("\n") - new.count("\n")
      return new if missing.zero?
      return "#{new[0..-2]}#{"\n" * missing})".b if missing.positive? && new.end_with?(")")

      missing.positive? ? "(#{new}#{"\n" * missing})".b : new
    end

    # 改行をなくす。文の終わりの改行は `;` に、ほかの改行とコメントは空白にする
    def one_line(text)
      out = text.b
      Prism.parse(text.dup.force_encoding(@enc)).comments.each { |c| out[c.location.start_offset, c.location.length] = " " * c.location.length }
      text = out.dup.force_encoding(@enc)
      Prism.lex(text).value.reverse_each do |tok, _|
        l = tok.location
        case tok.type
        when :NEWLINE then out[l.start_offset, l.length] = ";" if l.slice.include?("\n")
        when :IGNORED_NEWLINE then out[l.start_offset, l.length] = " "
        end
      end
      # 残った改行は、読み飛ばされた空白か、文字列の中のもの
      raise GiveUp if out.include?("\n") || shape(out.dup.force_encoding(@enc)) != shape(text)

      out
    end

    # ノードの種類と名前の並び（位置を除いた木の形）
    def shape(text)
      r = Prism.parse(text, scopes: [[]])
      raise GiveUp unless r.errors.all? { |e| e.message.match?(/\AInvalid (?:yield|break|next|redo)\z/) || e.type == :argument_no_forwarding_ellipses }

      descendants(r.value).map { |n| [n.class, n.respond_to?(:name) ? n.name : nil, n.respond_to?(:unescaped) ? n.unescaped : nil] }
    end

    # 例外の message の決まり文句（前の段が足した文字列にもある）と、対象外で止まるときの説明。中の method は、メソッドの一覧を見る呼び出しではない
    ADDED_TEXT = /(?:undefined|private|protected|local variable or) method '|(?<=out_of_model\()"[^"\n]*"/n

    # 引数の文字列が、メソッドの名前かプログラムになる呼び出し
    NAME_TAKERS = /eval\z|exec\z|send(?:__)?\z|method\z|_method\z|method_defined\?\z|\Arespond_to\?\z|\A(?:to_enum|enum_for|inject|reduce|to_sym|intern|to_proc|binding|autoload|require|require_relative|load)\z|\A(?:const|instance_variable|class_variable)_/
    # 1つの名前か演算子だけの文字列
    ONE_NAME = /\A[^\s,;()]*\z/n

    # 空白や区切りのある文字列リテラルの中身を、空白にした文面。中の `methods` などは、呼び出しではない
    def without_prose(text)
      return text if SourceRewrite.text_kept? || @nodes.grep(Prism::CallNode).any? { |n| n.name.match?(NAME_TAKERS) && takes_text?(n) }

      @nodes.grep(Prism::StringNode).each do |n|
        next unless n.is_a?(Prism::StringNode) && (!(at = n.content_loc.slice.b).match?(ONE_NAME) || label?(n))

        text[n.content_loc.start_offset, at.bytesize] = at.gsub(/[^\n]/n, " ")
      end
      text
    end

    # 書き換えが作るクラスのオブジェクトを Enumerator にする呼び出し。CRuby の Enumerator の `size` が nil なら、`size` を呼ぶファイルでは印の
    # `{ nil }`（`size` を計算するブロック。CRuby でも `size` は nil のまま）を付ける。`harness/ast.rb` の `generator?` が読む
    # answered は、`each` が `yield` の値を使うか（使う値は回すメソッドで決まり、意味論が動かすときに見分ける）
    # sized は、もとの呼び出しに `size` を計算するブロックがあるか（印がなければ、意味論は `size` を対象外で止める）
    def to_enum(name, answered: false, sized: false) = "to_enum(:#{name}#{", true" if answered})#{" { nil }" if !sized && code.match?(/\bsize\b/n)}"

    # 文面からは決まらない名前を渡しているか。前の段が置いた関数の中のものは、その段が渡すものを調べている
    def takes_text?(n)
      a = n.arguments&.arguments&.first
      return false if a.nil? ? !(%i[to_sym intern to_proc binding].include?(n.name) || n.block.is_a?(Prism::BlockArgumentNode)) : a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) && !n.name.end_with?("eval")

      !generated?(n)
    end

    # 前の段が置いた関数か、代わりのクラスの中か
    def generated?(n)
      enclosing(n, Prism::DefNode)&.name&.start_with?(PREFIX) || enclosing(n, Prism::ClassNode, Prism::ModuleNode)&.name&.match?(/__sr/) || false
    end

    # このファイルのトップレベルのメソッドに渡す文字列（`t("methods") { … }` など）か
    def label?(n)
      call = @parent[n].is_a?(Prism::ArgumentsNode) ? @parent[@parent[n]] : nil
      return false unless call.is_a?(Prism::CallNode) && call.receiver.nil?

      @labelers ||= @nodes.first.is_a?(Prism::ProgramNode) ? @nodes.first.statements.body.grep(Prism::DefNode).to_set(&:name) : Set.new
      @labelers.include?(call.name)
    end

    # コメントと、上の決まり文句と、DispatchPass が書いた private のメソッドの名前の並びと、文章の文字列の中身を、空白にした文面
    def code
      @code ||= @tree.code ||= (@tree.comments || Prism.parse(@src.dup.force_encoding(@enc)).comments).each_with_object(@src.dup) { |c, out| out[c.location.start_offset, c.location.length] = " " * c.location.length }
                     .then { |t| without_prose(t) }
                     .gsub(ADDED_TEXT) { |t| " " * t.size }
                     .gsub(/%w\[Class Module\](?=\.in(?:dex|clude\?)\()/n) { |t| " " * t.size }
                     .gsub(/(?<=def #{PREFIX}public\(n\); )%w\[[^\]]*\]/n) { |t| " " * t.size }
                     .then { |t| t.include?("\"Basic#{PREFIX}new\"") ? t.gsub("\"BasicObject\"", " " * 13) : t }.then { Code.new(_1).freeze }
    end

    def temp = "#{PREFIX}#{@counter.n += 1}"

    # `a.send(:[]=, i, v)`・`a.[]=(*[i, v])` の添字 i を、`a[i] = v` に直すときの文面。凍結した配列への範囲の外の負の添字は、
    # `a[i] = v` では IndexError、`send` や、継承したクラスの値では FrozenError になる
    def sent_index(i)
      return i if i.match?(/\A(?:\d+|(["'])[^"'#\\]*\1|:\w+)\z/n) || !code.match?(/\bfreeze\b|\bmake_shareable\b/n)

      t = temp
      "(#{t} = (".b + i + "); Integer === #{t} && #{t} < 0 ? #{PREFIX}out_of_model(\"Array#[]= of a negative index that may be on a frozen Array\") : #{t})".b
    end

    # NoMethodError・NameError の文面での、値 r の呼び方（文字列の中に書く）。最後の `#{""}` は、main かもしれない値の目印で、
    # MainSelfPass が main のときの "main" を足す
    def described(r) = "\#{#{r}.is_a?(NilClass) ? \"nil\" : #{r}.is_a?(TrueClass) ? \"true\" : #{r}.is_a?(FalseClass) ? \"false\" : %w[Class Module].index(#{r}.class.to_s) ? \"\#{#{r}.class.to_s == \"Class\" ? \"class\" : \"module\"} \#{#{r}}\" : \"an instance of \#{#{r}.class}\#{\"\"}\"}"

    # def・attr_*・define_method・alias・Struct.new などで、このファイルがメソッドにした（かもしれない）名前
    def method_names
      @method_names ||= Names.new(@nodes.flat_map do |n|
        case n
        when Prism::DefNode then [n.name]
        when Prism::CallNode then n.receiver.nil? && %i[attr_reader attr_accessor define_method alias_method def_delegator def_delegators].include?(n.name) || %i[new define].include?(n.name) ? (n.arguments&.arguments || []).select { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) && n.receiver.nil? && a.unescaped.valid_encoding? }.map { _1.unescaped.to_sym } : []
        when Prism::AliasMethodNode then n.new_name.is_a?(Prism::SymbolNode) ? [n.new_name.unescaped.to_sym] : []
        else []
        end
      end.uniq)
    end

    # ブロックなしで呼ぶと、値を2つずつ渡す Enumerator になるもの
    PAIRED = %i[each_with_index each_with_object each_pair with_index with_object].freeze

    def paired_enumerator?(n) = n.is_a?(Prism::CallNode) && n.block.nil? && PAIRED.include?(n.name)

    # sources に当たる言葉があるファイルで、1回に2つ以上の値を渡しうるか。引数が1つのブロックで受けると、2つ目からが消える
    def several_values?(sources)
      return false unless code.match?(sources)
      return true if (PAIRED - method_names).intersect?(@nodes.grep(Prism::SymbolNode).map { _1.unescaped.to_sym })

      @nodes.any? do |n|
        as = (n.arguments&.arguments || [] if n.is_a?(Prism::YieldNode) || (n.is_a?(Prism::CallNode) && %i[yield call].include?(n.name)))
        as && (as.size > 1 || as.any?(Prism::SplatNode))
      end
    end

    # names のどれかを、`undef is_a?`・`undef_method :is_a?` などで取り消しうるか。名前がわからなければ、どれでもありうる
    def undone?(names)
      undoes = %i[undef_method remove_method]
      @nodes.of(Prism::UndefNode, Prism::CallNode).any? do |n|
        as = n.is_a?(Prism::UndefNode) ? n.names : n.arguments&.arguments || []
        # `send(:undef_method, :is_a?)`
        as = as.drop(1) if (sent = %i[send __send__ public_send].include?(n.is_a?(Prism::CallNode) && n.name) && as[0].is_a?(Prism::SymbolNode) && undoes.include?(as[0].unescaped.b.to_sym))
        next false unless n.is_a?(Prism::UndefNode) || sent || undoes.include?(n.name)

        as.any? { |a| !(a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) || names.include?(a.unescaped.b.to_sym) }
      end
    end

    # 値の分類と、例外の文に出るクラスの名前に使うメソッド。定義し直してあると、書き換えた後だけそれを呼ぶ
    CLASSIFIERS = %i[class is_a? nil?].freeze
    CLASS_TEXTS = %i[name to_s].freeze
    DEFINERS = %i[define_method define_singleton_method alias_method attr attr_reader attr_accessor send __send__ public_send].freeze

    def defines_any?(names) = method_names.intersect?(names)

    # 値の分類や、例外の文に出るクラスの名前を、このファイルの定義が変えるか。名前が決まらない定義があれば true
    def own_classifiers?
      return @own_classifiers unless @own_classifiers.nil?

      names = [*CLASSIFIERS, :method_missing, :respond_to_missing?]
      @own_classifiers = defines_any?(names) || defines_on_object?([*names, *CLASS_TEXTS]) ||
                         @nodes.of(Prism::SingletonClassNode, Prism::ModuleNode, Prism::ClassNode).any? { |n| class_value_body?(n) && descendants(n).any? { _1.is_a?(Prism::DefNode) && CLASS_TEXTS.include?(_1.name) } }
    end

    # 中の def が、クラスの値のメソッドになりうるか（`class << C`・`class Class`・`class Module` と、`C.extend(M)` の M）
    def class_value_body?(n)
      n.is_a?(Prism::SingletonClassNode) || n.is_a?(Prism::ModuleNode) || n.is_a?(Prism::ClassNode) && %i[Class Module].include?(n.name)
    end

    # 受け手つきの def と、`o.define_singleton_method(:f)` など
    def defines_on_object?(names)
      @nodes.of(Prism::DefNode, Prism::CallNode).any? do |n|
        case n
        when Prism::DefNode then n.receiver && names.include?(n.name)
        when Prism::CallNode
          next false unless DEFINERS.include?(n.name) && (as = n.arguments&.arguments)

          texts = as.map { |a| a.unescaped.b.to_sym if a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) }
          next true if texts.compact.intersect?(names)

          definer = n.name
          definer = texts.shift if %i[send __send__ public_send].include?(definer) # `send(:define_method, …)`
          definer.nil? ? false : definer.start_with?("attr") ? texts.include?(nil) : DEFINERS.include?(definer) && texts[0].nil?
        end
      end
    end

    # 評価しても何も起きず、いつ評価しても同じ値のもの
    # constant? のうち、self を含まないもの。self は、クラスの値になりうる
    def fixed_value?(n) = constant?(n) && descendants(n).none?(Prism::SelfNode)

    # `s[k]`・`k === s` が置く `$~` を、このファイルが読むかもしれないか。`$~` はメソッドの呼び出しごとにあるので、
    # 補いの関数の中で動かすと、呼んだ側から見えない。真なら、その場に展開する
    def sets_last_match?(k)
      @reads_match = [code.match?(/\$[~&`'+1-9]|\$LAST_MATCH_INFO|\blast_match\b/n)] if @reads_match.nil?
      @reads_match[0] && !(constant?(k) || k.is_a?(Prism::InterpolatedStringNode) || k.is_a?(Prism::RangeNode))
    end

    # 正規表現かもしれない k を渡す呼び出し n が置く `$~` を、同じメソッドの中で読むか。補いの関数の中で動かすと、読む側から見えない
    def last_match_beside?(n, k)
      return false unless sets_last_match?(k) && (@match_values ||= RegexpValues.new(@root)).maybe?(k)

      home = enclosing(n, Prism::DefNode)
      @nodes.any? { |x| last_match_read?(x) && enclosing(x, Prism::DefNode).equal?(home) }
    end

    def last_match_read?(x)
      x.is_a?(Prism::NumberedReferenceReadNode) || x.is_a?(Prism::BackReferenceReadNode) || (x.is_a?(Prism::GlobalVariableReadNode) && %i[$~ $LAST_MATCH_INFO].include?(x.name)) ||
        (x.is_a?(Prism::CallNode) && x.name == :last_match)
    end

    def constant?(n)
      case n
      when Prism::IntegerNode, Prism::FloatNode, Prism::SymbolNode, Prism::StringNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::SelfNode
        !heredoc?(n)
      when Prism::ArrayNode then n.elements.all? { constant?(_1) }
      when Prism::HashNode then n.elements.all? { |e| e.is_a?(Prism::AssocNode) && constant?(e.key) && constant?(e.value) }
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1 && constant?(n.body.body[0])
      else false
      end
    end

    # 呼び出しに渡すブロック b（なければ nil）を用意するだけで、何も動かず、例外にもならないか
    def quiet_block?(b)
      return true unless b.is_a?(Prism::BlockArgumentNode)

      e = b.expression
      e.nil? || e.is_a?(Prism::NilNode) || e.is_a?(Prism::SymbolNode) || e.is_a?(Prism::LambdaNode) || own_block?(b)
    end

    # メソッドが受け取った `&b` をそのまま渡す（Proc か nil）。ブロックの中の同じ名前の変数は別のもの
    def own_block?(n)
      d = enclosing(n, Prism::DefNode)
      up, depth = @parent[n], 0
      until up.nil? || up.equal?(d)
        depth += 1 if up.is_a?(Prism::BlockNode) || up.is_a?(Prism::LambdaNode)
        up = @parent[up]
      end
      name = d&.parameters&.block&.name
      n.expression.is_a?(Prism::LocalVariableReadNode) && n.expression.depth == depth && name == n.expression.name && descendants(d).none? { |w| w.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) && w.name == name }
    end

    # 配列に並べた文字列 xs が、このファイルで書き換わることがないか
    def still_strings?(xs)
      xs.none?(Prism::StringNode) || !code.match?(/(?<!class )<<|\b(?:replace|insert|prepend|clear|concat|force_encoding|setbyte|append_as_bytes)\b|\w!(?!=)|\]\s*=(?![=~])/n)
    end

    # 読むだけのもの。まわりに読むだけのものしかなければ、順番を入れ替えてよい
    def read_only?(n)
      constant?(n) || n.is_a?(Prism::LocalVariableReadNode) || n.is_a?(Prism::InstanceVariableReadNode) || n.is_a?(Prism::ItLocalVariableReadNode)
    end

    # 変数 x の値が、クラス k そのものか。`equal?` を書くとオブジェクトの置き方が変わるので、自作の `==` があるときだけ使う
    def same_class(x, k) = @nodes.grep(Prism::DefNode).any? { |d| d.name == :== } ? "#{k}.equal?(#{x})" : "#{x} == #{k}"

    def heredoc?(n) = n.respond_to?(:opening_loc) && n.opening_loc&.slice&.start_with?("<<")

    # `[x, y].min` と直接書いたときだけ、CRuby は `<=>` を逆の順に呼ぶ（harness/ast.rb の lit_min_max?）。自作の `<=>` があるか
    def literal_order?(n, name)
      list = n.receiver
      list = list.body.body[0] while list.is_a?(Prism::ParenthesesNode) && list.body.is_a?(Prism::StatementsNode) && list.body.body.size == 1
      %w[min max].include?(name) && list.is_a?(Prism::ArrayNode) && @nodes.grep(Prism::DefNode).any? { |d| d.name == :<=> }
    end

    # 名前で呼ぶ形を直接の形にするときの受け手。`[x, y].send(:min)` は、変数に入れた配列と同じ順に比べる
    def named_receiver(n, name) = literal_order?(n, name) ? "[*#{text(n.receiver).force_encoding("UTF-8")}]" : text(n.receiver)

    def descendants(n) = @tree.below[n] ||= list_descendants(n).freeze

    def list_descendants(n)
      out = [n]
      i = 0
      while i < out.size
        out.concat(out[i].compact_child_nodes)
        i += 1
      end
      out
    end

    def splat_hash?(elements)
      !repeated_keys?(elements) && elements.all? do |e|
        next false if heredocs_in?(e)
        next !e.value.nil? if e.is_a?(Prism::AssocSplatNode)

        true
      end
    end

    # 同じ書いたキーが2回ある（CRuby は組を先に1つにまとめるので、順番が変わる。`**h` もあれば、左から順に Hash に入れるのと同じ）
    def repeated_keys?(elements)
      return false if elements.any?(Prism::AssocSplatNode)

      keys = elements.grep(Prism::AssocNode).map { _1.key.is_a?(Prism::SymbolNode) ? _1.key.unescaped : _1.key.slice }
      keys.uniq.size != keys.size
    end

    # `**h` の h。nil は空の Hash と同じなので、2回読んでも同じものだけ
    def splat_value?(v) = v.is_a?(Prism::HashNode) || read_only?(v) || env_copy?(v)

    # EnvPass が、Hash に変換される ENV の代わりに書いたもの
    def env_copy?(v)
      return false unless v.is_a?(Prism::CallNode)

      (v.name == :to_h && v.receiver.is_a?(Prism::ConstantReadNode) && v.receiver.name == :ENV__sr) || (v.name == :"#{PREFIX}env_hash" && read_only?(v.arguments.arguments[0]))
    end

    # 呼び出しに書いたキーワードに、同じ Symbol のキーが2つあるか。前の組は渡らないので、組を順に入れた Hash とは並びが違う
    def repeated_symbols?(kh)
      kh.is_a?(Prism::KeywordHashNode) && @parent[kh].is_a?(Prism::ArgumentsNode) && kh.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) } &&
        kh.elements.map { _1.key.unescaped }.then { |ks| ks.uniq.size < ks.size }
    end

    def hash_text(elements)
      # PlainFormPass が直せなかったもの
      raise GiveUp if repeated_symbols?(@parent[elements[0]])

      parts = elements.chunk_while { |a, b| a.is_a?(Prism::AssocNode) && b.is_a?(Prism::AssocNode) }.to_a
      out = +(parts[0][0].is_a?(Prism::AssocNode) ? "{#{pairs_text(parts.shift)}}" : "{}")
      parts.each do |ps|
        next out << ".merge({#{pairs_text(ps)}})" if ps[0].is_a?(Prism::AssocNode)

        v = ps[0].value
        t = v.nil? ? "#{PREFIX}kwrest" : text(v)
        next out << ".merge(#{t})" if v.nil? || v.is_a?(Prism::HashNode)
        next out << ".merge(#{t}.nil? ? {} : #{t})" if splat_value?(v)

        x = temp
        out << ".merge((#{x} = #{t}).nil? ? {} : #{x})"
      end
      "(#{out})"
    end

    def pairs_text(assocs) = assocs.map { pair_text(_1) }.join(", ")

    def pair_text(a)
      return "#{text(a.key)} #{value_text(a)}" if a.key.is_a?(Prism::SymbolNode) && a.operator_loc.nil?
      return "#{text(a.key)} #{value_text(a)}" if a.operator_loc.nil?

      "#{text(a.key)} => #{value_text(a)}"
    end

    # `k:` だけの組の値は、変数 k か引数のない呼び出し k
    def value_text(assoc)
      v = assoc.value
      return text(v) unless v.is_a?(Prism::ImplicitNode)

      v.value.is_a?(Prism::CallNode) ? "#{assoc.key.unescaped}()" : assoc.key.unescaped
    end

    # ブロックの値を使わない、組み込みの繰り返し
    VALUE_IGNORED = %i[each each_with_index each_pair each_key each_value each_char each_entry each_slice each_cons each_index times upto downto step reverse_each loop].to_h { [_1, true] }.freeze

    # each の中の `yield` の値を、each が使うか。to_a などの Enumerator では、この値は nil になるが、間に別の each を挟むと違う値になる
    def each_reads_yield?
      @nodes.of(Prism::YieldNode, Prism::CallNode).any? do |n|
        next false unless n.is_a?(Prism::YieldNode) || n.is_a?(Prism::CallNode) && %i[call yield].include?(n.name) && n.receiver.is_a?(Prism::LocalVariableReadNode)

        enclosing(n, Prism::DefNode)&.name == :each && value_used?(n, in_each: true)
      end
    end

    # n の値が使われうるか
    def value_used?(n, in_each: false)
      up = @parent[n]
      case up
      when nil, Prism::ProgramNode then false
      when Prism::StatementsNode then !up.body.last.equal?(n) || @parent[up].is_a?(Prism::EnsureNode) ? false : value_used?(up, in_each:)
      when Prism::IfNode, Prism::UnlessNode then up.predicate.equal?(n) || value_used?(up, in_each:)
      when Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::ElseNode, Prism::BeginNode, Prism::RescueNode, Prism::ParenthesesNode then value_used?(up, in_each:)
      when Prism::WhileNode, Prism::UntilNode then up.predicate.equal?(n)
      when Prism::DefNode then up.name != :initialize && !(in_each && up.name == :each)
      when Prism::BlockNode then !(in_each && VALUE_IGNORED[@parent[up].name])
      else true
      end
    end

    def enclosing(n, *kinds)
      n = @parent[n]
      if kinds.size == 1
        kind = kinds[0]
        n = @parent[n] until n.nil? || kind === n
      else
        n = @parent[n] until n.nil? || kinds.any? { _1 === n }
      end
      n
    end

    # d をメソッドに持つクラスのノード。クラスの本体（`class << self` の中を含む）に直接書いたものだけ
    def owner_class(d)
      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode, Prism::SingletonClassNode)
      c = enclosing(c, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode) if c.is_a?(Prism::SingletonClassNode) && c.expression.is_a?(Prism::SelfNode)
      c.is_a?(Prism::ClassNode) ? c : nil
    end

    # 組み込みのクラスか、そこに入りうるところ（トップレベルやモジュール）に、names のどれかを定義しているか。書き換えが足す文は、それを呼んでしまう
    def core_defs?(names)
      @nodes.grep(Prism::DefNode).any? do |d|
        next false unless names.include?(d.name)

        c = owner_class(d)
        # トップレベルの def は Object の private のメソッドで、配列などが持つものは隠さない
        next %i[nil? is_a? proc lambda catch throw raise].include?(d.name) if c.nil? && d.receiver.nil? && @parent[@parent[d]].is_a?(Prism::ProgramNode)
        next code.match?(/\brefine\b|\w\.(?:prepend|include)\b|\bclass (?:#{CORE_NAMES.join("|")})\b/n) if c.nil? && enclosing(d, Prism::ModuleNode)

        c.nil? || (CORE_NAMES.include?(c.name) && !stand_in?(c)) || (c.superclass.respond_to?(:name) && CORE_NAMES.include?(c.superclass.name))
      end
    end

    # `&b` の変数 name に、ブロックが入っているか。`nil?` を定義し直したファイルでは、それを呼ばない
    def block_set_text(name) = method_names.include?(:nil?) ? "(#{name} ? true : false)" : "(!#{name}.nil?)"

    # クラス自身の `name` が、文字列を作るほかに何かをしうるか。NoMethodError の文面に入る名前は、CRuby では message を読むときに尋ねる
    def busy_class_name?
      @nodes.of(Prism::DefNode).any? { |d| d.name == :name && (singleton_def?(d) || code.match?(/\bextend\b/n)) && descendants(d).any? { |x| x.is_a?(Prism::CallNode) || x.is_a?(Prism::YieldNode) || x.class.name.match?(/Write|Super/) } }
    end

    def singleton_def?(d) = d.receiver.is_a?(Prism::SelfNode) || enclosing(d, Prism::ClassNode, Prism::SingletonClassNode).is_a?(Prism::SingletonClassNode)

    # このファイルが、値を持つ組み込みのクラスを開き直すか継承しているか。組み込みの値も、インスタンス変数を持ちうる
    def extended_core?
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? do |c|
        (CORE_NAMES - %i[Object]).include?(c.name) || (c.is_a?(Prism::ClassNode) && c.superclass.is_a?(Prism::ConstantReadNode) && (CORE_NAMES - CORE_ERRORS - %i[Object]).include?(c.superclass.name))
      end
    end

    IVAR_WRITE = /::InstanceVariable\w*(?:Write|Target)Node\z/

    # 組み込みの値に、インスタンス変数を入れうるか。`s.instance_eval { @x = 1 }`・`def s.put = @x = 1`・`s.extend(M)` の M の代入
    def ivars_on_values?
      return @ivars_on_values unless @ivars_on_values.nil?

      extends = @nodes.of(Prism::CallNode).any? { |n| n.name == :extend && n.receiver && ![Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::SelfNode].include?(n.receiver.class) }
      evals = code.match?(/\binstance_(?:eval|exec)\b|\bdefine_singleton_method\b/n)
      @ivars_on_values = @nodes.any? do |n|
        next false unless n.class.name.match?(IVAR_WRITE) || n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[attr attr_writer attr_accessor].include?(n.name)

        d = enclosing(n, Prism::DefNode)
        s = enclosing(n, Prism::SingletonClassNode)
        evals && enclosing(n, Prism::BlockNode, Prism::LambdaNode) || extends && enclosing(n, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::ModuleNode) ||
          !d.nil? && !d.receiver.nil? && !class_receiver?(d.receiver) || !s.nil? && !class_receiver?(s.expression)
      end
    end

    def class_receiver?(r) = r.is_a?(Prism::SelfNode) || r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode)

    # 同じ名前の定数に、2つ以上の値を入れうるか
    def renewed_constants?
      made = @nodes.select { |n| n.class.name.match?(/::Constant(?:Path)?\w*(?:Write|Target)Node\z/) }
      return true if code.match?(/\b(?:remove_const|const_set)\b/n) || made.any? { |n| !n.is_a?(Prism::ConstantWriteNode) }

      names = made.map(&:name)
      names.uniq.size != names.size || names.intersect?(@nodes.of(Prism::ClassNode, Prism::ModuleNode).map(&:name))
    end

    # `Class.new(C)` で、名前のない下のクラスを作りうるか（括弧がなくても、`Class.send(:new, C)` でも）
    def subclass_made?
      @nodes.of(Prism::CallNode).any? { |n| (n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode)) && n.receiver.name == :Class && (n.name == :new ? !n.arguments.nil? : %i[send __send__ public_send method].include?(n.name)) }
    end

    # 足す関数の中で、値 x がファイルのクラス（かモジュール）name かを調べる式。name を定義する前に関数が動きうるなら、定数を読まずに名前で比べる
    def class_value_test(x, name, a_module, renamed: false)
      first = @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).find { |c| c.name.to_s == name.to_s }
      return a_module ? "#{x}.class == Module && #{x} == #{name}" : "#{name} == #{x}" if first.nil? || !code_before?(first)
      raise GiveUp unless @parent[@parent[first]].is_a?(Prism::ProgramNode)
      # 自分の to_s を持つクラスは、名前と違う文面になる。renamed は、その定義を改名した後のとき
      raise GiveUp if !renamed && @nodes.grep(Prism::DefNode).any? { |d| d.name == :to_s && singleton_def?(d) }

      "#{x}.class == #{a_module ? "Module" : "Class"} && #{x}.to_s == #{name.to_s.inspect}"
    end

    # トップレベルの文 s より前に、動くコードがあるか
    def code_before?(s)
      top = s
      top = @parent[top] until @parent[@parent[top]].is_a?(Prism::ProgramNode)
      @root.statements.body.take_while { |t| !t.equal?(top) }.any? { |t| ![Prism::DefNode, Prism::AliasMethodNode].any? { |k| t.is_a?(k) } && [t, *descendants(t)].any? { |x| x.is_a?(Prism::CallNode) || x.is_a?(Prism::EmbeddedStatementsNode) } } ||
        (top.equal?(s) ? false : descendants(top).any? { |x| x.is_a?(Prism::CallNode) && x.location.start_offset < s.location.start_offset })
    end

    # ファイルの中で継承されているクラスか（されていれば、self のクラスは決まらない）
    def inherited?(name) = @nodes.grep(Prism::ClassNode).any? { |k| k.superclass.respond_to?(:name) && k.superclass.name == name }

    # 引数の並びを list にし、本体の前に文 pre を置いた def
    def rebuilt_def(d, list, pre)
      p = d.parameters
      head_end = (d.lparen_loc || p.location).start_offset
      after = (d.rparen_loc || p.location).end_offset
      # 引数の中の改行のうち、本体の前に置く文が持っていくもののほかを残す
      gap = "\n" * [@src.byteslice(head_end, after - head_end).count("\n") - pre.sum { _1.count("\n") }, 0].max
      head = @src.byteslice(d.location.start_offset, head_end - d.location.start_offset).rstrip + "(#{list.join(", ")}#{gap})".b
      tail = render(after, d.location.end_offset, [d.body].compact)
      return head + tail if pre.empty?
      # 本体の rescue と ensure は、引数を読む間の例外には効かない
      return head + "; #{pre.join("; ")}; begin; ".b + tail + "; end".b if d.body.is_a?(Prism::BeginNode) && d.body.begin_keyword_loc.nil?
      return head + "; #{pre.join("; ")}; ".b + tail unless d.equal_loc

      body = render(d.body.location.start_offset, d.location.end_offset, [d.body])
      head + " = (#{pre.join("; ")}; ".b + body + ")".b
    end

    # d の引数を、そのまま次に渡す文面。書けなければ nil
    # キーワードは、`**o` の中身が先に並ぶ（受け取る側が Hash で受け取ると順が見える）
    def passed_on(d)
      p = d.parameters or return []
      return nil unless (p.requireds + p.posts).all?(Prism::RequiredParameterNode)
      return nil unless (p.rest.nil? || (p.rest.is_a?(Prism::RestParameterNode) && p.rest.name)) && (p.keyword_rest.nil? || (p.keyword_rest.is_a?(Prism::KeywordRestParameterNode) && p.keyword_rest.name))

      [*(p.requireds + p.optionals).map { _1.name.to_s }, *("*#{p.rest.name}" if p.rest), *p.posts.map { _1.name.to_s }, *("**#{p.keyword_rest.name}" if p.keyword_rest), *p.keywords.map { "#{_1.name}: #{_1.name}" }]
    end

    def heredocs_in?(n)
      @heredocs = @src.include?("<<") if @heredocs.nil?
      @heredocs && descendants(n).any? { heredoc?(_1) }
    end

    def in_heredoc?(n)
      n = @parent[n] until n.nil? || heredoc?(n)
      !n.nil?
    end

    # クラス・モジュールの本体かトップレベルに直接書いた def か（`private def f` も。if の中などの def は、ないことがある）
    def unconditional?(d)
      par = @parent[@parent[d]]
      par = @parent[@parent[par]] if par.is_a?(Prism::CallNode) && par.receiver.nil?
      par = @parent[par] if par.is_a?(Prism::StatementsNode)
      [Prism::ProgramNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode].any? { par.is_a?(_1) }
    end

    # 書き換えた後の文面が呼ぶメソッド
    HELPERS = %i[Array raise [] size take drop concat empty? nil? is_a? each any? + - < > == call].freeze

    def name_literal?(a) = a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)

    # 書き換えが置いた、組み込みのクラス（File など）の代わりか
    def stand_in?(n) = (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.body.is_a?(Prism::StatementsNode) && n.body.body.first.then { |d| d.is_a?(Prism::DefNode) && d.name == :"#{PREFIX}library" }

    # 書き換えた後の文面が呼ぶ Array・Integer などのメソッドを、このファイルが定義し直しているか。BasicObject の中では Array() を
    # 呼べない（中身のないクラスなら、呼ぶ所もない）
    def helpers_redefined?
      @nodes.of(Prism::ClassNode, Prism::DefNode).any? do |n|
        next !n.body.nil? && n.superclass.respond_to?(:name) && n.superclass.name == :BasicObject if n.is_a?(Prism::ClassNode)
        next false unless n.is_a?(Prism::DefNode) && HELPERS.include?(n.name)
        next true if %i[Array raise nil? is_a?].include?(n.name)
        # いちばん外側の `def take` は Object の private のメソッドで、Array などの take を隠さない
        next false if n.receiver.nil? && @parent[@parent[n]].is_a?(Prism::ProgramNode)

        c = owner_class(n)
        next false if c.nil? && class_block?(@parent[@parent[n]])

        if c.nil? then !n.receiver.is_a?(Prism::SelfNode) && (enclosing(n, Prism::ModuleNode).nil? || code.match?(/\brefine\b|\w\.(?:prepend|include)\b|\bclass (?:#{CORE_NAMES.join("|")})\b/n))
        else (CORE_NAMES.include?(c.name) && !stand_in?(c)) || (c.superclass.respond_to?(:name) && %i[Array Hash].include?(c.superclass.name))
        end
      end
    end

    # 足す文面は、後の段が呼び出しと取り違えないように名前を逆さに書き、`reverse` で戻す。その String#reverse を、このファイルが
    # 定義し直しているか（どこに定義したかが決まらないものも含む）
    def reverse_redefined?
      @nodes.of(Prism::DefNode, Prism::AliasMethodNode, Prism::UndefNode, Prism::CallNode).any? do |n|
        named = case n
                when Prism::DefNode then n.name == :reverse
                when Prism::AliasMethodNode then n.new_name.slice.delete_prefix(":") == "reverse"
                when Prism::UndefNode then n.names.any? { _1.slice.delete_prefix(":") == "reverse" }
                when Prism::CallNode
                  a = n.arguments&.arguments&.first
                  %i[define_method alias_method undef_method remove_method].include?(n.name) && name_literal?(a) && a.unescaped == "reverse"
                end
        next false if !named || (n.is_a?(Prism::DefNode) && n.receiver.nil? && @parent[@parent[n]].is_a?(Prism::ProgramNode))

        c = owner_class(n)
        c.nil? || c.name == :String
      end
    end

    # `Class.new(C) do … end` のブロックか。C は、組み込みのクラスでないか、書かない
    def class_block?(b)
      c = @parent[b]
      return false unless b.is_a?(Prism::BlockNode) && c.is_a?(Prism::CallNode) && c.name == :new && c.receiver.is_a?(Prism::ConstantReadNode) && c.receiver.name == :Class

      up = c.arguments&.arguments&.first
      up.nil? || (up.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(up.name))
    end

    # `*x` の x.to_a が組み込みのものだと言えないか
    def own_to_a?
      @src.match?(/\b(?:to_a|to_ary|method_missing|respond_to_missing\?|respond_to\?)(?!\w)/n) && @nodes.grep(Prism::DefNode).any? { |n|
        %i[to_a to_ary method_missing respond_to_missing? respond_to?].include?(n.name) &&
          !(n.name == :to_a && range_stand_in?(enclosing(n, Prism::ClassNode)))
      }
    end

    # Array(x) が to_a の前に見るもの
    ASKED_FIRST = %i[to_ary method_missing respond_to_missing? respond_to?].freeze

    # `*x` を Array(x) に書き換えられないか。ふつうのクラスの to_a は、意味論の Array(x) が `*x` と同じに呼ぶ（nil なら [x]、配列でなければ
    # TypeError）。to_ary は Array(x) だけが見る。組み込みのクラスとその子の to_a は、後の段が関数にするので呼ばれない
    def splat_differs?
      return false unless own_to_a? || code.match?(/\bto_a\b/n)

      @nodes.of(Prism::DefNode, Prism::AliasMethodNode, Prism::CallNode).any? do |n|
        case n
        when Prism::DefNode
          next true if ASKED_FIRST.include?(n.name)
          next false unless n.name == :to_a && !range_stand_in?(enclosing(n, Prism::ClassNode))

          !n.receiver.nil? || core_owner?(n)
        when Prism::AliasMethodNode
          made = n.new_name.slice.delete_prefix(":")
          ASKED_FIRST.include?(made.to_sym) || (made == "to_a" && core_owner?(n))
        when Prism::CallNode
          as = n.arguments&.arguments || []
          next false unless %i[attr_reader attr_accessor alias_method define_method].include?(n.name)

          made = as.select { |a| a.respond_to?(:unescaped) }.map(&:unescaped)
          next true if ASKED_FIRST.any? { |m| made.include?(m.to_s) }
          next false unless made.include?("to_a")

          core_owner?(n) || n.name == :define_method || (n.name == :alias_method && !as[1].respond_to?(:unescaped))
        end
      end
    end

    # 引数 a を読んでも、ほかの引数の値が変わらないか。`*x` は自作の to_a を動かすことがある
    def still_argument?(a) = a.is_a?(Prism::SplatNode) ? read_only?(a.expression) && !runs_to_a? : read_only?(a)

    def runs_to_a?
      return @runs_to_a unless @runs_to_a.nil?

      @runs_to_a = code.match?(/\bto_a\b/n) && @nodes.of(Prism::DefNode, Prism::AliasMethodNode, Prism::CallNode).any? do |n|
        case n
        when Prism::DefNode then n.name == :to_a && !range_stand_in?(enclosing(n, Prism::ClassNode))
        when Prism::AliasMethodNode then n.new_name.slice.delete_prefix(":") == "to_a"
        when Prism::CallNode then %i[attr_reader attr_accessor alias_method].include?(n.name) && (n.arguments&.arguments || []).any? { |a| a.respond_to?(:unescaped) && a.unescaped == "to_a" }
        end
      end
    end

    # CoreBasePass と RangeValuePass が置いた Range の代わりのクラスか。`*r` のほうを `*__sr_splat_range(r)`・`*__sr_range_list(r)` に直してある
    def range_stand_in?(c) = [:"Range#{PREFIX}base", :"Range#{PREFIX}v"].include?(c&.name)

    # n が、このファイルのふつうのクラスの本体の外にあるか
    def core_owner?(n)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode)
      seen = []
      while c.is_a?(Prism::ClassNode)
        return true if CORE_NAMES.include?(c.name) || seen.include?(c.name)

        seen << c.name
        up = @nodes.grep(Prism::ClassNode).find { |x| x.name == c.name && x.superclass }&.superclass
        return false if up.nil?
        return true unless up.is_a?(Prism::ConstantReadNode)

        c = @nodes.grep(Prism::ClassNode).find { |x| x.name == up.name }
      end
      true
    end

    # `*x` の前に2つ以上の引数があるか、前にも後ろにも引数がある呼び出しで数が合わないとき、CRuby 4.0.4 は ArgumentError の「given」に
    # 多すぎる数を書くことがある（`f(1, 2, 3, *[4, 5])` で given 7。Spinel は 5）。数が合わなければ、意味論の対象外にする
    def miscounted?(call)
      as = call.arguments&.arguments || []
      i = as.index { _1.is_a?(Prism::SplatNode) }
      !i.nil? && (i >= 2 || (i == 1 && as.size > 2))
    end

    def overfull?(call) = call.is_a?(Prism::CallNode) && SourceRewrite.overfull?(call, @capacities ||= SourceRewrite.capacities(@nodes))

    def overfull_text = "#{PREFIX}out_of_model(\"a call with *x and too many arguments\")"

    # キーワード引数もある `f(*xs, xs.pop, k: 1)` では、CRuby 4.0.4 は xs を写さずに後ろの引数を読む。後ろの引数が xs を変えると結果が変わる
    def uncopied?(call)
      as = call.arguments.arguments
      i = as.index { _1.is_a?(Prism::SplatNode) }
      !i.nil? && as.drop(i + 1).any? { |a| !read_only?(a.is_a?(Prism::SplatNode) ? a.expression : a) && !a.is_a?(Prism::KeywordHashNode) }
    end

    # `*x` を持つ並びの配列。`*x` は x.to_a（nil は空、to_a のない値はそれ1つ）で、組み込みのクラスの値では Array(x) と同じ。
    # Array(x) は x そのものなので、後ろの要素を読む間に x が変わりうるときは写しておく
    def splat_array_text(elements)
      parts = elements.chunk_while { |a, b| !a.is_a?(Prism::SplatNode) && !b.is_a?(Prism::SplatNode) }.to_a
      texts = parts.each_with_index.map do |es, i|
        next "[#{es.map { |e| text(e) }.join(", ")}]" unless es[0].is_a?(Prism::SplatNode)

        still = i.positive? || parts.drop(1).flatten.all? { |e| still_argument?(e) }
        still && (i.positive? || parts.size > 1) ? "Array(#{text(es[0].expression)})" : "[] + Array(#{text(es[0].expression)})"
      end
      "(#{texts.join(" + ")})"
    end
  end

  # 名前のない `&`・`*` と `...` に名前をつけ、`_1` などを使うブロックに引数を書く
  class ParameterPass < Pass
    private

    def plan
      shown = @nodes.grep(Prism::CallNode).any? { |n| %i[parameters binding local_variables].include?(n.name) }
      return if shown

      keywords = @nodes.of(Prism::KeywordHashNode, Prism::KeywordRestParameterNode, Prism::OptionalKeywordParameterNode, Prism::RequiredKeywordParameterNode).any? { |n| n.is_a?(Prism::KeywordHashNode) || n.is_a?(Prism::KeywordRestParameterNode) || n.is_a?(Prism::OptionalKeywordParameterNode) || n.is_a?(Prism::RequiredKeywordParameterNode) }
      @nodes.each do |n|
        case n
        when Prism::BlockParameterNode then @edits[n] = -> { "&#{PREFIX}blk" } if n.name.nil? && in_def?(n)
        when Prism::BlockArgumentNode then @edits[n] = -> { "&#{PREFIX}blk" } if n.expression.nil?
        when Prism::RestParameterNode then @edits[n] = -> { "*#{PREFIX}rest" } if n.name.nil? && in_def?(n)
        when Prism::SplatNode then @edits[n] = -> { "*#{PREFIX}rest" } if n.expression.nil? && argument?(n)
        when Prism::ForwardingParameterNode, Prism::ForwardingArgumentsNode
          @edits[n] = -> { "*#{PREFIX}rest, &#{PREFIX}blk" } unless keywords
        when Prism::BlockNode, Prism::LambdaNode
          number(n) if n.parameters.is_a?(Prism::NumberedParametersNode)
          number_it(n) if n.parameters.is_a?(Prism::ItParametersNode)
        end
      end
    end

    def in_def?(n) = @parent[@parent[n]].is_a?(Prism::DefNode)

    def argument?(n) = @parent[n].is_a?(Prism::ArgumentsNode) || @parent[n].is_a?(Prism::ArrayNode)

    # `f(**h, &it)` は、`&` の後ろがふつうの変数のときと、`**h` を読む順が違う
    def block_operand?(b)
      descendants(b.body).any? do |n|
        n.is_a?(Prism::BlockArgumentNode) && (n.expression.is_a?(Prism::ItLocalVariableReadNode) || n.expression.is_a?(Prism::LocalVariableReadNode)) && descendants(@parent[n]).any?(Prism::AssocSplatNode)
      end
    end

    # `it` を使うブロック
    def number_it(b)
      return if block_operand?(b)

      x = temp
      descendants(b.body).grep(Prism::ItLocalVariableReadNode).each { |n| @edits[n] = -> { x } if enclosing(n, Prism::BlockNode, Prism::LambdaNode).equal?(b) }
      @edits[b] = lambda do
        body = render(b.opening_loc.end_offset, b.location.end_offset, [b.body])
        b.is_a?(Prism::LambdaNode) ? "->(#{x}) #{b.opening}#{body}".b : "#{b.opening} |#{x}|".b + body
      end
    end

    def number(b)
      return if block_operand?(b)

      ids = (1..b.parameters.maximum).to_h { [:"_#{_1}", temp] }
      reads = descendants(b.body).select { |x| x.is_a?(Prism::LocalVariableReadNode) && ids.key?(x.name) }
      reads.each { |x| @edits[x] = -> { ids[x.name] } }
      list = ids.values.join(", ")
      @edits[b] = lambda do
        body = render(b.opening_loc.end_offset, b.location.end_offset, [b.body])
        b.is_a?(Prism::LambdaNode) ? "->(#{list}) #{b.opening}#{body}".b : "#{b.opening} |#{list}|".b + body
      end
    end
  end

  # レシーバとブロックだけで決まるメソッドと、演算子の名前を Symbol で渡すメソッド
  class CallPass < Pass
    BINARY = %i[+ - * / % ** & | ^ << >> < <= > >= == != <=>].freeze

    private

    def plan
      defined = Names.new(@nodes.grep(Prism::DefNode).map(&:name) + @nodes.grep(Prism::SymbolNode).map { _1.unescaped.to_sym })
      # Object のメソッドを持たない受け手がありうる
      return if @src.include?("BasicObject")

      # GC を見えるようにする書き方があれば、GC.start は何もしないとは言えない
      gc_user = @src.match?(/ObjectSpace|WeakRef|WeakMap|WeakKeyMap|\bGC\.(?!start\b)/n) || @nodes.of(Prism::ConstantWriteNode, Prism::ModuleNode, Prism::ClassNode).any? { |n| (n.is_a?(Prism::ConstantWriteNode) && n.name == :GC) || ((n.is_a?(Prism::ModuleNode) || n.is_a?(Prism::ClassNode)) && n.name == :GC) }
      @nodes.each do |n|
        next if @edits[n]

        case n
        when Prism::CallNode
          if !gc_user && n.name == :start && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :GC && n.block.nil? && gc_args?(n)
            @edits[n] = -> { "nil" }
          elsif %i[then yield_self tap].include?(n.name) && !defined.include?(n.name) && block_on_self?(n)
            @edits[n] = -> { n.name == :tap ? tap_text(n) : then_text(n) }
          elsif n.name == :itself && n.receiver && !defined.include?(:itself) && n.arguments.nil? && n.block.nil?
            @edits[n] = -> { "(#{text(n.receiver)})" } if !n.safe_navigation? && !heredocs_in?(n)
          elsif n.name == :itself && n.receiver && (ks = own_itself) && n.arguments.nil? && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n)
            t = temp
            @edits[n] = -> { "(#{t} = #{text(n.receiver)}; #{ks.map { |k| "#{t}.is_a?(#{k})" }.join(" || ")} ? #{t}.itself : #{t})" }
          elsif n.name == :new && (c = self_new(n))
            @edits[n.receiver || n] = n.receiver ? -> { c } : -> { "#{c}.#{inner(n)}" }
          elsif n.name == :new && as_array_new?(n)
            @edits[n] = -> { "([])" }
          elsif %i[send __send__ public_send].include?(n.name) && !defined.include?(n.name) && (m = literal_target(n))
            @edits[n] = -> { send_text(n, m) }
          elsif !defined.include?(n.name)
            plan_operator(n)
          end
        end
      end
    end

    # `itself` を自分で定義する、トップレベルのふつうのクラスの名前。ほかの形の定義があれば nil
    def own_itself
      defs = @nodes.grep(Prism::DefNode).select { |d| d.name == :itself }
      ks = defs.map { |d| @parent[@parent[d]] }
      return if @nodes.grep(Prism::SymbolNode).any? { |s| s.unescaped == "itself" } || defs.any?(&:receiver)

      ks.map { _1.name.to_s }.uniq if ks.all? { |c| c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && @parent[@parent[c]].is_a?(Prism::ProgramNode) }
    end

    # `def self.f` の中の `new(…)` と、メソッドの中の `self.class.new(…)` の、クラスの名前
    def self_new(n)
      r = n.receiver
      by_class = r.is_a?(Prism::CallNode) && r.name == :class && r.arguments.nil? && (r.receiver.nil? || r.receiver.is_a?(Prism::SelfNode))
      return nil unless r.nil? || r.is_a?(Prism::SelfNode) || by_class

      d = enclosing(n, Prism::DefNode)
      c = d && owner_class(d)
      return nil if c.nil? || (c.superclass.respond_to?(:name) && %i[Struct Data Class Module].include?(c.superclass.name)) || singleton_def?(d) == by_class || !c.constant_path.is_a?(Prism::ConstantReadNode) || inherited?(c.name)
      return nil if @src.match?(/\b(?:dup|clone|extend|instance_eval|instance_exec|class_eval|singleton_class|private_class_method|Class\.new)\b|def (?:self\.)?(?:new|class)\b/n)

      c.name.to_s if @nodes.grep(Prism::ClassNode).count { |k| k.name == c.name } == 1 && @nodes.grep(Prism::ConstantWriteNode).none? { |k| k.name == c.name }
    end

    def as_array_new?(n)
      n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Array && n.arguments.nil? && n.block.nil? && !@src.include?("prepend") &&
        @nodes.grep(Prism::ClassNode).none? { |c| c.name == :Array }
    end

    # `send(:f, …)`（レシーバなし）は、f がこのファイルの def なら `f(…)`。`x.public_send(:f, …)` は、private なメソッドが
    # このファイルになく、f が Object のメソッドでなければ `x.f(…)`
    def literal_target(n)
      a = n.arguments&.arguments&.first
      return nil unless (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped.match?(/\A[a-z_][A-Za-z0-9_]*[?!]?\z/) && !heredocs_in?(n)
      return nil if n.block.is_a?(Prism::BlockArgumentNode) || @src.match?(/\.args\b/n)

      m = a.unescaped
      if n.receiver.nil?
        return nil if n.name == :public_send
        return m if @nodes.grep(Prism::DefNode).any? { |d| d.name == m.to_sym && d.receiver.nil? } && !KeywordPass::RESERVED.include?(m.to_sym)
      elsif n.name == :public_send && !@src.match?(/\b(?:private|protected|module_function|alias)/n) && !CoreMethods::OBJECT.include?(m) && !KeywordPass::RESERVED.include?(m.to_sym)
        return m unless @nodes.grep(Prism::DefNode).any? { |d| d.name == m.to_sym && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil? }
      end
      nil
    end

    def send_text(n, m)
      args = n.arguments.arguments.drop(1)
      from = args.empty? ? 0 : args[0].location.start_offset
      list = args.empty? ? "" : render(from, n.arguments.location.end_offset, args)
      recv = n.receiver ? "#{named_receiver(n, m)}#{n.call_operator}" : ""
      "#{recv}#{m}(#{list})#{" #{text(n.block)}" if n.block}"
    end

    # NoMethodError#args は、書き換える前の引数を見せる
    def plan_operator(n)
      operator_call(n) unless @asks_args.nil? ? @asks_args = @src.match?(/\.args\b/n) : @asks_args
    end

    # `xs.inject(:+)`・`xs.inject(&:+)` を `xs.inject { |a, b| a + b }` に、`x.send(:+, y)` を `(x + y)` に
    def operator_call(n)
      as = n.arguments&.arguments || []
      case n.name
      when :inject, :reduce
        op = operator(as.last) if as.size.between?(1, 2) && n.block.nil?
        op ||= (as.size <= 1 && n.block.is_a?(Prism::BlockArgumentNode) ? operator(n.block.expression) : nil)
        return unless op && n.receiver && !heredocs_in?(n)

        init = n.block ? as : as[0..-2]
        a, b = temp, temp
        args = init.empty? ? "" : "(#{text(init[0])})"
        @edits[n] = -> { "(#{text(n.receiver)}#{n.call_operator}#{n.name}#{args} { |#{a}, #{b}| #{a} #{op} #{b} })" }
      when :send, :__send__, :public_send
        op = operator(as[0]) if as.size == 2 && n.block.nil? && !as[1].is_a?(Prism::SplatNode) && !as[1].is_a?(Prism::KeywordHashNode)
        @edits[n] = -> { "((#{text(n.receiver)}) #{op} (#{text(as[1])}))" } if op && n.receiver && !n.safe_navigation? && !heredocs_in?(n)
      end
    end

    def operator(n)
      n.is_a?(Prism::SymbolNode) && BINARY.include?(n.unescaped.to_sym) ? n.unescaped : nil
    end

    def gc_args?(n)
      as = n.arguments&.arguments || []
      as.empty? || (as.size == 1 && as[0].is_a?(Prism::KeywordHashNode) && as[0].elements.all? { |e|
        e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && %w[full_mark immediate_mark immediate_sweep].include?(e.key.unescaped) && constant?(e.value)
      })
    end

    def block_on_self?(n)
      b = n.block
      n.receiver && n.arguments.nil? && b.is_a?(Prism::BlockNode) && !heredocs_in?(n.receiver) && breaks(b.body).empty?
    end

    # このブロックから抜ける break と、やり直す redo
    def breaks(n)
      return [] if n.nil?
      return [n] if n.is_a?(Prism::BreakNode) || n.is_a?(Prism::RedoNode)
      return [] if n.is_a?(Prism::BlockNode) || n.is_a?(Prism::LambdaNode) || n.is_a?(Prism::DefNode) || n.is_a?(Prism::WhileNode) || n.is_a?(Prism::UntilNode)

      n.compact_child_nodes.flat_map { breaks(_1) }
    end

    def then_text(n)
      return "([#{text(n.receiver)}].map #{text(n.block)}.first)" unless n.safe_navigation?

      t = temp
      "((#{t} = #{text(n.receiver)}).nil? ? nil : [#{t}].map #{text(n.block)}.first)"
    end

    def tap_text(n)
      t = temp
      run = "[#{t}].each #{text(n.block)}"
      run = "(#{run}) unless #{t}.nil?" if n.safe_navigation?
      "(#{t} = (#{text(n.receiver)}); #{run}; #{t})"
    end
  end

  # `**h` を持つ Hash のリテラル、変数でない受け手・添字の複合代入、`*xs` を持つ配列のリテラル
  class OperandPass < Pass
    private

    def plan
      own_to_a = splat_differs?
      # `:"a#{x}"` は、定義し直した to_sym を呼ばない
      own_to_sym = @nodes.grep(Prism::DefNode).any? { |n| n.name == :to_sym }
      @nodes.each do |n|
        case n
        when Prism::HashNode
          @edits[n] = -> { hash_text(n.elements) } if n.elements.any?(Prism::AssocSplatNode) && splat_hash?(n.elements)
        when Prism::ArrayNode
          @edits[n] = -> { splat_array_text(n.elements) } if !own_to_a && n.elements.any?(Prism::SplatNode) && n.elements.none? { _1.is_a?(Prism::SplatNode) && _1.expression.nil? } && [nil, "["].include?(n.opening) && !heredocs_in?(n)
        when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode
          @edits[n] = -> { index_text(n) } if index_write?(n)
        when Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode
          # def で書いた代入のメソッドの値は、代入した値と違いうる。`(x.a = x.a + 1)` なら、読む側が代入した値を取り出す
          simple = n.is_a?(Prism::CallOperatorWriteNode) && operand?(n.receiver) && !writers.include?(n.write_name)
          @edits[n] = -> { attribute_text(n) } if n.receiver && !n.safe_navigation? && !simple && !heredocs_in?(n)
        when Prism::InterpolatedSymbolNode
          @edits[n] = -> { "(#{inner(n)[1..]}.to_sym)".b } if n.opening == ':"' && !own_to_sym
        end
      end
    end

    def writers = @writers ||= @nodes.grep(Prism::DefNode).map(&:name).select { |m| m.end_with?("=") }.uniq

    # harness/ast.rb がそのまま読む受け手・添字
    def operand?(n)
      n.is_a?(Prism::LocalVariableReadNode) || n.is_a?(Prism::SelfNode) || n.is_a?(Prism::IntegerNode) || n.is_a?(Prism::InstanceVariableReadNode) ||
        n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::GlobalVariableReadNode) ||
        (n.is_a?(Prism::StringNode) && !heredoc?(n) && n.unescaped.ascii_only?)
    end

    def index_write?(n)
      as = n.arguments&.arguments || []
      n.receiver && !n.safe_navigation? && n.block.nil? && as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !as[0].is_a?(Prism::KeywordHashNode) &&
        !(n.is_a?(Prism::IndexOperatorWriteNode) && operand?(n.receiver) && operand?(as[0])) && !heredocs_in?(n)
    end

    # 変数に入れる文と、その変数。書いた値・self はそのまま使う
    def bind(n)
      # private のメソッドは `self.x` の形でしか呼べない
      return ["", text(n)] if constant?(n) || n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::SelfNode)

      t = temp
      ["#{t} = (#{text(n)}); ", t]
    end

    def index_text(n)
      r, rv = bind(n.receiver)
      i, iv = bind(n.arguments.arguments[0])
      "(#{r}#{i}#{write_text(n, "#{rv}[#{iv}]")})"
    end

    def attribute_text(n)
      r, rv = bind(n.receiver)
      "(#{r}#{write_text(n, "#{rv}.#{n.read_name}")})"
    end

    def write_text(n, place)
      v = "(#{text(n.value)})"
      case n
      when Prism::IndexOrWriteNode, Prism::CallOrWriteNode then "#{place} || (#{place} = #{v})"
      when Prism::IndexAndWriteNode, Prism::CallAndWriteNode then "#{place} && (#{place} = #{v})"
      else "#{place} = #{place} #{n.binary_operator} #{v}"
      end
    end
  end

  # `class << self` の中の def、トップレベルのインスタンス変数、`*` を使う多重代入
  class StatementPass < Pass
    private

    def plan
      @own_to_ary = code.match?(/\bto_ary\b/n) || @nodes.grep(Prism::DefNode).any? { |n| %i[method_missing respond_to_missing? respond_to?].include?(n.name) }
      # `class << self` の中の定数と、def のたびに呼ばれるフック
      @singleton_state = @src.match?(/const_set|method_added/n) || @nodes.grep(Prism::SingletonClassNode).any? { |c| descendants(c).any? { |x| x.is_a?(Prism::ConstantWriteNode) } }
      @nodes.of(Prism::SingletonClassNode, Prism::MultiWriteNode).each do |n|
        case n
        when Prism::SingletonClassNode then singleton_class(n)
        when Prism::MultiWriteNode then @edits[n] = -> { multi_text(n) } if splat_targets?(n)
        end
      end
      # 凍結した main・クラスへの代入は FrozenError になる。文字列のリテラルの freeze は関係ない
      return if @src.gsub("\".freeze", "\"").include?("freeze")

      class_variables
    end

    CVARS = [Prism::ClassVariableReadNode, Prism::ClassVariableWriteNode, Prism::ClassVariableTargetNode, Prism::ClassVariableOperatorWriteNode,
             Prism::ClassVariableOrWriteNode, Prism::ClassVariableAndWriteNode].freeze

    # 1つのクラスの中だけで使い、本体の最初の値が書いた値のクラス変数は、グローバル変数と同じ。最初の代入は class 文の前に出す
    def class_variables
      return if @src.include?("class_variable")

      uses = @nodes.of(*CVARS).group_by(&:name)
      moved = {}.compare_by_identity
      uses.each_value do |ns|
        owners = ns.map { enclosing(_1, Prism::ClassNode, Prism::ModuleNode) }.uniq(&:__id__)
        first = ns.find { |n| n.is_a?(Prism::ClassVariableWriteNode) && @parent[@parent[n]].equal?(owners[0]) }
        next unless owners.size == 1 && owners[0] && first && constant?(first.value) && @parent[@parent[owners[0]]].is_a?(Prism::ProgramNode)
        next if ns.any? { |n| enclosing(n, Prism::DefinedNode) } || ns.count { |n| @parent[@parent[n]].equal?(owners[0]) } > 1
        # def の中か、クラスの本体の最初の代入だけで使う
        next unless ns.all? { |n| n.equal?(first) || enclosing(n, Prism::DefNode) }

        (moved[owners[0]] ||= []) << first
        ns.each { |n| @edits[n] = n.equal?(first) ? -> { "" } : -> { global_text(n, "$#{PREFIX}cv_#{n.name.to_s.delete_prefix("@@")}") } }
      end
      moved.each do |c, firsts|
        @edits[c] = -> { firsts.map { |n| "$#{PREFIX}cv_#{n.name.to_s.delete_prefix("@@")} = #{text(n.value)}; " }.join.b + inner(c) }
      end
    end

    # 変数の名前だけを name に替えた文面
    def global_text(n, name)
      name.b + render(n.location.start_offset + n.name.to_s.bytesize, n.location.end_offset, n.compact_child_nodes)
    end

    # クラス・モジュールの本体の `class << self; def f; …; end` は `def self.f; …; end`
    def singleton_class(n)
      return unless !@singleton_state && n.expression.is_a?(Prism::SelfNode) && n.body.is_a?(Prism::StatementsNode) && n.body.body.all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? }

      out = @parent[@parent[n]]
      return unless out.is_a?(Prism::ClassNode) || out.is_a?(Prism::ModuleNode)

      n.body.body.each { |d| @edits[d] = -> { def_self_text(d) } }
      @edits[n] = lambda do
        body = render(n.expression.location.end_offset, n.end_keyword_loc.start_offset, n.body.body)
        # `class << self; def f…` のように1行に書いたときの `;` は残ってよい
        body
      end
    end

    def def_self_text(d)
      at = d.name_loc.start_offset
      @src.byteslice(d.location.start_offset, at - d.location.start_offset) + "self." +
        render(at, d.location.end_offset, d.compact_child_nodes)
    end

    def target?(t)
      t.is_a?(Prism::LocalVariableTargetNode) || t.is_a?(Prism::InstanceVariableTargetNode) || t.is_a?(Prism::GlobalVariableTargetNode)
    end

    def splat_targets?(n)
      !@own_to_ary && n.rest && (n.rest.is_a?(Prism::ImplicitRestNode) || n.rest.expression.nil? || target?(n.rest.expression)) &&
        n.lefts.all? { target?(_1) } && n.rights.all? { target?(_1) } && !heredocs_in?(n)
    end

    def multi_text(n)
      v, t, from = temp, temp, temp
      bare = n.value.is_a?(Prism::ArrayNode) && n.value.opening_loc.nil?
      l = n.lefts.size
      m = n.rights.size
      out = ["#{v} = #{bare ? "[#{text(n.value)}]" : "(#{text(n.value)})"}", "#{t} = #{v}.is_a?(Array) ? #{v} + [] : [#{v}]"]
      out << "#{from} = #{t}.size - #{m} > #{l} ? #{t}.size - #{m} : #{l}" if m.positive?
      out.concat(n.lefts.each_with_index.map { |x, i| "#{text(x)} = #{t}[#{i}]" })
      if n.rest.is_a?(Prism::SplatNode) && n.rest.expression
        out << "#{text(n.rest.expression)} = #{t}.drop(#{l})#{".take(#{from} - #{l})" if m.positive?}"
      end
      out.concat(n.rights.each_with_index.map { |x, i| "#{text(x)} = #{t}[#{from} + #{i}]" })
      "(#{out.join("; ")}; #{v})"
    end
  end

  # メソッドのキーワード引数
  class KeywordPass < Pass
    private

    def plan
      return unless @nodes.of(Prism::DefNode, Prism::KeywordHashNode).any? { |n| keyword_def?(n) || n.is_a?(Prism::KeywordHashNode) }

      @classes = @nodes.grep(Prism::ClassNode).group_by { _1.name }
      build_groups
      # 1つの集まりを書き換えないと決めると、それに頼る集まり（super・`**`）も書き換えられなくなるので、変わらなくなるまで調べる
      changed = true
      while changed
        changed = false
        @groups.each_value do |g|
          next unless g.ok && g.keywords?
          begin
            check_group(g)
          rescue GiveUp
            g.ok = false
            changed = true
          end
        end
      end
      @groups.each_value do |g|
        next unless g.ok && g.defs.all? { |d, _| unconditional?(d) }

        if g.keywords?
          g.defs.each { |d, sig| @edits[d] = -> { def_text(d, sig) } }
          g.calls.each { |c| @edits[c] = -> { call_text(c, g) } unless c.is_a?(Prism::ForwardingSuperNode) }
        else
          g.calls.each { |c| plan_plain_call(c, g) }
        end
      end
    end

    def keyword_def?(n) = n.is_a?(Prism::DefNode) && n.parameters && (!n.parameters.keywords.empty? || !n.parameters.keyword_rest.nil?)

    def signature(d)
      p = d.parameters
      return Signature.new(0, 0, false, [], nil) if p.nil?

      kws = p.keywords.map { |k| [k.name, k.is_a?(Prism::RequiredKeywordParameterNode), k.is_a?(Prism::OptionalKeywordParameterNode) ? k.value : nil] }
      kr = p.keyword_rest
      Signature.new(p.requireds.size, p.optionals.size, !p.rest.nil?, kws, kr.is_a?(Prism::KeywordRestParameterNode) ? (kr.name || :"#{PREFIX}kwrest") : nil)
    end

    # 書き換える集まりか
    def target?(g) = g.keywords?

    # 組み込みのクラスにもある名前か
    def builtin_name?(g) = BUILTIN[g.key]

    def build_groups
      @groups = {}
      @nodes.grep(Prism::DefNode).each do |d|
        key = d.name == :initialize && d.receiver.nil? ? [:init, owner_class(d)&.name] : d.name
        (@groups[key] ||= Group.new(key, [], [], true)).defs << [d, signature(d)]
      end
      dynamic = dynamic?
      # 名前を値として使うもの（`:f`・`send("f")`・attr_reader）
      named = @nodes.grep(Prism::SymbolNode).reject { keyword_label?(_1) }.to_h { [_1.unescaped.to_sym, true] }
      @nodes.grep(Prism::CallNode).each do |c|
        a = c.arguments&.arguments&.first
        named[a.unescaped.to_sym] = true if DYNAMIC.include?(c.name) && a.is_a?(Prism::StringNode)
      end
      open_new = false
      @nodes.of(Prism::CallNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode, Prism::CallOperatorWriteNode).each do |n|
        case n
        when Prism::CallNode
          if n.name == :new
            key = new_target(n)
            key == :open ? open_new = true : @groups[key]&.calls&.push(n)
          else
            @groups[n.name]&.calls&.push(n) unless core_function?(n)
            open_raise(n)
          end
        when Prism::SuperNode, Prism::ForwardingSuperNode
          g = super_target(n)
          g&.calls&.push(n)
        when Prism::CallOrWriteNode, Prism::CallAndWriteNode, Prism::CallOperatorWriteNode
          @groups[n.read_name]&.ok = false
        end
      end
      @named = named
      open_new ||= @nodes.grep(Prism::CallNode).any? { |n| n.name == :initialize } || named[:new] || named[:initialize] || @groups.key?([:init, nil]) || @groups.key?(:new) || @groups.key?(:allocate) ||
                   @nodes.grep(Prism::CallNode).any? { |n| n.name == :prepend }
      raised = (@raised || []).map { init_of(_1) }
      @groups.each_value do |g|
        if g.key.is_a?(Array)
          g.ok = false if g.defs.size > 1 || g.key[1].nil? || !plain_ancestors?(g.key[1]) || (target?(g) && (open_new || raised.include?(g.key) || raised.include?(:open)))
        elsif target?(g) && (dynamic || named[g.key] || builtin_name?(g))
          # 組み込みのメソッドの名前（`initialize_clone`・`to_c` など）は、Ruby が暗黙に呼ぶことがある
          g.ok = false
        end
      end
    end

    # `Math.log(x)` のように、組み込みのクラス・モジュールの関数だと、文面で決まる呼び出しか
    def core_function?(n)
      name = n.receiver.is_a?(Prism::ConstantReadNode) ? n.receiver.name : (return false)
      return false unless @groups.key?(n.name) && Object.const_defined?(name) && CORE_NAMES.include?(name) && Object.const_get(name).respond_to?(n.name)

      # 値として使うと、ほかの受け手の呼び出しも、その関数になりうる
      @nodes.of(Prism::ConstantReadNode).none? { |x| x.name == name && !((up = @parent[x]).is_a?(Prism::CallNode) && up.receiver.equal?(x) || up.is_a?(Prism::ConstantPathNode)) } &&
        @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).none? { |x| x.name == name } &&
        @nodes.grep(Prism::DefNode).none? { |d| d.receiver.is_a?(Prism::ConstantReadNode) && d.receiver.name == name }
    end

    # 呼ぶメソッドの名前が文面で決まらない呼び出しがあるか
    def dynamic?
      @nodes.grep(Prism::CallNode).any? { |n| DYNAMIC.include?(n.name) && !literal_name?(n) } ||
        @nodes.grep(Prism::DefNode).any? { |n| %i[method_missing respond_to_missing? new allocate].include?(n.name) } ||
        @nodes.grep(Prism::CallNode).any? { |n| %i[refine ruby2_keywords prepend].include?(n.name) } ||
        @nodes.grep(Prism::AliasMethodNode).any? { |n| n.old_name.is_a?(Prism::SymbolNode) && DYNAMIC.include?(n.old_name.unescaped.to_sym) }
    end

    def literal_name?(n)
      return true if %i[instance_eval class_eval module_eval].include?(n.name) && n.block

      a = n.arguments&.arguments&.first
      a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)
    end

    # `k: v` の k と `{ k: v }` の k（名前を値として使っていない）
    def keyword_label?(sym)
      par = @parent[sym]
      par.is_a?(Prism::AssocNode) && par.key.equal?(sym)
    end

    # `raise C` は C.new を呼ぶ
    def open_raise(n)
      return unless %i[raise fail exception].include?(n.name)

      a = n.arguments&.arguments&.first
      (@raised ||= []) << a.name if a.is_a?(Prism::ConstantReadNode)
      # 本体のある例外クラスの中身（ErrorPass）は、raise が作ることはない
      (@raised ||= []).concat(@classes.keys.reject { _1.end_with?("#{PREFIX}error") }) if a && !a.is_a?(Prism::ConstantReadNode) && !(a.is_a?(Prism::CallNode) && a.name == :new)
    end

    # `C.new(...)` が呼ぶ initialize の集まりの名前。ファイルの中に initialize がなければ nil、クラスが決まらなければ :open
    def new_target(n)
      r = n.receiver
      case r
      when Prism::ConstantReadNode, Prism::ConstantPathNode then const_class?(r.name) ? init_of(r.name) : :open
      when nil, Prism::SelfNode
        d = enclosing(n, Prism::DefNode)
        d && singleton_def?(d) ? leaf_init(d) : :open
      when Prism::CallNode
        d = enclosing(n, Prism::DefNode)
        r.name == :class && (r.receiver.nil? || r.receiver.is_a?(Prism::SelfNode)) && d && !singleton_def?(d) ? leaf_init(d) : :open
      else :open
      end
    end

    # d の self のクラスの initialize。ファイルの中で継承されていれば self のクラスが決まらない
    def leaf_init(d)
      c = owner_class(d)
      return :open if c.nil? || inherited?(c.name)

      init_of(c.name)
    end

    # クラス name の initialize の集まりの名前（すぐ上のクラスへたどる）
    def init_of(name)
      seen = []
      while @classes[name]
        return :open if seen.include?(name) || @classes[name].size > 1
        return [:init, name] if @groups[[:init, name]]

        seen << name
        s = @classes[name][0].superclass
        return nil unless s.is_a?(Prism::ConstantReadNode) || s.is_a?(Prism::ConstantPathNode)

        name = s.name
      end
      nil
    end

    # クラス name とその祖先が、このファイルのクラスと例外のクラスだけか（Struct・Data は new の引数を渡し直す）
    def plain_ancestors?(name)
      while @classes[name]
        return false if CoreMethods::CONSTANTS.include?(name.to_s) || @nodes.grep(Prism::ConstantWriteNode).any? { |n| n.name == name }

        s = @classes[name][0].superclass
        return true if s.nil?
        return false unless s.is_a?(Prism::ConstantReadNode) || s.is_a?(Prism::ConstantPathNode)

        name = s.name
      end
      name == :Object || (Object.const_defined?(name) && Object.const_get(name).is_a?(Class) && Object.const_get(name) <= Exception)
    end

    # 定数 name が、class 文で定義したクラスか、組み込みのクラスか、Struct.new などの結果のクラスか（`K = Foo` のような別名でない）
    def const_class?(name)
      @nodes.grep(Prism::ConstantWriteNode).none? do |n|
        n.name == name &&
          !(n.value.is_a?(Prism::CallNode) && %i[new define].include?(n.value.name) && n.value.receiver.is_a?(Prism::ConstantReadNode) &&
            %i[Struct Data].include?(n.value.receiver.name))
      end
    end

    def super_target(n)
      d = enclosing(n, Prism::DefNode)
      return nil if d.nil?
      return @groups[d.name] unless d.name == :initialize && d.receiver.nil?

      s = owner_class(d)&.superclass
      s.is_a?(Prism::ConstantReadNode) || s.is_a?(Prism::ConstantPathNode) ? @groups[init_of(s.name)] : nil
    end

    # 呼び先が、この集まりの def だと決まっているか（nil などの NoMethodError にならない）
    def sure_target?(c, g)
      return true if g.key.is_a?(Array) || c.is_a?(Prism::SuperNode)

      g.defs.size == 1 && (c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode))
    end

    def check_group(g)
      sig = g.defs[0][1]
      raise GiveUp unless g.defs.all? { |_, s| s.keywords? && s.same_keywords?(sig) }

      g.defs.each { |d, s| check_def(d, s, g) }
      g.calls.each do |c|
        if c.is_a?(Prism::ForwardingSuperNode)
          check_forward(c, g)
        else
          raise GiveUp if builtin_target?(c)

          # 書き換えられない形なら GiveUp になる（作った文面は捨てる）
          call_text(c, g)
        end
      end
    end

    # 組み込みのクラスのメソッドを呼ぶかもしれない呼び出し（ファイルのクラス・モジュールが受け手なら違う）
    def builtin_target?(c)
      return false unless c.is_a?(Prism::CallNode) && BUILTIN[c.name] && c.name != :new && c.receiver && !c.receiver.is_a?(Prism::SelfNode)

      !(c.receiver.is_a?(Prism::ConstantReadNode) && @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.name == c.receiver.name })
    end

    RESERVED = %i[alias and begin BEGIN break case class def defined? do else elsif end END ensure false for if in module next nil not or redo
                  rescue retry return self super then true undef unless until when while yield __FILE__ __LINE__ __ENCODING__].freeze

    def check_def(d, sig, g)
      raise GiveUp unless unconditional?(d)

      p = d.parameters
      raise GiveUp unless p.posts.empty? && (p.keyword_rest.nil? || p.keyword_rest.is_a?(Prism::KeywordRestParameterNode))
      raise GiveUp unless p.requireds.all?(Prism::RequiredParameterNode)
      raise GiveUp if sig.kws.any? { |name, _, dv| RESERVED.include?(name) || (dv && heredocs_in?(dv)) }
      raise GiveUp if heredocs_in?(p)
      names = [*p.requireds, *p.optionals, p.rest, *p.keywords, p.keyword_rest, p.block].compact.filter_map(&:name)
      raise GiveUp if names.uniq.size != names.size
      # 書いた値でない既定値は、必須でない引数の既定値の後に評価される。書き換えた後は本体の最初なので、同じ順
      # 必須のキーワード引数がないときの例外は、呼び出しの側で出す
      raise GiveUp if d.body.is_a?(Prism::BeginNode) && sig.kws.any? { |_, _, dv| dv && !constant?(dv) }
      raise GiveUp if g.key.is_a?(Symbol) && BUILTIN[g.key] && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode).nil?
      # 本体に `**`（名前のない `**` をそのまま渡す）があるときは、足した名前で渡す。binding・local_variables は見える変数が変わる
      raise GiveUp if descendants(d).any? { |x| x.is_a?(Prism::CallNode) && %i[binding local_variables].include?(x.name) }
      raise GiveUp unless descendants(d).grep(Prism::AssocSplatNode).all? { |x| x.value || rewritten_call?(@parent[@parent[@parent[x]]]) }
      raise GiveUp if descendants(d).any? { |x| x.is_a?(Prism::ForwardingSuperNode) } && super_target_missing?(d)
    end

    # キーワード引数を書き換える呼び出しか
    def rewritten_call?(c) = @groups.any? { |_, g| g.ok && g.keywords? && g.calls.any? { _1.equal?(c) } }

    # 引数をそのまま渡す super の行き先が、この文面の書き換える def でない
    def super_target_missing?(d)
      descendants(d).grep(Prism::ForwardingSuperNode).any? { |s| g = super_target(s); g.nil? || !g.ok || !g.keywords? }
    end

    def check_forward(c, g)
      from = enclosing(c, Prism::DefNode)
      s = signature(from)
      ok = g.defs.all? do |_, t|
        s.keywords? && s.kws.map(&:first) == t.kws.map(&:first) && s.kwrest.nil? == t.kwrest.nil? && s.requireds == t.requireds && s.optionals == t.optionals && s.rest == t.rest
      end
      raise GiveUp unless ok
      # super を書いた def も書き換えるときだけ、引数の並びが同じになる
      raise GiveUp unless @groups.each_value.any? { |o| o.ok && o.keywords? && o.defs.any? { |d, _| d.equal?(from) } }
      # super は引数の変数のいまの値を渡す。印のままの既定値は本体の最初で消えている
    end

    # 呼び出しの引数を [必須の引数, キーワード引数の値…, `**o` の Hash, 残りの引数] に並べる
    Parts = Struct.new(:front, :kw, :rest, :error)

    def call_args(c)
      as = c.arguments&.arguments || []
      kh = as.last.is_a?(Prism::KeywordHashNode) ? as.last : nil
      [kh ? as[0..-2] : as, kh]
    end

    def call_parts(c, g)
      pos, kh = call_args(c)
      sig = g.defs[0][1]
      n = g.defs.map { |_, s| s.requireds }.uniq
      raise GiveUp unless n.size == 1

      n = n[0]
      raise GiveUp if c.is_a?(Prism::CallNode) && (c.attribute_write? || c.block.is_a?(Prism::BlockArgumentNode) && c.block.expression.nil?)
      raise GiveUp if pos.any? { |a| a.is_a?(Prism::ForwardingArgumentsNode) || heredocs_in?(a) } || (kh && heredocs_in?(kh))
      raise GiveUp if pos.first(n).any?(Prism::SplatNode)

      splat = pos.any?(Prism::SplatNode)
      raise GiveUp if kh && uncopied?(c)
      g.defs.each { |_, s| raise GiveUp unless pos.size >= n && (s.rest || (!splat && pos.size <= n + s.optionals)) }
      elements = kh ? kh.elements : []
      if elements.any?(Prism::AssocSplatNode)
        raise GiveUp unless splat_hash_or_anonymous?(elements, c)
        # 必須でない引数より後ろに書いた Hash の中身を先に読むので、ほかの引数は読むだけのもの、呼び先は決まったものに限る
        if sig.kws.any?
          raise GiveUp unless sure_target?(c, g) && c.block.nil? && pos.all? { read_only?(_1) } && sig.kws.all? { |k, req, _| req || same_default?(g, k) }

          return Parts.new(pos.first(n), [[:dynamic, elements]], pos.drop(n), nil)
        end
        return Parts.new(pos.first(n), [[:splat, elements]], pos.drop(n), nil)
      end
      raise GiveUp unless elements.all? { |e| e.key.is_a?(Prism::SymbolNode) || (sig.kwrest && sig.kws.empty?) }

      by = {}
      elements.each do |e|
        k = e.key.is_a?(Prism::SymbolNode) ? e.key.unescaped.to_sym : e
        raise GiveUp if by.key?(k)
        by[k] = e
      end
      missing = sig.kws.select { |name, req, _| req && !by.key?(name) }.map(&:first)
      unknown = sig.kwrest ? [] : by.keys - sig.kws.map(&:first)
      unless missing.empty? && unknown.empty?
        raise GiveUp if !sure_target?(c, g) || c.block

        kind, names = missing.empty? ? ["unknown", unknown] : ["missing", missing]
        return Parts.new(pos, elements, [], "#{kind} keyword#{"s" if names.size > 1}: #{names.map(&:inspect).join(", ")}")
      end
      kws = sig.kws.map { |name, _, _| by.key?(name) ? [:value, by[name]] : [:default, g, name] }
      raise GiveUp if kws.any? { |k| k[0] == :default && !same_default?(g, k[2]) }
      kws << [:rest, elements.reject { |e| sig.kws.any? { |name, _, _| e.key.is_a?(Prism::SymbolNode) && e.key.unescaped.to_sym == name } }] if sig.kwrest
      Parts.new(pos.first(n), kws, pos.drop(n), nil)
    end

    # 既定値が、どの def でも同じ書いた値か、どの def でも書いた値でない（印を渡す）か
    def same_default?(g, name)
      vs = g.defs.map { |_, s| s.kws.find { _1[0] == name }[2] }
      vs.all? { constant?(_1) } ? vs.map(&:slice).uniq.size == 1 : vs.none? { constant?(_1) }
    end

    def splat_hash_or_anonymous?(elements, c)
      !repeated_keys?(elements) && elements.all? do |e|
        next true if e.is_a?(Prism::AssocNode)
        next true if e.value

        d = enclosing(c, Prism::DefNode)
        d && @groups.any? { |_, g| g.ok && g.keywords? && g.defs.any? { |x, _| x.equal?(d) } }
      end
    end

    # `f(x, **h)` で、f が名前のあるキーワード引数を持つとき: Hash を先に作り、足りないキー・知らないキーを調べてから、1つずつ取り出す
    def dynamic_text(c, g, p)
      sig = g.defs[0][1]
      h, bad = temp, temp
      names = "[#{sig.kws.map { _1[0].inspect }.join(", ")}]"
      required = sig.kws.select { _1[1] }.map { _1[0].inspect }
      refuse = ->(kind) { "raise(ArgumentError, \"#{kind} keyword\" + (#{bad}.size > 1 ? \"s: \" : \": \") + #{bad}.map { |k| k.inspect }.join(\", \")) unless #{bad}.empty?" }
      args = (p.front + p.rest).to_h { |a| [a, text(a)] }
      # Hash を作る間に変わりうる変数は、先に読んでおく
      saved = p.kw[0][1].all? { |e| e.is_a?(Prism::AssocNode) ? read_only?(e.key) && read_only?(e.value) : e.value.nil? || read_only?(e.value) || env_copy?(e.value) } ? [] : args.keys.reject { constant?(_1) }
      out = saved.map do |a|
        t = temp
        "#{t} = #{args[a]}".tap { args[a] = t }
      end
      out << "#{h} = #{hash_text(p.kw[0][1])}"
      out << "#{bad} = [#{required.join(", ")}] - #{h}.keys" << refuse.("missing") unless required.empty?
      out << "#{bad} = #{h}.keys - #{names}" << refuse.("unknown") unless sig.kwrest
      kws = sig.kws.map do |name, req, dv|
        k = name.inspect
        req ? "#{h}[#{k}]" : "(#{h}.key?(#{k}) ? #{h}[#{k}] : #{constant?(dv) ? text(dv) : UNSET})"
      end
      kws << "#{h}.reject { |k, _| #{names}.include?(k) }" if sig.kwrest
      "(#{out.join("; ")}; #{join_call(c, c.is_a?(Prism::CallNode) ? c.receiver : nil, p.front.map { args[_1] } + kws + p.rest.map { args[_1] })})"
    end

    def call_text(c, g)
      p = call_parts(c, g)
      return dynamic_text(c, g, p) if p.kw.is_a?(Array) && p.kw[0].is_a?(Array) && p.kw[0][0] == :dynamic

      # 値の式を、元の文面の順に並べる
      units = p.front.map { |a| [a, text(a)] }
      later = p.rest.map { |a| [a, text(a)] }
      kws = p.error ? p.kw.map { |e| [e.value, value_text(e)] } : p.kw.map { |k| kw_unit(k) }
      ordered = (units + kws + later).reject { |n, _| n.nil? }
      by_source = ordered.sort_by { |n, _| n.is_a?(Array) ? n[0].location.start_offset : n.location.start_offset }
      if p.error
        vals = by_source.reject { |n, _| constant?(n) }.map(&:last)
        return "(#{vals.empty? ? "" : "[#{vals.join(", ")}]; "}raise(ArgumentError, #{p.error.inspect}))"
      end
      nodes = ordered.flat_map { |n, _| n.is_a?(Array) ? n.flat_map { |e| e.is_a?(Prism::AssocNode) ? [e.key, e.value] : [e.value].compact } : [n] }
      moved = by_source.map { _1[0].__id__ } != ordered.map { _1[0].__id__ } || interleaved?(p)
      if moved && !nodes.all? { read_only?(_1.is_a?(Prism::ImplicitNode) ? _1.value : _1) }
        raise GiveUp if later.any? { |n, _| n.is_a?(Prism::SplatNode) } || (c.is_a?(Prism::CallNode) && c.safe_navigation?)

        pre = []
        recv = c.is_a?(Prism::CallNode) ? c.receiver : nil
        if recv && !constant?(recv) && !recv.is_a?(Prism::ConstantReadNode)
          t = temp
          pre << "#{t} = #{text(recv)}"
          recv = t
        end
        names = {}.compare_by_identity
        by_source.each do |n, s|
          names[n] = temp
          pre << "#{names[n]} = #{s}"
        end
        list = (units + kws + later).map { |n, s| n.nil? ? s : names[n] }
        return "(#{pre.join("; ")}; #{join_call(c, recv, list)})"
      end
      join_call(c, c.is_a?(Prism::CallNode) ? c.receiver : nil, (units + kws + later).map(&:last))
    end

    # `**o` に入れる組が、ほかのキーワード引数の間にあるか
    def interleaved?(p)
      r = p.kw.last
      return false unless r && r[0] == :rest && r[1].size.positive?

      vs = p.kw.select { _1[0] == :value }.map { _1[1].location.start_offset }
      !vs.empty? && vs.max > r[1].first.location.start_offset
    end

    # [元のノード（なければ nil）, 文面]
    def kw_unit(k)
      case k[0]
      when :value then [k[1].value, value_text(k[1])]
      when :splat then [k[1], hash_text(k[1])]
      when :rest then k[1].empty? ? [nil, "{}"] : [k[1], "{#{pairs_text(k[1])}}"]
      else
        dv = k[1].defs[0][1].kws.find { _1[0] == k[2] }[2]
        [nil, constant?(dv) ? text(dv) : UNSET]
      end
    end

    def head_text(c, recv)
      return "super" if c.is_a?(Prism::SuperNode)
      return c.message_loc.slice.b if recv.nil?

      "#{text(recv)}#{c.call_operator_loc.slice}#{c.message_loc&.slice}".b
    end

    def join_call(c, recv, args)
      b = c.block
      args += [text(b)] if b.is_a?(Prism::BlockArgumentNode)
      "#{head_text(c, recv)}(#{args.join(", ")})#{" #{text(b)}" if b.is_a?(Prism::BlockNode)}"
    end

    def def_text(d, sig)
      p = d.parameters
      list = p.requireds.map { text(_1) } + sig.kws.map { _1[0].to_s } + [sig.kwrest&.to_s].compact +
             p.optionals.map { text(_1) } + [p.rest, p.block].compact.map { text(_1) }
      rebuilt_def(d, list, sig.kws.filter_map { |name, _, dv| "#{name} = #{text(dv)} if #{UNSET} == #{name}" if dv && !constant?(dv) })
    end

    # キーワード引数のない def への `f(k: v)`: 組が1つでもあれば Hash が1つ渡る
    def plan_plain_call(c, g)
      return if c.is_a?(Prism::ForwardingSuperNode)

      kh = call_args(c)[1]
      return if kh.nil? || uncopied?(c) || kh.elements.none?(Prism::AssocNode) || g.defs.any? { |d, _| d.parameters&.keyword_rest || d.parameters&.rest.is_a?(Prism::ImplicitRestNode) }
      return if BUILTIN[c.is_a?(Prism::CallNode) ? c.name : g.key] && !g.key.is_a?(Array)
      return if (c.is_a?(Prism::SuperNode) || @named[g.key]) && !g.key.is_a?(Array)
      return if repeated_keys?(kh.elements)
      return if heredocs_in?(kh)
      return if @nodes.grep(Prism::CallNode).any? { |n| n.name == :ruby2_keywords }

      if kh.elements.any?(Prism::AssocSplatNode)
        return unless splat_hash?(kh.elements)

        @edits[kh] = -> { hash_text(kh.elements) }
      else
        # 括弧のない `f k: v` は `f({k: v})` にしないとブロックに読まれる
        return if c.is_a?(Prism::CallNode) && c.opening_loc.nil? && c.arguments.arguments.size == 1

        @edits[kh] = -> { "{#{render(kh.location.start_offset, kh.location.end_offset, kh.elements)}}" }
      end
    end
  end

end

require_relative "source_rewrite_alias_copies"
require_relative "source_rewrite_anonymous_records"
require_relative "source_rewrite_bindings"
require_relative "source_rewrite_blank_slate"
require_relative "source_rewrite_block_arguments"
require_relative "source_rewrite_block_call_forms"
require_relative "source_rewrite_block_calls"
require_relative "source_rewrite_block_delivery"
require_relative "source_rewrite_bodies"
require_relative "source_rewrite_body_constants"
require_relative "source_rewrite_body_objects"
require_relative "source_rewrite_builtin_keywords"
require_relative "source_rewrite_call_breaks"
require_relative "source_rewrite_capital_names"
require_relative "source_rewrite_case_eq"
require_relative "source_rewrite_changed_constants"
require_relative "source_rewrite_class_blocks"
require_relative "source_rewrite_class_enumerable"
require_relative "source_rewrite_class_names"
require_relative "source_rewrite_class_new"
require_relative "source_rewrite_class_statements"
require_relative "source_rewrite_class_texts"
require_relative "source_rewrite_class_tree"
require_relative "source_rewrite_class_values"
require_relative "source_rewrite_class_variables"
require_relative "source_rewrite_class_writer"
require_relative "source_rewrite_clock"
require_relative "source_rewrite_coerce"
require_relative "source_rewrite_const_missing"
require_relative "source_rewrite_constant_blocks"
require_relative "source_rewrite_constant_lookups"
require_relative "source_rewrite_convert"
require_relative "source_rewrite_copies"
require_relative "source_rewrite_core"
require_relative "source_rewrite_core_bases"
require_relative "source_rewrite_core_calls"
require_relative "source_rewrite_core_constants"
require_relative "source_rewrite_core_equals"
require_relative "source_rewrite_core_evals"
require_relative "source_rewrite_core_facts"
require_relative "source_rewrite_core_init"
require_relative "source_rewrite_core_mixins"
require_relative "source_rewrite_core_prepends"
require_relative "source_rewrite_core_sends"
require_relative "source_rewrite_core_singleton"
require_relative "source_rewrite_core_subclass"
require_relative "source_rewrite_counts"
require_relative "source_rewrite_cursors"
require_relative "source_rewrite_data_bases"
require_relative "source_rewrite_data_splat"
require_relative "source_rewrite_define_method"
require_relative "source_rewrite_defined"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_dynamic_defs"
require_relative "source_rewrite_enum_classes"
require_relative "source_rewrite_enum_each"
require_relative "source_rewrite_enum_for"
require_relative "source_rewrite_enum_methods"
require_relative "source_rewrite_env"
require_relative "source_rewrite_errno"
require_relative "source_rewrite_error_fields"
require_relative "source_rewrite_error_inits"
require_relative "source_rewrite_errors"
require_relative "source_rewrite_eval_bodies"
require_relative "source_rewrite_exit"
require_relative "source_rewrite_exit_hooks"
require_relative "source_rewrite_fiber_inline"
require_relative "source_rewrite_fibers"
require_relative "source_rewrite_files"
require_relative "source_rewrite_fill"
require_relative "source_rewrite_fixed_code"
require_relative "source_rewrite_for"
require_relative "source_rewrite_format"
require_relative "source_rewrite_forms"
require_relative "source_rewrite_functions"
require_relative "source_rewrite_generators"
require_relative "source_rewrite_global_alias"
require_relative "source_rewrite_handed_blocks"
require_relative "source_rewrite_hidden_class"
require_relative "source_rewrite_hidden_self"
require_relative "source_rewrite_hook_bodies"
require_relative "source_rewrite_identity_hash"
require_relative "source_rewrite_implicit"
require_relative "source_rewrite_init_returns"
require_relative "source_rewrite_inject"
require_relative "source_rewrite_input"
require_relative "source_rewrite_input_pieces"
require_relative "source_rewrite_interpreter_globals"
require_relative "source_rewrite_io_buffer"
require_relative "source_rewrite_ivar_lists"
require_relative "source_rewrite_keyword_box"
require_relative "source_rewrite_keyword_calls"
require_relative "source_rewrite_kinds"
require_relative "source_rewrite_lacks"
require_relative "source_rewrite_lacks_bare"
require_relative "source_rewrite_last_match"
require_relative "source_rewrite_lazy"
require_relative "source_rewrite_libraries"
require_relative "source_rewrite_lists"
require_relative "source_rewrite_literal_forms"
require_relative "source_rewrite_literal_sends"
require_relative "source_rewrite_main_ivars"
require_relative "source_rewrite_main_methods"
require_relative "source_rewrite_main_self"
require_relative "source_rewrite_many_procs"
require_relative "source_rewrite_marshal"
require_relative "source_rewrite_method_keywords"
require_relative "source_rewrite_method_table"
require_relative "source_rewrite_methods"
require_relative "source_rewrite_missing"
require_relative "source_rewrite_missing_constants"
require_relative "source_rewrite_mixed_objects"
require_relative "source_rewrite_mixin_defaults"
require_relative "source_rewrite_mixin_forms"
require_relative "source_rewrite_mixin_inspect"
require_relative "source_rewrite_module_values"
require_relative "source_rewrite_modules"
require_relative "source_rewrite_name_texts"
require_relative "source_rewrite_namesakes"
require_relative "source_rewrite_namespace_missing"
require_relative "source_rewrite_namespaces"
require_relative "source_rewrite_number_convert"
require_relative "source_rewrite_object_ids"
require_relative "source_rewrite_operators"
require_relative "source_rewrite_own_exec"
require_relative "source_rewrite_own_freeze"
require_relative "source_rewrite_own_names"
require_relative "source_rewrite_own_new"
require_relative "source_rewrite_pack"
require_relative "source_rewrite_packed_procs"
require_relative "source_rewrite_parameter_shapes"
require_relative "source_rewrite_params"
require_relative "source_rewrite_plain_forms"
require_relative "source_rewrite_proc_jumps"
require_relative "source_rewrite_proc_same"
require_relative "source_rewrite_proc_values"
require_relative "source_rewrite_process"
require_relative "source_rewrite_procs"
require_relative "source_rewrite_raise_forms"
require_relative "source_rewrite_raised_values"
require_relative "source_rewrite_random"
require_relative "source_rewrite_random_draws"
require_relative "source_rewrite_range_new"
require_relative "source_rewrite_range_values"
require_relative "source_rewrite_range_walk"
require_relative "source_rewrite_record_aliases"
require_relative "source_rewrite_record_class"
require_relative "source_rewrite_record_members"
require_relative "source_rewrite_redo"
require_relative "source_rewrite_reflection"
require_relative "source_rewrite_regexp"
require_relative "source_rewrite_requires"
require_relative "source_rewrite_rescue_values"
require_relative "source_rewrite_respond"
require_relative "source_rewrite_ruby_constants"
require_relative "source_rewrite_same_forms"
require_relative "source_rewrite_self_calls"
require_relative "source_rewrite_self_receivers"
require_relative "source_rewrite_self_redefine"
require_relative "source_rewrite_send"
require_relative "source_rewrite_short_forms"
require_relative "source_rewrite_shown_forms"
require_relative "source_rewrite_slices"
require_relative "source_rewrite_small_calls"
require_relative "source_rewrite_splat"
require_relative "source_rewrite_splat_forms"
require_relative "source_rewrite_streams"
require_relative "source_rewrite_strings"
require_relative "source_rewrite_struct_bases"
require_relative "source_rewrite_struct_keywords"
require_relative "source_rewrite_super"
require_relative "source_rewrite_sync"
require_relative "source_rewrite_thread_effects"
require_relative "source_rewrite_threads"
require_relative "source_rewrite_time"
require_relative "source_rewrite_time_classes"
require_relative "source_rewrite_to_ary"
require_relative "source_rewrite_to_proc"
require_relative "source_rewrite_top_names"
require_relative "source_rewrite_unblocked"
require_relative "source_rewrite_uncalled"
require_relative "source_rewrite_unfrozen_literals"
require_relative "source_rewrite_unused_blocks"
require_relative "source_rewrite_value_constants"
require_relative "source_rewrite_value_ivars"
require_relative "source_rewrite_value_ops"
require_relative "source_rewrite_values"
require_relative "source_rewrite_visibility"

module SourceRewrite
  # 上から順に使う。順には意味がある（前の段が作った形を、後の段が読む）。1行に1つ書く（scripts/layout_check.rb が確かめる）
  PASSES = [
    BlockDeliveryPass,   # 組み込みのメソッドが lambda とブロックに値を渡すときの、渡し方の違い（source_rewrite_block_delivery.rb。どの読み方でもはじめに使う）
    ProcValuePass,       # Proc の値に、引数の形で決まることを尋ねる書き方（source_rewrite_proc_values.rb。上と同じ）
    UnfrozenLiteralPass, # `# frozen_string_literal: false` のファイルの文字列リテラル（source_rewrite_unfrozen_literals.rb。上と同じ）
    UncalledPass,        # だれも呼ばない `class Object; private def raise(*a) = …; end`（source_rewrite_uncalled.rb。ほかの段が raise を足す前に）
    SelfReceiverPass,    # クラスの中の `self.f(1)` で、f がトップレベルの def のもの（source_rewrite_self_receivers.rb）
    ParameterShapePass,  # 2度書いた引数 `|_a, _a|` と、書いた並びのわかる `parameters`（source_rewrite_parameter_shapes.rb）
    SelfCallPass,        # `__method__`・`fail`・`pp x`・`equal?(x)`・`H = Hash; H.new`（source_rewrite_self_calls.rb。`alias` の写しを作る前に）
    RaiseFormPass,       # `raise(cause: c)`・`raise(**h)`・`raise(*a, &b)` など（source_rewrite_raise_forms.rb）
    ShortFormPass,       # `{ x:, y: }`・`s[i, 2] += t`・`for $g in xs`・`BEGIN { … }` など（source_rewrite_short_forms.rb）
    SwitchPass,          # `#!ruby -lan` のスイッチ（source_rewrite_interpreter_globals.rb）
    LastLinePass,        # 最後に読んだ行 `$_`（同じファイル）
    OutputSeparatorPass, # `print` の終わりに付く `$\`（同じファイル）
    InterpreterGlobalPass, # `$VERBOSE`・`$DEBUG`・`$LOAD_PATH`（同じファイル）
    MixedObjectPass,     # オブジェクトの `o.extend(M)`、定数だけのモジュールの include、どこにも混ぜないモジュールの super（source_rewrite_mixed_objects.rb）
    ChangedConstantPass, # 2度目の代入や `A += 2` で値の変わる定数（source_rewrite_changed_constants.rb）
    AliasCopyPass,       # 組み込みと同じ名前を付ける `alias`（source_rewrite_alias_copies.rb。後の段が def だけを見てよいように、はじめに）
    RecordAliasPass,     # `class << Row; alias saved []; end` のある Struct・Data のクラスを、ふつうのクラスに（source_rewrite_record_aliases.rb。Struct・Data を読む段の前に）
    RedoPass,            # `redo`（source_rewrite_redo.rb）
    ForPass,             # `def each(&k)` のあるファイルの `for`（source_rewrite_for.rb）
    SafeCallPass,        # `x&.f`（source_rewrite_small_calls.rb）
    CoreMakerPass,       # 組み込みのクラスの関数を置き換える `class Array; def self.new(*a) = …; end`（source_rewrite_core_singleton.rb）
    CoreConstantPass,    # 開いた組み込みのクラスの本体の定数（source_rewrite_core_constants.rb）
    ErrorInitPass,       # 組み込みの例外クラスの initialize を置き換える def（source_rewrite_error_inits.rb）
    NameTextPass,        # 送るメソッドの名前を組み立てる `o.public_send("pu" + "b")`（source_rewrite_name_texts.rb。名前を見る段の前に）
    LiteralSendPass,     # 組み込みのクラスに足したメソッドの `x.public_send(:f)`（source_rewrite_literal_sends.rb）
    CoreSendPass,        # 組み込みのメソッドの名前を書いた `xs.send(:first)`（source_rewrite_core_sends.rb）
    CoreEvalPass,        # 組み込みのクラスを継承したクラスの `x.instance_eval { … }`（source_rewrite_core_evals.rb）
    CoreMixinPass,       # 開いた組み込みのクラスに include した、ほかでも使うモジュール（source_rewrite_core_mixins.rb）
    CoreInitPass,        # 組み込みのクラスの initialize を置き換える `prepend M` と def（source_rewrite_core_init.rb）
    ClassNamePass,       # `A = Foo; class A` と `K.send(:f)`（source_rewrite_class_names.rb）
    ListPass,            # メソッドの一覧と、`method_defined?` など（source_rewrite_lists.rb）
    AppendFeaturesPass,  # モジュールの `def self.append_features`（source_rewrite_mixin_forms.rb。include の並びを読む段の前に）
    ClassTreePass,       # `C.ancestors`・`C.subclasses`・`C.include?(m)`（source_rewrite_class_tree.rb）
    FillPass,            # 文字列や Float からの `Rational()`・`Complex()` と、Struct・Data の `deconstruct_keys`（source_rewrite_fill.rb。そのままで読めるファイルにも使う）
    RequirePass,         # 値を使う `require`・ない名前の `require`（source_rewrite_requires.rb）
    LibraryPass,         # `require` するライブラリ（source_rewrite_libraries.rb）
    MarshalPass,         # ふつうのクラスのオブジェクトなどの `Marshal.dump`・`Marshal.load`（source_rewrite_marshal.rb）
    SameFormPass,        # `Proc.new(&b)`・`class C` の中の `def C.f`・`/…/o`・条件の `a..b` など（source_rewrite_same_forms.rb）
    TracePass,           # `set_trace_func(proc { })`（source_rewrite_fixed_code.rb）
    EvalPass,            # 文面の決まった `eval("…")`（source_rewrite_fixed_code.rb）
    BindingPass,         # 文面の決まった `eval("…", b)` の `binding`（source_rewrite_bindings.rb）
    LiteralFormPass,     # `7::C = 1`・`Object::X` など（source_rewrite_literal_forms.rb。EvalPass の後）
    LiteralValuePass,    # `"a".frozen?`・`print($~)`（source_rewrite_literal_forms.rb。そのままで読めるファイルにも使う）
    SplatFormPass,       # `[*"a".."e"]`・`Hash[*xs]`・`singleton_class.attr_accessor(…)`（source_rewrite_splat_forms.rb）
    PlainFormPass,       # `[**h]`・`x[*i] = v`・トップレベルの `public def f` など（source_rewrite_plain_forms.rb）
    BlockCallFormPass,   # `xs.map!.with_index { … }`・`x.tap(1) { … }` など（source_rewrite_block_call_forms.rb）
    ShownFormPass,       # 後の引数が前の引数の値を変える `puts a, a.up` と、`xs.map(&:class)`（source_rewrite_shown_forms.rb）
    RubyConstantPass,    # `RUBY_ENGINE`・`RUBY_VERSION` など（source_rewrite_ruby_constants.rb）
    KernelCallPass,      # `Kernel.puts x`（source_rewrite_core_calls.rb）
    CoreCallPass,        # `Array[*xs]`・`Complex.polar`・`Regexp.linear_time?` など（source_rewrite_core_calls.rb）
    ConstMissingPass,    # クラス自身の `const_missing`（source_rewrite_const_missing.rb）
    ClassVariablePass,   # いくつものクラスや、値が入る前から使うクラス変数（source_rewrite_class_variables.rb。クラスの書き方が元の形で見えるところに置く）
    ExitHookPass,        # `at_exit { … }` と `END { … }`（source_rewrite_exit_hooks.rb）
    DefinedPass,         # `defined?(X)`・`defined?(o.f)` など（source_rewrite_defined.rb）
    SyncPass,            # `SizedQueue`・`ConditionVariable`・`Monitor` と、Queue の `timeout:` など（source_rewrite_sync.rb）
    MainMethodPass,      # 同じ名前のトップレベルの def もある、main の `def self.f`（source_rewrite_main_methods.rb）
    TopNamePass,         # 組み込みのメソッドと同じ名前の、トップレベルの def（source_rewrite_top_names.rb）
    GlobalAliasPass,     # `alias $new $old`（source_rewrite_global_alias.rb）
    BlankNewPass,        # `BasicObject.new`（source_rewrite_blank_slate.rb。下の段が例外の message を読む前に）
    ErrorFieldsPass,     # 例外の `receiver`・`args`・`key`（source_rewrite_error_fields.rb。呼び出しが元の形で見えるところに置く）
    ExitPass,            # `exit`・`abort` と SystemExit（source_rewrite_exit.rb。ExitHookPass と ErrorFieldsPass の後）
    ConstLookupPass,     # `M.const_get(name)`・`M.const_defined?(name)`（source_rewrite_constant_lookups.rb）
    IoBufferPass,        # IO::Buffer（source_rewrite_io_buffer.rb。FilePass の前）
    ClockPass,           # `Process.clock_gettime`（source_rewrite_clock.rb。FilePass と ErrnoPass の前）
    ProcessPass,         # `Process.pid`・`Process.times`・`Process::WNOHANG`・`Signal.signame`（source_rewrite_process.rb。ClockPass の後）
    FilePass,            # ファイル・パイプ・パスの計算（source_rewrite_files.rb）
    ErrnoPass,           # システムコールの例外 `Errno::ENOENT` などと SystemCallError（source_rewrite_errno.rb。FilePass の後）
    TimePass,            # 組み込みの Time では読めない使い方（strftime・時差のある Time など。source_rewrite_time.rb）
    TimeClassPass,       # Time の継承と、値として渡す Time（source_rewrite_time_classes.rb）
    RandomDrawPass,      # 値で結果が変わりうる乱数を、外から渡す列から作る（source_rewrite_random_draws.rb）
    RandomPass,          # どの値が出ても同じ結果になる乱数の使い方（source_rewrite_random.rb）
    InputPass,           # 標準入力と ENV（source_rewrite_input.rb）
    EnvPass,             # InputPass が読めない ENV の使い方（source_rewrite_env.rb）
    RecordMembersPass,   # `Struct.new(*KEYS)`・`Struct.new(nil, :a)` のメンバーの並び（source_rewrite_record_members.rb）
    ConstantBlockPass,   # `Kernel.proc { … }`・変数に入れた親の `Class.new(k) { … }`（source_rewrite_constant_blocks.rb）
    ClassNewPass,        # `Class.new(P) { … }`（source_rewrite_class_new.rb）
    AnonymousRecordPass, # 名前のない `k = Struct.new(:a)`・`Data.define(:a)`（source_rewrite_anonymous_records.rb）
    BodyConstantPass,    # クラスの本体の `A, B = f`・`p(A = 1)`・`A ||= 1`（source_rewrite_body_constants.rb）
    RescueValuePass,     # rescue に書いた、例外クラスの名前でない式（source_rewrite_rescue_values.rb。下の段が、ない定数を NameError にする）
    MissingConstantPass, # どこにも定義のない定数の読み出し（source_rewrite_missing_constants.rb）
    ValueConstantPass,   # 値にしたクラスの定数 `k::X`（source_rewrite_value_constants.rb）
    EvalTextPass,        # `class_eval "def f = 1"`（source_rewrite_eval_bodies.rb）
    HookBodyPass,        # フックの本体（source_rewrite_hook_bodies.rb）
    HookPass,            # `def self.included(base); base.extend(K); end`（source_rewrite_modules.rb。下の YieldPass などもここ）
    EvalBlockPass,       # `class_eval do … end`（source_rewrite_eval_bodies.rb）
    BodyRescuePass,      # クラス・モジュールの本体に付いた rescue・ensure（source_rewrite_bodies.rb）
    BodyLocalPass,       # クラス・モジュールの本体のローカル変数（source_rewrite_bodies.rb）
    RangeNewPass,        # `Range.new(a, b)` を `a..b` に（source_rewrite_range_new.rb）
    CorePrependPass,     # 組み込みのクラスへの `prepend M`（source_rewrite_core_prepends.rb）
    RangeWalkPass,       # `Range#each` の定義し直しと undef（source_rewrite_range_walk.rb）
    SelfRedefinePass,    # 自分を `define_singleton_method` で定義し直すクラスの関数（source_rewrite_self_redefine.rb）
    DefineMethodPass,    # 名前が文面から決まる `define_method`（source_rewrite_define_method.rb）
    EvalBlockPass,       # （2回目。DefineMethodPass が並べたもの）
    ProcJumpPass,        # LocalJumpError を受け取る rescue のあるファイルの、proc の `return`・`break`（source_rewrite_proc_jumps.rb）
    UnsetPass,           # 組み込みのクラスの def が読む、だれも入れない `@x`（source_rewrite_plain_forms.rb）
    ClassStatementPass,  # 式や繰り返しの中の class の、本体で動く文（source_rewrite_class_statements.rb）
    DynamicDefPass,      # 条件・式・メソッドの中の def と class（source_rewrite_dynamic_defs.rb）
    EarlyNamePass,       # まだ動いていない def の名前（source_rewrite_top_names.rb）
    BodyObjectPass,      # クラスの本体の `ONE = new(1)`（source_rewrite_body_objects.rb。NamespacePass の前）
    PrivateConstantPass, # `private_constant :K`（source_rewrite_bodies.rb）
    NamespacePass,       # クラス・モジュールの中のクラス・モジュールと、`class A::B`（source_rewrite_namespaces.rb）
    NestedLibraryPass,   # `App::OpenStruct` のような、ライブラリと同じ名前の中のクラスが外に出た後の LibraryPass（source_rewrite_namesakes.rb）
    NestedSyncPass,      # 上と同じく、`App::Monitor` などが外に出た後の SyncPass（source_rewrite_namesakes.rb）
    ClassTreePass,       # （2回目。`M::C.ancestors`。クラスが外に出て、名前が1つずつになった後）
    ClassTextPass,       # クラス自身の `def self.name`・`def self.to_s`・`def self.inspect`（source_rewrite_class_texts.rb）
    KindPass,            # `x.is_a?(k)`・`x.instance_of?(k)` と `x.is_a?(Class)` など（source_rewrite_kinds.rb）
    ClassEnumerablePass, # `extend Enumerable` したクラス（source_rewrite_class_enumerable.rb）
    ModuleBodyPass,      # モジュールの本体で動く文と、attr_writer・attr_accessor（source_rewrite_bodies.rb）
    RecordClassPass,     # Struct・Data で作ったクラスの `def self.f`（source_rewrite_record_class.rb）
    SingletonPass,       # `def C.f`、`o = Object.new` と `def o.f`、main の `def self.f`（source_rewrite_forms.rb）
    ObjectPass,          # `Object.new`（source_rewrite_values.rb。`class Object` を CorePass が関数にした後にもう一度）
    StringFormPass,      # `s.split(nil)`・`s.each_byte.sum`・`s.lines("")` など（source_rewrite_strings.rb）
    RegexpFormPass,      # `$+`・`x.is_a?(Regexp)`・`/#{x}/o`・`Regexp.last_match(k)` など（source_rewrite_regexp.rb）
    RegexpPass,          # `Regexp.escape`・`Regexp.union`・`Regexp.last_match`（source_rewrite_values.rb）
    ClassCallPass,       # クラスにないメソッドの呼び出し `C.f`（source_rewrite_method_table.rb）
    BlankSlatePass,      # `class B < BasicObject`（source_rewrite_blank_slate.rb）
    OwnExecPass,         # クラスが自分で定義する `instance_exec`・`instance_eval`（source_rewrite_own_exec.rb）
    OwnNamePass,         # クラスが定義する `p`・`raise`・`send`・`class` など（source_rewrite_own_names.rb）
    KernelCallPass,      # （2回目。自作の `raise` などの名前が変わった後）
    MixinInitPass,       # モジュールの `def initialize`（source_rewrite_mixin_forms.rb）
    MissingPass,         # `method_missing`・`respond_to_missing?`（source_rewrite_missing.rb）
    UndefPass,           # `undef`・`undef_method`・`remove_method`（source_rewrite_method_table.rb）
    PrependPass,         # `prepend M`（source_rewrite_method_table.rb）
    RespondPass,         # `respond_to?`（source_rewrite_respond.rb）
    BareCallPass,        # 下のクラスだけにあるか、どこにもないメソッドの、受け手のない呼び出し（source_rewrite_lacks_bare.rb）
    LacksPass,           # 受け手が持たないメソッドの呼び出し（source_rewrite_lacks.rb）
    MixinDefaultPass,    # each のない Enumerable と、<=> のない Comparable（source_rewrite_mixin_defaults.rb）
    VisibilityPass,      # `private`・`protected`・`public`・`private_class_method`（source_rewrite_visibility.rb）
    ClassNamePass,       # （2回目。上の段が private などを消した後の `K.send(:f)`）
    ProcSamePass,        # 別々に作った Proc どうしの `equal?`（source_rewrite_proc_same.rb）
    OwnFreezePass,       # クラスが自分で定義する `freeze`・`frozen?`（source_rewrite_own_freeze.rb）
    CopyPass,            # ふつうのクラスと Struct のオブジェクトの `dup`・`clone` と `initialize_copy`（source_rewrite_copies.rb）
    OwnNewPass,          # クラスが自分で定義する `def self.new`・`def self.allocate` と、`C.allocate`（source_rewrite_own_new.rb）
    InheritedAliasPass,  # 上のクラスや前に開いた本体のメソッドの `alias`（source_rewrite_top_names.rb）
    ReopenPass,          # 同じファイルで開き直したクラス・モジュール（source_rewrite_namespaces.rb）
    RangeValuePass,      # 端が数でない Range（source_rewrite_range_values.rb）
    CoreBasePass,        # `class R < Range`・`class N < Numeric`（source_rewrite_core_bases.rb）
    AccessorPass,        # `class << self` の中の attr_reader・attr_accessor
    CountedBlockPass,    # 引数の数でブロックを使わないと決まる `inject(1, :+) { … }`・`count(1) { … }`（source_rewrite_unused_blocks.rb）
    InjectPass,          # 名前を渡す `inject(:gcd)`・`inject(op)`・`inject(*as)`（source_rewrite_inject.rb）
    StreamPass,          # 標準出力・標準エラー出力の値、`warn`・`putc`・`display`（source_rewrite_streams.rb）
    SeparatorPass,       # 差し替えていない `$/`・`$,`・`$;`（source_rewrite_streams.rb）
    MethodKeywordPass,   # キーワード引数で呼ぶ Method の値（source_rewrite_method_keywords.rb）
    BlockArgumentPass,   # このファイルのメソッドに `&x` で渡す Symbol など（source_rewrite_block_arguments.rb）
    SendPass,            # 名前が実行時に決まる `o.send(m)` と、`k.to_proc`（source_rewrite_send.rb）
    ParametersPass,      # `f.parameters(lambda: true)`（source_rewrite_keyword_calls.rb）
    ParameterPass,       # 名前のない `&`・`*`・`...` と、`_1`・`it` などを使うブロック
    UnblockedPass,       # だれもブロックを渡さないメソッドの `&b`（source_rewrite_unblocked.rb）
    ErrorPass,           # 本体のある例外クラス（source_rewrite_errors.rb）
    ErrorAllocatePass,   # 上の段が例外の写しを作るときに足した `allocate`（source_rewrite_error_makers.rb）
    CoercePass,          # ふつうのクラスの coerce（source_rewrite_coerce.rb）
    ToProcPass,          # ふつうのクラスの to_proc（source_rewrite_to_proc.rb）
    FormatPass,          # 意味論の `format` が持たない書式と値（source_rewrite_format.rb。そのままで読めるファイルにも使う）
    ConvertPass,         # ふつうのクラスの to_int・to_str・to_hash（source_rewrite_convert.rb）
    ToAryPass,           # ふつうのクラスの to_ary（source_rewrite_to_ary.rb）
    MixinInspectPass,    # モジュールの inspect（source_rewrite_mixin_inspect.rb）
    ObjectIdPass,        # 同じオブジェクトかを比べる `object_id`（source_rewrite_object_ids.rb）
    LazyPass,            # 変数に入れた `xs.lazy.map { … }`（source_rewrite_lazy.rb）
    ThreadPass,          # 順によらない `Thread.new { … }`（source_rewrite_threads.rb）
    CursorPass,          # GeneratorPass が読めない `Enumerator.new { |y| … }`（source_rewrite_cursors.rb）
    EnumClassPass,       # `Enumerator::Chain.new(…)`・`Enumerator.product(…)`・ブロックなしの `loop`（source_rewrite_enum_classes.rb）
    FiberInlinePass,     # Fiber の本体から呼ぶ、自分のメソッドの中の `Fiber.yield`（source_rewrite_fiber_inline.rb）
    FiberPass,           # `Fiber.new { … Fiber.yield … }`（source_rewrite_fibers.rb）
    SuperPass,           # `super`。次のメソッドの直接の呼び出しにする（source_rewrite_super.rb）
    EnumMethodPass,      # 値の数が決まらない each を持つ Enumerable のクラス（source_rewrite_enum_methods.rb）
    ForPass,             # （2回目。上の段が each に `&b` を足したもの）
    EachParameterPass,   # Enumerable のクラスの each の、渡さなくてよい引数（source_rewrite_enum_each.rb）
    EachBlockPass,       # Enumerable の each の `&b`（source_rewrite_modules.rb）
    CallBreakPass,       # `f.call(x) { … break … }`（source_rewrite_call_breaks.rb）
    YieldCallPass,       # `&b` を受け取るメソッドと proc の中の `yield`（source_rewrite_procs.rb）
    BlockLocalPass,      # ブロックの中だけの変数と、`f(&proc { … })`（source_rewrite_procs.rb）
    ProcPass,            # ブロック・proc・lambda の、必須でない引数（source_rewrite_procs.rb）
    PackedProcPass,      # 呼ぶところが1つに決まらない Proc の、必須でない引数（source_rewrite_packed_procs.rb）
    CoreSingletonPass,   # 組み込みのクラスに足したクラスのメソッド（source_rewrite_core_singleton.rb）
    NotEqualPass,        # 組み込みのクラスの `==` を定義し直したファイルの `!=`（source_rewrite_implicit.rb）
    DynamicNewPass,      # 値にしたクラスの `k.new(…) { … }`（source_rewrite_class_values.rb）
    ClassValueCallPass,  # 値にしたクラスの関数の `k.f(…) { … }`（source_rewrite_class_values.rb）
    CoreEqualsPass,      # `==` を定義し直した MatchData に届く `!=`・`===`・`case`（source_rewrite_core_equals.rb）
    CoreEnumForPass,     # 開き直した組み込みのクラスの中の `to_enum`（source_rewrite_enum_for.rb）
    EmptyReopenPass,     # 中身を外に出して空になった、組み込みのクラスの文（source_rewrite_core_constants.rb）
    CorePass,            # 組み込みのクラスを開いて足したメソッドと、継承したクラス（source_rewrite_core.rb・source_rewrite_core_subclass.rb）
    MainSelfPass,        # トップレベルの `self` の値（source_rewrite_main_self.rb）
    DispatchPass,        # `o.public_send(:f)`・`o.method(:f)`（source_rewrite_dispatch.rb）
    SendBlockPass,       # `x.send(:m, …) { … }`（source_rewrite_unused_blocks.rb）
    UnusedBlockPass,     # ブロックを使わない組み込みのメソッドに渡したブロック（source_rewrite_unused_blocks.rb）
    MethodPass,          # Method・UnboundMethod の値（source_rewrite_methods.rb）
    YieldCallPass,       # （2回目）
    BlockCallPass,       # `Array.new(n, &b)`・`Hash.new(&b)`・`loop(&b)`・`s.scrub { … }`（source_rewrite_block_calls.rb）
    DefaultProcPass,     # `Hash.new { |h, k| … }`（source_rewrite_dispatch.rb）
    SetBlockPass,        # `Set.new(xs) { |x| … }`（source_rewrite_dispatch.rb）
    MainIvarPass,        # main のインスタンス変数（source_rewrite_main_ivars.rb）
    StatementPass,       # `class << self` の中の def、`*` を使う多重代入、クラス変数
    EachValuesPass,      # Enumerable のクラスの each の `yield a, b`（source_rewrite_enum_each.rb。YieldPass の後にもう一度）
    EnumForPass,         # `to_enum(:m)`・`enum_for(:m)`（source_rewrite_enum_for.rb）
    LoopPass,            # ブロックのない `loop`（source_rewrite_small_calls.rb）
    GeneratorPass,       # `Enumerator.new { |y| … }`（source_rewrite_generators.rb。中にもう1つあるときのために2回）
    GeneratorPass,       # （2回目）
    SlicePass,           # `slice_before { … }` などの Enumerator と、`Enumerator.produce`（source_rewrite_slices.rb）
    InitReturnPass,      # 途中で終わる initialize の `return`（source_rewrite_init_returns.rb）
    MultiPass,           # 左辺に `a[i]`・`b.x`・`(a, b)`・定数がある多重代入と、値を使う多重代入（source_rewrite_forms.rb）
    ClassWriterPass,     # クラス自身の代入のメソッド `def self.x=(v)`（source_rewrite_class_writer.rb）
    RootInitPass,        # いちばん上のクラスの initialize の `super()`（source_rewrite_modules.rb）
    YieldPass,           # モジュールのメソッドと、Enumerable の each の `&b`
    EachValuesPass,      # （2回目）
    ModulePass,          # モジュールの中の include・attr_reader、extend、module_function、private
    SelfStatePass,       # クラス・モジュール自身のインスタンス変数
    ModuleValuePass,     # 値として使うモジュール `x = M`・`xs.grep(Comparable)`（source_rewrite_module_values.rb）
    RaisedValuePass,     # 例外クラスでないクラスの値もあるファイルの `raise k, msg`（source_rewrite_raised_values.rb）
    ValueIvarPass,       # 組み込みの値と Struct のインスタンス変数（source_rewrite_value_ivars.rb）
    IvarListPass,        # `o.instance_variables`（source_rewrite_ivar_lists.rb）
    ReflectionPass,      # `instance_variable_get`（source_rewrite_reflection.rb）
    StructKeywordPass,   # `Struct.new(…, keyword_init: true)` と、Struct の `K.new(a: 1)`（source_rewrite_struct_keywords.rb）
    DataSplatPass,       # Data の `K.new(**h)`・`x.with(**h)`（source_rewrite_data_splat.rb）
    BuiltinKeywordPass,  # 組み込みのメソッドに渡すキーワード引数（source_rewrite_builtin_keywords.rb）
    CallPass,            # GC.start、then・tap・itself、`inject(:+)`、`send(:f)`、Array.new
    InitPass,            # ブロックを渡す `C.new(…) { … }`（source_rewrite_forms.rb）
    ObjectPass,          # （2回目）
    HelperPass,          # `fetch`・`merge` のブロック、`Hash[xs]`、`$stdout.puts` など（source_rewrite_forms.rb）
    IdentityHashPass,    # キーを同一性で比べる Hash（source_rewrite_identity_hash.rb）
    ValueOpPass,         # 数でない値の `sum`、例外の `name` など（source_rewrite_value_ops.rb）
    FoldPass,            # `xs.inject(op)`（source_rewrite_reflection.rb）
    ClampPass,           # String の `clamp`（source_rewrite_small_calls.rb。そのままで読めるファイルにも使う）
    SmallCallPass,       # `bytesplice`・`Range.new`・`Hash(x)`・`&:itself` など（source_rewrite_small_calls.rb）
    PackPass,            # `xs.pack(f)`（source_rewrite_pack.rb）
    CoreErrorPass,       # `NotImplementedError`・`RegexpError` など（source_rewrite_small_calls.rb）
    LastMatchPass,       # `$~` を読むメソッドの中の、`s[re]`・`case s; when re` など（source_rewrite_last_match.rb）
    CaseEqPass,          # クラスやモジュールが定義した `===`（source_rewrite_case_eq.rb）
    CasePass,            # `when C`・`when *xs` と、`case` の後に何も書かない case、`==` を呼ぶ `when 2`（source_rewrite_splat.rb）
    OperandPass,         # `{**h}`・`[*xs]`・`:"a#{x}"`、変数でない受け手・添字の複合代入
    RestPass,            # ブロックを受け取る `def f(*r)` と、`*r` の後ろの必須の引数（source_rewrite_splat.rb）
    SplatPass,           # 呼び出しの引数の `*xs`（source_rewrite_splat.rb）
    CountedBlockPass,    # （2回目。`inject(*as) { … }` を引数の数で分けた後）
    BlockPass,           # 受け取った `&b` を組み込みのメソッドに渡す形（source_rewrite_splat.rb）
    ExplicitBlockPass,   # クラスの関数の `&b` を、Proc を渡すふつうの引数に（source_rewrite_params.rb）
    ClassBlockPass,      # 同じ名前のインスタンスメソッドがある、クラスの関数の `&b`（source_rewrite_class_blocks.rb）
    OperatorPass,        # クラスが定義する演算子と to_s（source_rewrite_operators.rb）
    KeywordPass,         # メソッドのキーワード引数
    KeywordBoxPass,      # 呼び先が文面から決まらないキーワード引数（source_rewrite_keyword_box.rb）
    HandedBlockPass,     # ほかの段が読めない `k.new(…) { … }` と、モジュールのメソッド・クラスの関数の `&b`（source_rewrite_handed_blocks.rb）
    ProcBlockPass,       # `|v, &b|` と `f.call(x) { … }`（source_rewrite_handed_blocks.rb）
    PackedProcPass,      # （2回目。上の2つの段の後で、呼ぶところがそろった Proc）
    RestPass,            # （2回目）
    LateProcPass,        # ProcPass の2回目（source_rewrite_many_procs.rb）
    ManyProcPass,        # 上の段が読めなかった Proc を、値を1つの配列で受け取る形に（source_rewrite_many_procs.rb）
    BodyParenPass,       # クラスの本体の文の `( … )`（source_rewrite_bodies.rb）
    BodyLocalPass,       # （2回目。ほかの書き換えが足した変数）
    PostPass,            # 呼ぶ側が決まらない def の、後ろの必須の引数と、分解する引数（source_rewrite_params.rb）
    KeywordCallPass,     # 組み込みのメソッドに渡すキーワード引数の残り（source_rewrite_keyword_calls.rb）
    CountPass,           # 引数の数が合わない、組み込みのメソッドの呼び出し（source_rewrite_counts.rb。そのままで読めるファイルにも使う）
    BlockParameterPass,  # 上の書き換えが `&b` を渡すようにした呼び出しの、`&b` を受け取らない呼び先（source_rewrite_block_arguments.rb）
    CapitalNamePass,     # 大文字で始まる名前の def（source_rewrite_capital_names.rb）
    ShownBackPass,       # ShownFormPass が変数に入れて、どの段も使わなかった引数（source_rewrite_shown_forms.rb）
  ].freeze
  # どの読み方でも、はじめに使う段
  FIRST = [BlockDeliveryPass, ProcValuePass, UnfrozenLiteralPass].freeze
end

if $PROGRAM_NAME == __FILE__
  Encoding.default_external = Encoding::UTF_8
  print SourceRewrite.apply(File.read(ARGV.fetch(0)))
end
