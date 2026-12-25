# frozen_string_literal: true

require "prism"

# テストに出てこない形を作るための、プログラムの書き変え（docs/decisions/2026-12-25-hidden-mistakes.md）。harness/rewrite_mix_check.rb が使う。
#
#   :own      組み込みと同じ名前のメソッドを持つ小さいクラスと、その呼び出しを足す
#   :trace    呼び出しの受け手や引数に、通ると表示する関数を挟む（評価の順と回数が見える）
#   :value    文を、値を使う式に変える（捨てられていた値が見える）
#   :yielded  each の中の yield の値を表示する Enumerable のクラスに、メソッドを1つ呼ぶ
#   :hidden   組み込みのクラスのメソッドから、組み込みと同じ名前の関数を呼ぶ関数を呼ぶ
#   :again    def の前に、同じ名前の別の def を足す（後の def が使われる）
#
# :own・:trace・:value・:again は source を書き変える。書き変える場所がなければ nil を返す。
class RewriteMutation
  KINDS = %i[own trace value yielded hidden again].freeze
  # レシーバなしで呼ぶと、宣言や構文として読むもの
  KERNEL = %i[print require require_relative raise loop proc lambda private public protected attr_accessor attr_reader attr_writer include extend prepend
              define_method block_given? using module_function].freeze
  # 自作すると、ファイル全体の動きが変わるもの
  BASIC = %i[class new inspect to_s freeze initialize object_id instance_exec instance_eval __send__ hash raise].freeze
  OWN_FORMS = ["def %s(*a) = [:own, a.size]", "def %s(a = 0) = [:own, a]", "def %s(a = 0, b = 1, &k) = k ? [:own, yield(a, b)] : [:own2, a]",
               "define_method(:%s) { |a = 0, b = 1| [:own, a] }", "def z__(*a) = [:own, a.size]\n  alias %s z__", "def %s(a = 0, k: 3) = [:own, a, k]",
               "def self.%s(*a) = [:cls, a.size]", "def %s(*a, **k, &b) = [:own, a, k, b.nil?]"].freeze
  LOCAL = [Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::SelfNode, Prism::YieldNode, Prism::ReturnNode, Prism::ForwardingArgumentsNode, Prism::NumberedReferenceReadNode].freeze
  STATEMENTS = [Prism::CallNode, Prism::IfNode, Prism::CaseNode, Prism::BeginNode, Prism::WhileNode, Prism::MultiWriteNode, Prism::LocalVariableWriteNode, Prism::LocalVariableOperatorWriteNode,
                Prism::IndexOrWriteNode, Prism::IndexOperatorWriteNode, Prism::CallOperatorWriteNode, Prism::ForNode, Prism::SuperNode, Prism::YieldNode, Prism::InstanceVariableWriteNode,
                Prism::GlobalVariableWriteNode].freeze
  HEREDOC = /<<[~-]?["'A-Z]/
  ENUM_CALLS = ["map { |x| x + 1 }", "to_a", "min_by { |x| -x }", "each_with_index.to_a", "first(1)", "first", "include?(3)", "reduce(:+)", "inject(5) { |a, b| a + b }", "each_slice(1).to_a",
                "each_slice(2) { |x| 7 }", "each_cons(2).map { |x| 6 }", "select { |x| x > 2 }", "each_with_object([]) { |x, a| 9 }", "count { |x| 5 }", "partition { |x| x > 2 }", "zip([1, 2])",
                "each_with_index { |x, i| x * i }.class", "sum { |x| 5 }", "min", "max(1)", "sort", "find { |x| x == 3 }", "any? { |x| x > 5 }", "all? { |x| x }", "none?", "flat_map { |x| [x] }",
                "take_while { |x| x < 3 }", "uniq", "each_entry { |x| 5 }.class", "slice_when { |a, b| b == a + 1 }.to_a", "find_index(3)", "filter_map { |x| x if x > 2 }", "reverse_each { |x| 5 }.class",
                "to_h { |x| [x, 1] }", "drop(1)", "take(2)", "lazy.map { |x| x }.to_a", "cycle(2) { |x| x }", "each_with_index.map { |x, i| 5 }", "map.with_index { |x, i| 5 }", "to_enum(:each).to_a",
                "each_with_object(3).to_a", "grep(2..4) { |x| 5 }", "sum(1.0)", "to_enum.next", "each_slice(2).with_index.to_a"].freeze
  # [組み込みのクラス, そのオブジェクト, クラスが持つメソッドの呼び出し]
  HIDDEN = [["Array", "[7]", %w[first last(1) take(1) flatten]], ["Hash", "{ a: 1 }", %w[keys any? fetch(:a) values]], ["Symbol", ":a", %w[upcase succ length]], ["String", "\"a\"", %w[upcase succ length]],
            ["Range", "(1..3)", %w[first min last(1)]], ["Integer", "4", %w[succ even? pred]], ["Object", "[7]", %w[first last(1) flatten]], ["Enumerable", "[7]", %w[first last(1)]],
            ["Kernel", "4", %w[succ pred]], ["Comparable", "\"a\"", %w[upcase succ]]].freeze

  def initialize(rng) = @rng = rng

  def call(kind, source) = send(kind, source)

  private

  def pick(list) = list[@rng.rand(list.size)]

  def walk(node, parents = [], &block)
    yield node, parents
    node.compact_child_nodes.each { |c| walk(c, parents + [node], &block) }
  end

  # 重ならないノードを count 個まで選び、ブロックの返す文面に替える
  def replace(source, nodes, count)
    chosen = []
    nodes.shuffle(random: @rng).each do |n|
      break if chosen.size >= count

      chosen << n if chosen.none? { |c| n.location.start_offset < c.location.end_offset && c.location.start_offset < n.location.end_offset }
    end
    out = source.b
    texts = chosen.each_with_index.map { |n, i| [n.location, yield(n, i)] }
    texts.sort_by { |at, _| -at.start_offset }.each { |at, text| out[at.start_offset...at.end_offset] = text.b }
    out.force_encoding("UTF-8")
  end

  def trace(source)
    sites = []
    walk(Prism.parse(source).value) do |n, parents|
      next if !n.is_a?(Prism::CallNode) || (n.receiver.nil? && KERNEL.include?(n.name)) || parents.any? { |x| x.is_a?(Prism::DefinedNode) || x.is_a?(Prism::PreExecutionNode) }

      sites << n.receiver unless [NilClass, Prism::SelfNode, Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::SuperNode].any? { n.receiver.is_a?(_1) }
      (n.arguments&.arguments || []).each do |a|
        case a
        when Prism::SplatNode then sites << a.expression
        when Prism::KeywordHashNode then sites.concat(a.elements.map(&:value).grep_v(Prism::ImplicitNode))
        when Prism::BlockArgumentNode, Prism::ForwardingArgumentsNode then nil
        else sites << a
        end
      end
    end
    sites = sites.compact.uniq { [_1.location.start_offset, _1.location.end_offset] }.reject { _1.slice.match?(HEREDOC) }
    return if sites.empty?

    "def t__(n, x) = (puts \"t\#{n}\"; x)\n#{replace(source, sites, 1 + @rng.rand(4)) { |n, i| "t__(#{i},(#{n.slice}))" }}"
  end

  def value(source)
    list = []
    walk(Prism.parse(source).value) do |n, parents|
      next if !n.is_a?(Prism::StatementsNode) || [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].any? { parents.last.is_a?(_1) } || parents.any?(Prism::EmbeddedStatementsNode)

      list.concat(n.body.select { |s| STATEMENTS.any? { s.is_a?(_1) } && !s.slice.match?(HEREDOC) && !(s.is_a?(Prism::CallNode) && s.receiver.nil? && (KERNEL + %i[p puts]).include?(s.name)) })
    end
    return if list.empty?

    shown = "def v__(x) = (case x when Integer, String, Symbol, nil, true, false, Array, Hash, Float then p(x) else puts(x.class.to_s) end; x)\n"
    shown + replace(source, list, 1 + @rng.rand(2)) { |n, _| pick(["v__((#{n.slice}))", "(v__(begin; #{n.slice}; end))", "v__((#{n.slice}) || 5)"]) }
  end

  def own(source)
    calls = []
    walk(Prism.parse(source).value) { |n, _| calls << n if n.is_a?(Prism::CallNode) && n.receiver && n.name.match?(/\A[a-z_]\w*[?!]?\z/) && !BASIC.include?(n.name) }
    return if calls.empty?

    call = pick(calls)
    form = pick(OWN_FORMS)
    object = form.start_with?("def self") ? "Own__" : "Own__.new"
    sent = sent_text(call)
    made = "class Own__\n  #{format(form, call.name)}\nend\n"
    used = "#{pick(["p(#{object}.#{sent})", "x__ = #{object}\np(x__.#{sent})", "def u__(o) = o.#{sent}\np u__(#{object})", "#{object}.#{sent}\np 1", "p([#{object}].map { |o| o.#{sent} })"])}\n"
    pick([made + used + source, made + source + "\n" + used, source + "\n" + made + used])
  end

  # テストの中の呼び出しから、受け手を除いた文面。外の変数を読む引数は、整数に替える
  def sent_text(call)
    args = (call.arguments&.arguments || []).map do |a|
      if literal?(a) then a.slice
      elsif a.is_a?(Prism::SplatNode) then "*[1]"
      elsif a.is_a?(Prism::KeywordHashNode) then "k: 1"
      else @rng.rand(5).to_s
      end
    end
    args << "&:succ" if call.block.is_a?(Prism::BlockArgumentNode) && @rng.rand(2).zero?
    block = if call.block.is_a?(Prism::BlockNode) then @rng.rand(2).zero? && literal?(call.block) ? " #{call.block.slice}" : " { |a, b| [a, b] }" end
    "#{call.name}#{"(#{args.join(", ")})" unless args.empty?}#{block}"
  end

  def literal?(node)
    walk(node) { |n, _| return false if LOCAL.any? { |k| n.is_a?(k) } || (n.is_a?(Prism::CallNode) && n.receiver.nil?) }
    !node.slice.match?(HEREDOC)
  end

  def yielded(_)
    guard = pick(["", "return to_enum(:each) unless block_given?; "])
    body = pick(["x = yield 2; p x; p((yield 3)); 8", "p((yield 2)); yield 3", "p [(yield 2), (yield 5)]", "x = (yield 2) || 0; yield 3; p x; self"])
    call = pick(ENUM_CALLS)
    "class S__\n  include Enumerable\n  def each\n    #{guard}#{body}\n  end\nend\n#{pick(["p S__.new.#{call}", "s = S__.new\np s.#{call}, s.count", "def go(s) = s.#{call}\np go(S__.new)"])}\n"
  end

  def again(source)
    defs = []
    walk(Prism.parse(source).value) { |n, parents| defs << n if n.is_a?(Prism::DefNode) && parents.last.is_a?(Prism::StatementsNode) }
    return if defs.empty?

    replace(source, defs, 1 + @rng.rand(2)) do |d, i|
      to = "#{d.receiver.slice}." if d.receiver
      params = pick([d.parameters&.slice.to_s, "*", ""])
      "def #{to}#{d.name}#{"(#{params})" unless params.empty?}\n#{pick(["puts \"old#{i}\"", "yield(1, 2)", "@old__ = :old#{i}", "[:old#{i}]"])}\nend\n#{d.slice}"
    end
  end

  def hidden(_)
    klass, object, calls = pick(HIDDEN)
    call = pick(calls)
    top = "def #{call[/\w+\??/]}#{"(x)" if call.include?("(")} = 5\n"
    helper = pick(["def helper = [#{call}, 3]\n", "def helper = [1].map { #{call} }\n", "def inner = #{call}\ndef helper = inner\n", "define_method(:helper) { #{call} }\n"])
    opened = "#{%w[Enumerable Kernel Comparable].include?(klass) ? "module" : "class"} #{klass}\n  def go = helper\nend\n"
    child = "class Child__ < #{klass}\n  def go = helper\nend\n"
    run = klass == "Array" && @rng.rand(3).zero? ? "#{child}p Child__.new([7]).go\n" : "#{opened}p(#{object}.go)\n"
    run = "p(#{object}.instance_exec { helper })\n" if @rng.rand(5).zero?
    "#{top}#{helper}#{run}p #{call}\n"
  end
end
