# frozen_string_literal: true

require_relative "source_rewrite_enum_for"

module SourceRewrite
  # ブロックを書かない `xs.find`・`xs.sort_by` など（docs/decisions/2026-12-24-inject-names.md）。
  #
  # CRuby は、そのメソッドを回す Enumerator を返す。意味論がブロックなしで読むのは map・select・each_with_index などだけなので、
  # ほかは、そのメソッドを呼ぶ `each` を持つクラスを作り、そのオブジェクトの Enumerator にする（EnumForPass と同じ形）。
  #
  #   xs.find   →   class Enumerator__sr_1; def initialize(r); @__sr_r = r; end; def each; @__sr_r.find { |a| yield(a) }; end; end
  #                 def __sr_blockless_1(r); if r.is_a?(Enumerable) then Enumerator__sr_1.new(r).to_enum(:each) else r.find end; end
  #                 __sr_blockless_1(xs)
  #
  # `each_slice(2)`・`each_with_index` など、意味論が組み込みの受け手だけ読むものは、このファイルの Enumerable のクラスのオブジェクトだけに使う。
  class BlocklessPass < EnumForPass
    # ブロックの値で、先を続けるかが決まるもの。意味論では、Enumerator の to_a などがブロックから nil でない値を返すので、
    # ブロックの値をそのまま返す回し方（each・with_index など）だけに使う
    SEARCHES = %i[find detect find_index index rindex take_while drop_while].freeze
    # 意味論が、組み込みの受け手だけ読むもの
    OWN = %i[map collect flat_map select filter find_all reject filter_map each_with_index each_slice each_cons reverse_each each_entry min_by max_by].freeze
    NAMES = (SEARCHES + %i[sort_by group_by minmax_by partition collect_concat] + OWN).freeze
    # 書き換えた文面にある印（harness/ast.rb の handed_program）
    MARK = "def #{PREFIX}blockless_"
    ARRAY_ONLY = %i[index rindex].freeze
    # each が値を2つ以上渡すとき、まとめずにブロックに渡すもの
    SPREADS = %i[find_index take_while map collect flat_map collect_concat].freeze

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| blockless?(n) }
      return if calls.empty? || code.match?(REFLECT) || code.match?(MOVED) || code.match?(UNPACKED) || @src.include?("BasicObject") || reopened? || passes_to_each?
      # 作ったオブジェクトの inspect は元と違う。組み込みのクラスの each を定義し直すと、ブロックに渡る値の数が変わる
      return if code.match?(/\binspect\b/n) || defs_of(:each).any? { |d| (c = container(d)).is_a?(Prism::ClassNode) && CORE_NAMES.include?(c.name) }
      return if @nodes.grep(Prism::DefNode).any? { |n| %i[to_enum yield].include?(n.name) } || code.match?(/(?:\bdef\s+(?:\w+\.)?|:|\balias\s+)rewind\b/n)

      @pushes = {}.compare_by_identity
      @external = @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| names?(n, EXTERNAL) }
      return if @external && !(no_outer_mutation?([]) && fixed_ivars?)

      @first = calls.map { _1.location.start_offset }.min
      @own_enumerable = @nodes.grep(Prism::ClassNode).any? { |c| enumerable?(c) }
      made = {}
      collects = collects?
      sized = code.match?(/(?:\.\s*|&:|:)size\b/n)
      calls.each do |n|
        next if SEARCHES.include?(n.name) ? collects && !walked?(n) : sized

        next if OWN.include?(n.name) && builtin_literal?(n.receiver)

        key = [n.name, arguments(n).size]
        made[key] ||= helper(n) or next
        f = made[key][0]
        @edits[n] = -> { "#{f}(#{[text(n.receiver), *arguments(n).map { text(_1) }].join(", ")})" }
      end
      defs = made.values.compact.map { _1[1] }
      prepend_definitions { defs.join } unless defs.empty?
    end

    def blockless?(n)
      return false unless n.is_a?(Prism::CallNode) && NAMES.include?(n.name) && n.receiver && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n)
      # 書き換えが置いたモジュールの関数（`Time__sr.find` など）は、Enumerable のメソッドではない
      return false if n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name.end_with?("__sr")
      return false if arguments(n).any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      case n.name
      when :each_slice, :each_cons then arguments(n).size == 1
      when :find, :detect then arguments(n).size <= 1
      else arguments(n).empty?
      end
    end

    # [関数の名前, 足す定義の文面]。使えなければ nil
    def helper(n)
      own = OWN.include?(n.name)
      return if own && !@own_enumerable

      # Enumerable からもらうメソッドではないもの。クラスの定義より前に呼ぶと、定数が見つからない
      mine = defs_of(n.name).map { container(_1) }
      return unless mine.all? { |c| c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && c.location.start_offset < @first }

      return if other_definition?(n.name)

      cond = condition(n.name, own)
      return if own && cond.nil?

      cond = "#{cond}#{mine.map { |c| " && !r.is_a?(#{c.name})" }.join}"
      as = arguments(n).each_index.map { |i| "a#{i + 1}" }
      cond += " && a1.is_a?(Integer) && a1 > 0" if %i[each_slice each_cons].include?(n.name)
      cls = "#{CLASS}#{@counter.n += 1}"
      f = "#{PREFIX}blockless_#{@counter.n}"
      held = "@#{PREFIX}r"
      two = n.name == :each_with_index
      call = ->(r, xs) { "#{r}.#{n.name}#{"(#{xs.join(", ")})" unless xs.empty?}" }
      [f, "class #{cls}; def initialize(#{["r", *as].join(", ")}); #{["#{held} = r", "@#{PREFIX}shown = #{n.name.to_s.inspect}", *as.map { |a| "@#{a} = #{a}" }].join("; ")}; end; " \
          "def #{two ? "each_with_index" : "each"}; #{call.(held, as.map { "@#{_1}" })} #{two ? "{ |a, b| yield(a, b) }" : "{ |a| yield(a) }"}; end; end; " \
          "def #{f}(#{["r", *as].join(", ")}); if #{cond} then #{cls}.new(#{["r", *as].join(", ")}).#{SEARCHES.include?(n.name) ? to_enum(:each) : "to_enum(:#{two ? "each_with_index" : "each"})"} else #{call.("r", as)} end; end; ".b]
    end

    def builtin_literal?(e)
      e = e.body.body[0] while e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1
      [Prism::ArrayNode, Prism::HashNode, Prism::RangeNode, Prism::StringNode].any? { e.is_a?(_1) }
    end

    # 名前が、attr_reader・alias・Struct のメンバーなどで、このファイルのメソッドになるか
    def other_definition?(name)
      @nodes.any? do |n|
        next n.new_name.is_a?(Prism::SymbolNode) && n.new_name.unescaped == name.to_s if n.is_a?(Prism::AliasMethodNode)

        n.is_a?(Prism::CallNode) && (n.receiver.nil? ? n.name.match?(/\A(?:attr\w*|define_method|alias_method|def_delegators?)\z/) : %i[new define].include?(n.name)) &&
          arguments(n).any? { |a| (a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode)) && a.unescaped == name.to_s }
      end
    end

    BUILTIN = "(r.is_a?(Array) || r.is_a?(Hash) || r.is_a?(Range))"

    # 回せる受け手の条件
    def condition(name, own)
      return "r.is_a?(Array)" if ARRAY_ONLY.include?(name)

      # `next` は、続きからではなく初めから回し直すので、何度回しても同じ組み込みの値だけ
      any = !@external && !each_reads_yield? && !(SPREADS.include?(name) && paired_each?)
      return any ? "r.is_a?(Enumerable) && !r.is_a?(Enumerator) && !#{BUILTIN}" : nil if own

      any ? "r.is_a?(Enumerable)" : BUILTIN
    end
  end
end
