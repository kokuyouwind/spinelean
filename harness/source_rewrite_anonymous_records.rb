# frozen_string_literal: true

require_relative "source_rewrite_class_new"

module SourceRewrite
  # 名前のない Struct・Data を、トップレベルの定数に入れたクラスにする（docs/decisions/2026-12-25-anonymous-records.md）。
  #
  #   k = Struct.new(:a)               → Class__sr_1 = Struct.new(:a); k = Class__sr_1
  #   def f = Struct.new(:a).new(1)    → Class__sr_1 = Struct.new(:a); def f = Class__sr_1.new(1)
  #   k.name                           → Class__sr_1 を指すなら nil
  #   p k.new(1)                       → `#<struct Class__sr_1 a=1>` を `#<struct a=1>` に戻して表示する
  #
  # 何度も通る場所のものは、毎回別のクラスになることが見えないときだけ。クラスそのものの表示（番地つき）は、意味論の対象外で止める。
  class AnonymousRecordPass < ClassNewPass
    MAKERS = { Struct: :new, Data: :define }.freeze
    # 2つの値が同じクラスのものか、同じ値かを見うるメソッド。毎回別のクラスになる場所では、答えが変わりうる
    COMPARES = %i[== != === =~ <=> eql? equal? equal hash uniq uniq! include? member? index find_index rindex delete count tally group_by to_set union difference intersection intersect? assoc rassoc
                  key value? has_value? key? has_key? fetch sort sort! max min minmax minmax_by chunk_while slice_when chunk compact_by none? one? any? all? grep grep_v - & | store dig values_at assert_equal].freeze

    private

    def plan
      news = @nodes.grep(Prism::CallNode).select { |n| maker?(n) }
      return if news.empty? || code.match?(REFUSED) || code.match?(ANONYMOUS) || helpers_redefined?
      return if @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| space_node?(n) && MAKERS.key?(n.name) }

      others = news.reject { |n| read_as_is?(n) }
      others = others.select { |n| record?(n) && anonymous?(n) && liftable?(n) && !names_itself?(n.block, nil) && movable?(n) && news.none? { |x| !x.equal?(n) && inside_of?(x, n) } }
      return if others.empty? || constants_named?(others)

      saved = @edits.dup
      # 値の表示にも、クラスの名前が出る
      @flows = true
      names
      lift(others)
      others.each do |n|
        # `class C` の本体に置いただけの式。ast.rb は、本体の定数を読まない
        @edits[n] = -> { "" } if @parent[n].is_a?(Prism::StatementsNode) && space_node?(@parent[@parent[n]]) && @parent[@parent[@parent[n]]].is_a?(Prism::StatementsNode)
        direct(n)
      end
    rescue GiveUp
      @edits.clear
      @edits.update(saved || {})
    end

    def maker?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && MAKERS[n.receiver.name] == n.name

    def class_new?(n) = maker?(n)

    # `K = Struct.new(…)` と `class C < Struct.new(…)`。名前があるか、ast.rb がそのまま読む
    def read_as_is?(n)
      up = @parent[n]
      up.class.name.match?(CONSTANT_WRITES) || (up.is_a?(Prism::ClassNode) && up.superclass.equal?(n))
    end

    def record?(n)
      as = n.arguments&.arguments || []
      return false if n.safe_navigation? || heredocs_in?(n) || !(n.block.nil? || n.block.is_a?(Prism::BlockNode))

      as = as[0...-1] if as.last.is_a?(Prism::KeywordHashNode) && n.receiver.name == :Struct && as.last.slice.match?(/\Akeyword_init: *(?:true|false|nil)\z/)
      as.all?(Prism::SymbolNode) && as.map(&:unescaped).uniq.size == as.size
    end

    def inside_of?(x, n) = x.location.start_offset > n.location.start_offset && x.location.end_offset <= n.location.end_offset

    def anonymous?(n)
      return false if enclosing_write?(n)
      return true if !class_seen? && !compared? && only_made?(n)

      up = @parent[n]
      up = @parent[up] while [*ONCE, Prism::ClassNode, Prism::ModuleNode].any? { |k| up.is_a?(k) }
      up.is_a?(Prism::ProgramNode) && !code.match?(/\b(?:retry|redo)\b/n)
    end

    # このファイルに、名前のない Struct の値どうしを比べうるところがあるか
    def compared?
      return @compared unless @compared.nil?

      keyed = @nodes.of(Prism::HashNode, Prism::ConstantReadNode).any? { |x| (x.is_a?(Prism::HashNode) && x.elements.any? { |e| !e.is_a?(Prism::AssocNode) || !constant?(e.key) }) || (x.is_a?(Prism::ConstantReadNode) && %i[Hash Set].include?(x.name)) || x.is_a?(Prism::HashNode) && x.elements.empty? }
      @compared = @nodes.any? do |x|
        case x
        when Prism::CallNode then compares?(x, keyed)
        # `{ k => 1, j => 2 }` は、キーどうしを比べる
        when Prism::HashNode then x.elements.size > 1 && x.elements.any? { |e| e.is_a?(Prism::AssocNode) && !constant?(e.key) }
        when Prism::SymbolNode then COMPARES.include?(x.unescaped.to_sym)
        when Prism::WhenNode then x.conditions.any? { |c| !constant?(c) && !c.is_a?(Prism::ConstantReadNode) }
        when Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode then true
        else false
        end
      end
    end

    # Struct の値を配列に集めうるか
    COLLECTORS = %i[<< push append unshift prepend insert concat map collect flat_map filter_map to_a fill zip Array []= values replace each_slice each_cons then yield_self product].freeze

    def collects? = @collects ||= @nodes.of(Prism::ArrayNode, Prism::CallNode, Prism::RestParameterNode, Prism::SymbolNode).any? { |x| (x.is_a?(Prism::ArrayNode) && x.elements.any? { |e| !plain?(e) }) || (x.is_a?(Prism::CallNode) && COLLECTORS.include?(x.name)) || x.is_a?(Prism::RestParameterNode) || (x.is_a?(Prism::SymbolNode) && COLLECTORS.include?(x.unescaped.to_sym)) } ? :yes : :no

    def compares?(c, keyed)
      as = c.arguments&.arguments || []
      return keyed && as.any? { |a| !plain?(a) } if %i[[] []=].include?(c.name)
      return false unless COMPARES.include?(c.name)
      # 配列の計算でなければ、数の計算
      return false if %i[- & |].include?(c.name) && collects? == :no

      # 片方が数や文字列なら、Struct どうしの比較にはならない
      !([c.receiver, *as].compact.any? { |a| plain?(a) && !a.is_a?(Prism::ArrayNode) } && as.size == 1) && !(as.empty? && c.block.nil? && c.receiver && plain?(c.receiver)) && !(c.name == :=== && c.receiver.is_a?(Prism::ConstantReadNode))
    end

    def top_of(n)
      n = @parent[n] until @parent[@parent[n]].is_a?(Prism::ProgramNode)
      n
    end

    # 表示を直す式は、どの文面よりも先に、名前を全部知っている必要がある
    def lift(news)
      super
      @made = news.map { |n| [@edits[n].call, n.receiver.name == :Struct ? "struct" : "data"] }
    end

    def class_text(n, name) = "#{name} = #{inner(n)}"

    # `box.name` は、メンバーの name なら Struct の値のこともある
    def plain?(n) = super && !(n.is_a?(Prism::CallNode) && n.receiver && members.include?(n.name))

    def members = @members ||= @nodes.grep(Prism::CallNode).select { |x| maker?(x) }.flat_map { |x| x.arguments&.arguments || [] }.grep(Prism::SymbolNode).map { |x| x.unescaped.to_sym }

    # 1度だけ代入する変数 `k = Struct.new(…)` の `k.new`・`k[…]` は、クラスを直接呼ぶ（キーワード引数の書き換えが、クラスを知るため）
    def direct(n)
      w = @parent[n]
      return unless w.is_a?(Prism::LocalVariableWriteNode) && @parent[w].is_a?(Prism::StatementsNode)

      uses = @nodes.select { |x| x.respond_to?(:name) && x.name == w.name && x.class.name.match?(/LocalVariable|ParameterNode/) && !x.equal?(w) }
      return unless uses.all? { |x| x.is_a?(Prism::LocalVariableReadNode) && x.location.start_offset > w.location.end_offset } && [Prism::ProgramNode, Prism::DefNode].any? { |k| enclosing(w, *SCOPES).is_a?(k) }

      uses.each { |x| @edits[x] = @edits[n] if receiver?(x) && %i[new [] members].include?(@parent[x].name) }
    end

    # 値の表示は、名前のところだけを消す。残るのはクラスそのものの表示
    def back = "#{@made.map { |name, kind| ".gsub(\"#<#{kind} #{name} \", \"#<#{kind} \").gsub(\"#<#{kind} #{name}>\", \"#<#{kind} >\")" }.join}#{super}"
  end
end
