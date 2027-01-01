# frozen_string_literal: true

require_relative "source_rewrite_core_bases"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_hidden_class"
require_relative "source_rewrite_time"

module SourceRewrite
  # 端が数でない Range（docs/decisions/2026-12-25-range-values.md）。意味論の Range は、端が数か、同一性のない String のものだけを持つ。
  #
  #   lo..hi                 __sr_range(lo, hi, false)       端が数なら元の Range、ほかは Range__sr_v のオブジェクト
  #   x.clamp(lo..hi)        __sr_clamp(x, __sr_range(lo, hi, false))
  #   x.is_a?(Range)         ((t = x).is_a?(Range) || t.is_a?(Range__sr_v))
  #
  # 端が数でないことが文面からわかる Range があるファイルだけを書き換える。
  class RangeValuePass < Pass
    include Prelude
    include LibraryClass
    include HiddenClass

    NAME = "Range#{PREFIX}v"
    MAKE = "#{PREFIX}range"
    CLAMP = "#{PREFIX}range_clamp"
    TEXT = "#{PREFIX}range_text"
    HELPERS = {
      MAKE => "def #{MAKE}(a, b, x); m = a.is_a?(Integer) || a.is_a?(Float); n = b.is_a?(Integer) || b.is_a?(Float); " \
              "return x ? (a...b) : (a..b) if (m && n) || (m && b.nil?) || (a.nil? && n); #{NAME}.new(a, b, x).#{PREFIX}made; end",
      CLAMP => "def #{CLAMP}(x, r); return x.clamp(r) if !r.is_a?(#{NAME}) || x.nil? || x.is_a?(TrueClass) || x.is_a?(FalseClass); a = r.begin; b = r.end; " \
               "raise(ArgumentError, \"cannot clamp with an exclusive range\") if r.exclude_end? && !b.nil?; " \
               "raise(ArgumentError, \"min argument must be less than or equal to max argument\") if !a.nil? && !b.nil? && #{CLAMP}_by(a, b) > 0; " \
               "unless a.nil?; c = #{CLAMP}_by(x, a); return x if c == 0; return a if c < 0; end; " \
               "!b.nil? && #{CLAMP}_by(x, b) > 0 ? b : x; end; " \
               "def #{CLAMP}_by(a, b); c = a <=> b; c.nil? ? #{PREFIX}out_of_model(\"clamp of values that cannot be compared\") : c; end",
      TEXT => "def #{TEXT}(v) = v.is_a?(#{NAME}) ? v.#{PREFIX}shown : v"
    }.freeze
    IMPLICIT = %i[__sr_library __sr_made __sr_shown include initialize begin end exclude_end? inspect].freeze
    # 組み込みの操作が中で each を呼ぶので、名前が文面になくても入れるもの
    WALKS = %i[each].freeze
    WALKERS = %i[to_a map collect with_index each_with_index with_object select filter reject filter_map flat_map each_slice each_cons sum].freeze
    INDEXES = %i[[] slice slice! byteslice []=].freeze
    HIDDEN = /\b(?:instance_methods?|public_methods|(?<!["'])methods|method_defined\?|respond_to_missing\?|define_method|method_missing|class_eval|instance_variables|superclass|ancestors|Marshal|ObjectSpace|prepend|refine|
                    BasicObject|full_message|to_enum|enum_for|coerce)(?!\w)/xn

    # そのまま読めても、意味論の Range にならない値で止まりそうなファイルか（harness/ast.rb の read_first）
    def self.better?(source) = source.b.match?(/\.\.|\bRange\b/n) && new(source, Prism.parse(source).value, nil).stops?

    def stops?
      @kinds = {}
      (ranges.map { |n| [n.left, n.right] } + made.map { |n| n.arguments.arguments[0, 2] }).any? { |a, b| odd?(a, b) }
    end

    private

    def ranges = @ranges ||= @nodes.grep(Prism::RangeNode).reject { |n| plain?(n) }

    def made = @made ||= @nodes.grep(Prism::CallNode).select { |n| made?(n) }

    def plan
      return unless stops?
      raise GiveUp if code.match?(HIDDEN) || @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode, Prism::ConstantPathNode, Prism::FlipFlopNode, Prism::RangeNode).any? { |n| blocked?(n) }

      ranges.each { |n| range(n) }
      made.each { |n| make(n) }
      @nodes.each { |n| use(n) }
      @nodes.each { |n| text_use(n) }
      hide_classes({ NAME => "Range" }, shown: false)
      prepend_definitions { "#{[library, *HELPERS.values].join("; ")};" }
    end

    # 端が数だけ（片方が nil でもよい）と文面からわかる Range
    def plain?(n)
      ks = [n.left, n.right].map { |e| kinds(e) }
      ks.all? { |k| (k - %i[num nil]).empty? } && ks != [[:nil], [:nil]]
    end

    def made?(n)
      n.is_a?(Prism::CallNode) && n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Range && n.block.nil? &&
        (as = n.arguments&.arguments.to_a).size.between?(2, 3) && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
    end

    # 意味論の Range にならない端か。変数と呼び出しは、オブジェクトらしいものがファイルにあるときだけ
    def odd?(a, b)
      ks = [kinds(a), kinds(b)]
      return true if ks.flatten.intersect?(%i[object text])

      ks.flatten.include?(:unknown) && code.match?(/\bdef succ\b|\bdef <=>|\+["']|\bString\.new\b|\bTime\b|\b\d[\d_.]*r\b/n)
    end

    # 式の値になりうるものの種類
    def kinds(n)
      case n
      when nil, Prism::NilNode then [:nil]
      when Prism::IntegerNode, Prism::FloatNode then [:num]
      when Prism::StringNode, Prism::InterpolatedStringNode then [:string]
      when Prism::SymbolNode, Prism::TrueNode, Prism::FalseNode, Prism::RationalNode, Prism::InterpolatedSymbolNode then [:object]
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) ? kinds(n.body) : [:unknown]
      when Prism::StatementsNode then kinds(n.body.last)
      when Prism::IfNode then kinds(n.statements) | kinds(n.subsequent)
      when Prism::ElseNode then kinds(n.statements)
      when Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode, Prism::ConstantReadNode then variable(n.name)
      when Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode then kinds(n.value)
      when Prism::CallNode then called(n)
      when Prism::RangeNode then plain?(n) ? [:range] : [:unknown]
      else [:unknown]
      end
    end

    def variable(name)
      return @kinds[name] if @kinds.key?(name)

      @kinds[name] = [:unknown]
      writes = @nodes.of(Prism::LocalVariableWriteNode, Prism::InstanceVariableWriteNode, Prism::GlobalVariableWriteNode, Prism::ConstantWriteNode).select { |w| (w.is_a?(Prism::LocalVariableWriteNode) || w.is_a?(Prism::InstanceVariableWriteNode) || w.is_a?(Prism::GlobalVariableWriteNode) || w.is_a?(Prism::ConstantWriteNode)) && w.name == name }
      found = writes.flat_map { |w| kinds(w.value) }.uniq
      # 値を入れないことがあるインスタンス変数は、nil のまま読まれる
      found |= [:nil] if name.start_with?("@") && writes.any? && writes.all? { |w| enclosing(w, Prism::IfNode, Prism::DefNode).is_a?(Prism::IfNode) }
      found |= [:unknown] if writes.empty? || @nodes.of(Prism::RequiredParameterNode, Prism::OptionalParameterNode, Prism::LocalVariableTargetNode).any? { |w| (w.is_a?(Prism::RequiredParameterNode) || w.is_a?(Prism::OptionalParameterNode) || w.is_a?(Prism::LocalVariableTargetNode)) && w.name == name }
      @kinds[name] = found
    end

    def called(n)
      r = n.receiver
      if r.is_a?(Prism::ConstantReadNode)
        return [:text] if r.name == :String && n.name == :new
        return [:object] if n.name == :new && @nodes.grep(Prism::ClassNode).any? { |c| c.name == r.name } || r.name == :Time
      end
      return answered(n.name) if r.nil? && n.block.nil?
      return elements(r) if %i[[] first last].include?(n.name) && r.is_a?(Prism::LocalVariableReadNode)
      return kinds(r) == [:num] ? [:num] : [:unknown] if %i[-@].include?(n.name)
      return [:text] if %i[+@ dup].include?(n.name) && n.arguments.nil? && kinds(r).intersect?(%i[string text])
      return [:object] if %i[== != < > <= >= ! nil?].include?(n.name)
      return [:num] if %i[+ - * size length to_i].include?(n.name) && r && (n.arguments&.arguments.to_a + [r]).all? { |a| kinds(a) == [:num] }

      [:unknown]
    end

    # 配列リテラルだけを入れた変数の、要素の種類
    def elements(v)
      writes = @nodes.grep(Prism::LocalVariableWriteNode).select { |w| w.name == v.name }
      return [:unknown] unless writes.any? && writes.all? { |w| w.value.is_a?(Prism::ArrayNode) }

      writes.flat_map { |w| w.value.elements.flat_map { |e| kinds(e) } }.uniq
    end

    # ファイルが1つだけ定義するメソッドの値の種類
    def answered(name)
      key = [:call, name]
      return @kinds[key] if @kinds.key?(key)

      @kinds[key] = [:unknown]
      defs = @nodes.grep(Prism::DefNode).select { |d| d.name == name }
      return @kinds[key] unless defs.size == 1 && defs[0].body.is_a?(Prism::StatementsNode)

      early = @nodes.grep(Prism::ReturnNode).any? { |x| enclosing(x, Prism::DefNode).equal?(defs[0]) }
      @kinds[key] = kinds(defs[0].body) | (early ? [:unknown] : [])
    end

    def blocked?(n)
      case n
      when Prism::ClassNode then n.constant_path.slice.match?(/\A(?:::)?(?:Range|Comparable|Enumerable|Object|Kernel)\z/) || n.superclass&.slice&.match?(/\A(?:::)?Range\z/)
      when Prism::ModuleNode then n.constant_path.slice.match?(/\A(?:::)?(?:Comparable|Enumerable|Kernel)\z/)
      when Prism::ConstantWriteNode, Prism::ConstantPathNode then n.name == :Range
      when Prism::FlipFlopNode then true
      # パターンの中の Range は、式ではない
      when Prism::RangeNode then !plain?(n) && enclosing(n, Prism::InNode, Prism::StatementsNode).is_a?(Prism::InNode)
      end
    end

    def range(n)
      raise GiveUp if heredocs_in?(n)
      index = (c = @parent[@parent[n]]).is_a?(Prism::CallNode) && INDEXES.include?(c.name) && @parent[n].is_a?(Prism::ArgumentsNode)
      # 添字の `a..b` は、両端が nil なら全部を指す。Hash のキーなら、`nil..nil` のまま
      if index && @nodes.of(Prism::HashNode, Prism::ConstantReadNode, Prism::DefNode).none? { |x| (x.is_a?(Prism::HashNode) || x.is_a?(Prism::ConstantReadNode) && x.name == :Hash || x.is_a?(Prism::DefNode) && INDEXES.include?(x.name)) && !generated?(x) }
        return @edits[n] = -> { "(0..)" } if [n.left, n.right].all? { |e| e.nil? || e.is_a?(Prism::NilNode) }

        @indexed = true
        return @edits[n] = -> { "#{PREFIX}range_at(#{n.left ? value(n.left) : "nil"}, #{n.right ? value(n.right) : "nil"}, #{n.exclude_end?})" }
      end

      @edits[n] = -> { "#{MAKE}(#{n.left ? value(n.left) : "nil"}, #{n.right ? value(n.right) : "nil"}, #{n.exclude_end?})" }
    end

    # その場で使い切るメソッド。Range そのものは返さない
    CONSUMERS = %i[cover? include? member? === to_a max min minmax first last map begin end].freeze

    # 作り直す Range が、どれもその場で使い切られて、ほかの値としては渡らないか
    def used_up?
      return @used_up unless @used_up.nil?

      @used_up = (ranges + made).all? do |n|
        n = @parent[n] while @parent[n].is_a?(Prism::ParenthesesNode) || @parent[n].is_a?(Prism::StatementsNode) && @parent[@parent[n]].is_a?(Prism::ParenthesesNode)
        up = @parent[n]
        # `p x, y` は、値を控えてから表示する形に書き換え済み
        up.is_a?(Prism::LocalVariableWriteNode) && up.name.start_with?("#{PREFIX}shown_") ||
          up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && CONSUMERS.include?(up.name) ||
          up.is_a?(Prism::ArgumentsNode) && (c = @parent[up]).is_a?(Prism::CallNode) &&
            (c.name == :clamp && up.arguments.size == 1 || c.name == :p && c.receiver.nil? && @parent[@parent[c]].is_a?(Prism::ProgramNode))
      end
    end

    def value(n) = "(#{text(n)})"

    def make(n)
      raise GiveUp if heredocs_in?(n) || n.safe_navigation?

      a, b, x = n.arguments.arguments
      @edits[n] = -> { "#{MAKE}(#{value(a)}, #{value(b)}, #{x ? "(#{text(x)}) ? true : false" : "false"})" }
    end

    def use(n)
      case n
      when Prism::ConstantReadNode then constant(n) if n.name == :Range && !(made?(@parent[n]) && @parent[n].receiver.equal?(n))
      when Prism::SplatNode then splat(n) if n.expression
      when Prism::CallNode
        as = n.arguments&.arguments.to_a
        if n.name == :clamp && as.size == 1 && n.receiver && !fixed_value?(as[0])
          raise GiveUp if n.safe_navigation? || n.block || heredocs_in?(n) || as[0].is_a?(Prism::SplatNode)

          @edits[n] = -> { "#{CLAMP}(#{text(n.receiver)}, #{value(as[0])})" }
        elsif %i[overlap? cover?].include?(n.name) && as.size == 1 && n.receiver && !(n.name == :cover? && (generated?(n) || settled?(unwrapped(as[0])) || used_up?))
          raise GiveUp if n.safe_navigation? || n.block || heredocs_in?(n) || as[0].is_a?(Prism::SplatNode)

          (@overlaps ||= []) << n.name
          @edits[n] = -> { "#{PREFIX}range_#{n.name.to_s.chomp("?")}(#{text(n.receiver)}, #{value(as[0])})" }
        elsif %i[dup clone].include?(n.name) && as.empty? && n.block.nil? && n.receiver && !settled?(unwrapped(n.receiver)) && (!generated?(n) || CopyPass::OF.value?(enclosing(n, Prism::DefNode)&.name.to_s))
          # 意味論のクラスは、`dup`・`clone` を定義できない
          # 作り直した Range に、後から足したインスタンス変数は写らない
          raise GiveUp if n.safe_navigation? || heredocs_in?(n) || code.match?(/\binstance_variable_(?:get|defined\?)/n)

          @copied = true
          t = temp
          @edits[n] = -> { "((#{t} = (#{text(n.receiver)})).is_a?(#{NAME}) ? #{t}.#{PREFIX}#{n.name} : #{t}.#{n.name})" }
        elsif n.name == :% && as.size == 1 && !generated?(n) && !settled?(unwrapped(n.receiver)) && !as[0].is_a?(Prism::SplatNode)
          # 意味論のクラスは、`%` を定義できない
          raise GiveUp if n.safe_navigation? || n.block || heredocs_in?(n)

          @steps = true
          t = temp
          by = temp
          @edits[n] = -> { "((#{t} = (#{text(n.receiver)})).is_a?(#{NAME}) ? #{PREFIX}enum_shown(#{t}.step(#{by} = #{value(as[0])}), [#{t}, :%, #{by}]) : #{t} % #{value(as[0])})" }
        end
      end
    end

    def unwrapped(n) = n.is_a?(Prism::ParenthesesNode) && n.body.is_a?(Prism::StatementsNode) && n.body.body.size == 1 ? unwrapped(n.body.body[0]) : n

    # `Range` の定数の、読める使い方
    def constant(n)
      up = @parent[n]
      call = up.is_a?(Prism::ArgumentsNode) ? @parent[up] : up
      if up.is_a?(Prism::WhenNode) then @edits[n] = -> { "Range, #{NAME}" }
      elsif call.is_a?(Prism::CallNode) && up.is_a?(Prism::ArgumentsNode) && %i[is_a? kind_of? instance_of?].include?(call.name) && call.receiver then either(call, call.receiver)
      elsif call.is_a?(Prism::CallNode) && call.receiver.equal?(n) && call.name == :=== then either(call, call.arguments.arguments[0])
      elsif call.is_a?(Prism::CallNode) && %i[== != p puts inspect].include?(call.name) then nil
      else raise GiveUp
      end
    end

    def either(call, v)
      raise GiveUp if call.safe_navigation? || heredocs_in?(call)

      t = temp
      @edits[call] = -> { "((#{t} = (#{text(v)})).is_a?(Range) || #{t}.is_a?(#{NAME}))" }
    end

    # `*r` は `*r.to_a`。意味論は、クラスが定義する to_a を `*` では呼ばない
    def splat(n)
      e = n.expression
      return if e.is_a?(Prism::ArrayNode) || e.is_a?(Prism::RangeNode) && plain?(e)
      return unless @parent[n].is_a?(Prism::ArrayNode) || @parent[n].is_a?(Prism::ArgumentsNode) || (@parent[n].is_a?(Prism::MultiWriteNode) && @parent[n].value.equal?(n))

      @splats = true
      was = @edits[e]
      @edits[e] = -> { "#{PREFIX}range_list(#{was ? instance_exec(&was) : inner(e)})" }
    end

    def library
      extra = IMPLICIT.dup
      extra += WALKS
      extra << :step if @steps
      extra += %i[__sr_dup __sr_clone] if @copied
      extra << :to_a if @splats || @nodes.any?(Prism::ForNode)
      extra << :=== if @nodes.of(Prism::CaseNode, Prism::CallNode).any? { |n| n.is_a?(Prism::CaseNode) || (n.is_a?(Prism::CallNode) && CoreBasePass::PATTERNS.include?(n.name) && n.arguments) }
      extra += %i[== <=>] if equal_asked?
      extra += %i[== <=> eql? hash] if key_asked?
      # 代わりのクラスの中の `==` は、端どうしを比べるもの。クラスに `==` があると、ファイルのクラスが全部ヒープに置かれる
      text = library_class("range_values", extra, {}, dropped + (%i[== eql? hash] - extra))
      text = text.gsub(/return #{PREFIX}enum_shown\((?:to_enum\(:(\w+)\)|Enumerator\.new \{ .*? \} \}), \[[^\]]*\]\) unless block_given\?/) do |t|
        name = ($1 || "step").to_sym
        next t if blockless?(name)

        # 文字列と Symbol を順に渡すだけなら、並べた配列の Enumerator と同じ
        listed = "return to_a.#{name} if !block_given? && !@b.nil? && (@a.is_a?(String) || @a.is_a?(Symbol)) && (@b.is_a?(String) || @b.is_a?(Symbol)); " if %i[each reverse_each].include?(name) && walked?(name)
        "#{listed}#{PREFIX}out_of_model(\"a Range method without a block\") unless block_given?"
      end
      # 自作の Numeric の `<=>` は、数でない値とも比べられるかもしれない
      text = text.gsub(/(@?\b[ab])\.is_a\?\(Numeric\)/) { "(#{%w[Integer Float Rational Complex].map { |c| "#{$1}.is_a?(#{c})" }.join(" || ")})" } if @nodes.grep(Prism::ClassNode).any? { |n| n.superclass&.slice&.match?(/\A(?:::)?Numeric\z/) }
      if code.match?(/\bTime\b/n)
        parts = code.include?("class #{TimePass::NAME}") ? "e.__sr_time_s, e.__sr_time_exact" : "e.to_i, e.nsec"
        text = text.sub("def __sr_key(e) = e") { "def __sr_key(e) = __sr_time?(e) ? [#{parts}] : e" }
      end
      text += "; def __sr_time?(e) = #{code.include?(TimePass::NAME) ? "e.is_a?(#{TimePass::NAME})" : '"#{e.class}" == "Time"'}" if text.include?("__sr_time?")
      text = text.gsub(/\b__sr_succ\?/) { defining(:succ).map { |c| kind_test("@a", c) }.join(" || ").then { |t| t.empty? ? "false" : "(#{t})" } }
      text = text.gsub(/ \|\| __sr_int\?\(e\)/) { defining(:to_int).map { |c| " || (#{kind_test("e", c)} && !e.to_int.nil?)" }.join }
      # 凍っているかを聞くファイルでは、オブジェクトを凍らせる。`dup` は凍っていない Range を作り、`clone` は凍ったままにする
      text = text.sub(/def #{PREFIX}made\b.*?; self/) { |t| t.sub(/self\z/, "self.freeze") } if code.match?(/\b(?:frozen\?|instance_variable_set)/n)
      text += "; def #{PREFIX}range_at(a, b, x) = a.nil? && b.nil? ? (0..) : #{MAKE}(a, b, x)" if @indexed
      @overlaps.to_a.uniq.each do |m|
        text += "; def #{PREFIX}range_#{m.to_s.chomp("?")}(r, q) = (r.is_a?(Range) && q.is_a?(#{NAME}) ? #{NAME}.new(r.begin, r.end, r.exclude_end?) : r).#{m}(q)"
      end
      if @inspected
        text += "; def #{PREFIX}range_inside?(xs, d) = d < 9 && xs.any? { |x| x.is_a?(#{NAME}) || (x.is_a?(Array) && #{PREFIX}range_inside?(x, d + 1)) }; " \
                "def #{PREFIX}range_inspect(v, d) = d < 9 && v.is_a?(Array) && #{PREFIX}range_inside?(v, d) ? \"[\" + v.map { |x| #{PREFIX}range_inspect(x, d + 1) }.join(\", \") + \"]\" : v.inspect"
      end
      @splats ? "#{text}; def #{PREFIX}range_list(v) = v.is_a?(#{NAME}) ? v.to_a : v" : text
    end

    # メソッド name を定義するクラスの名前。文面から決まらなければ断る
    def defining(name)
      defs = @nodes.grep(Prism::DefNode).select { |n| n.name == name }
      other = @nodes.grep(Prism::SymbolNode).any? { |n| n.unescaped == name.to_s && !@parent[n].is_a?(Prism::BlockArgumentNode) }
      raise GiveUp if other || defs.any? { |d| d.receiver || !@parent[@parent[d]].respond_to?(:constant_path) }
      # クラスの定義より先に Range のメソッドが動くと、まだないクラスの名前を読む。後から定義するクラスは、名前で見分ける
      first = (ranges + made).reject { |n| enclosing(n, Prism::DefNode) }.map { |n| n.location.start_offset }.min
      late = first ? defs.map { |d| @parent[@parent[d]] }.select { |c| c.location.start_offset > first } : []
      raise GiveUp unless late.all? { |c| c.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[c]].is_a?(Prism::ProgramNode) } && (late.empty? || !code.match?(/\bClass\.new\b|\bsingleton_class\b|\bdef class\b/n))

      @late = (@late || []) | late.map { |c| c.constant_path.slice }
      defs.map { |d| @parent[@parent[d]].constant_path.slice }.uniq
    end

    # 値 x が、クラス c（とその下のクラス）の値か
    def kind_test(x, c)
      return "#{x}.is_a?(#{c})" unless @late&.include?(c)

      names = [c]
      classes = @nodes.grep(Prism::ClassNode).select { |k| k.superclass }
      names.each { |up| names.concat(classes.select { |k| k.superclass.slice == up }.map { |k| k.constant_path.slice } - names) }
      "(#{names.map { |k| "\"\#{#{x}.class}\" == #{k.dump}" }.join(" || ")})"
    end

    # Range かもしれない値を文字列にするところ。書き換えないところ（`&:to_s` や join）で文字列にすると、意味論の対象外で止まる
    def text_use(n)
      case n
      when Prism::EmbeddedStatementsNode
        x = n.statements&.body.to_a
        texted(x[0], TEXT) if x.size == 1 && !settled?(x[0])
      when Prism::CallNode
        if n.name == :to_s && n.receiver && n.arguments.nil? && n.block.nil? && !settled?(n.receiver)
          return if n.safe_navigation? || heredocs_in?(n) || n.receiver.is_a?(Prism::SelfNode)

          @edits[n] = -> { "#{TEXT}(#{text(n.receiver)}).to_s" }
        elsif n.name == :inspect && n.receiver && n.arguments.nil? && n.block.nil? && !n.receiver.is_a?(Prism::SelfNode) && !settled?(n.receiver) && !generated?(n)
          return if n.safe_navigation? || heredocs_in?(n)

          # 意味論の Array#inspect は、要素のオブジェクトの inspect を呼ばない
          @inspected = true
          @edits[n] = -> { "#{PREFIX}range_inspect(#{text(n.receiver)}, 0)" }
        elsif %i[puts print].include?(n.name) && (n.receiver.nil? || n.receiver.is_a?(Prism::GlobalVariableReadNode))
          n.arguments&.arguments.to_a.each { |a| texted(a, TEXT) unless settled?(a) }
        end
      end
    end

    def texted(n, fn)
      return if [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode, Prism::BlockArgumentNode].any? { n.is_a?(_1) } || heredocs_in?(n) || !value_expression?(n)

      was = @edits[n]
      @edits[n] = -> { "#{fn}((#{was ? instance_exec(&was) : inner(n)}))" }
    end

    # 括弧で包める式だけ
    def value_expression?(n) = [Prism::CallNode, Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode, Prism::ConstantReadNode, Prism::RangeNode, Prism::ParenthesesNode].any? { n.is_a?(_1) }

    # Range かもしれない値を `==` で比べうるか。入れないときに比べると、意味論の対象外（同一性の比較）で止まる
    def equal_asked?
      @nodes.any? do |n|
        next n.is_a?(Prism::CaseNode) && n.conditions.any? { |w| w.is_a?(Prism::WhenNode) && w.conditions.any? { |c| !settled?(c) } } unless n.is_a?(Prism::CallNode) && n.receiver

        as = n.arguments&.arguments.to_a
        %i[== !=].include?(n.name) ? as.size == 1 && !settled?(n.receiver) && !settled?(as[0]) : EQUAL_ONLY.include?(n.name) && as.any? { |a| !settled?(a) }
      end
    end

    # Range かもしれない値を Hash のキーと同じに比べうるか。Hash のキーは、入れないと別のキーになるので、広めに調べる
    def key_asked?
      @nodes.of(Prism::HashNode, Prism::IndexOrWriteNode, Prism::IndexOperatorWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode, Prism::CallNode).any? do |n|
        case n
        when Prism::HashNode then n.elements.any? { |e| !e.is_a?(Prism::AssocNode) || !settled?(e.key) }
        when Prism::IndexOrWriteNode, Prism::IndexOperatorWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode then n.arguments&.arguments.to_a.any? { |a| !settled?(a) }
        when Prism::CallNode
          as = n.arguments&.arguments.to_a
          next true if (COMPARES - EQUAL_ONLY).include?(n.name) && n.receiver && !(as.any? && as.all? { |a| settled?(a) && !a.is_a?(Prism::ArrayNode) })

          %i[[]= store].include?(n.name) && !settled?(as[0])
        end
      end
    end

    def blockless?(name) = @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| n.is_a?(Prism::CallNode) && (n.name == name || name == :step && n.name == :% && !generated?(n)) && n.receiver && n.block.nil? && !settled?(unwrapped(n.receiver)) || n.is_a?(Prism::SymbolNode) && n.unescaped == name.to_s }

    # ブロックなしの `r.each` などを、すぐに回すところにだけ書いたファイルか（size や inspect は、配列の Enumerator と違う）
    def walked?(name)
      @nodes.grep(Prism::SymbolNode).none? { |n| n.unescaped == name.to_s } &&
        @nodes.grep(Prism::CallNode).select { |n| n.name == name && n.receiver && n.block.nil? && !generated?(n) }.all? do |n|
          at = n
          at = @parent[at] while @parent[at].is_a?(Prism::ParenthesesNode) || @parent[at].is_a?(Prism::StatementsNode) && @parent[@parent[at]].is_a?(Prism::ParenthesesNode) && @parent[at].body.last.equal?(at)
          # LacksPass は `x.each.to_a` を `(t = x.each; __sr_lacks_1(t, …); t.to_a)` にする
          up = @parent[at]
          next walks?(at) unless up.is_a?(Prism::LocalVariableWriteNode) && up.name.start_with?(PREFIX)

          @nodes.grep(Prism::LocalVariableReadNode).select { |v| v.name == up.name }.all? { |v| walks?(v) || (c = @parent[@parent[v]]).is_a?(Prism::CallNode) && c.name.start_with?("#{PREFIX}lacks") }
        end
    end

    def walks?(n) = (up = @parent[n]).is_a?(Prism::CallNode) && up.receiver.equal?(n) && WALKERS.include?(up.name)

    # Range にも、Range の入った配列にもならない式
    def settled?(n)
      return n.elements.all? { |e| settled?(e) } if n.is_a?(Prism::ArrayNode)
      return true if n.is_a?(Prism::RangeNode) && plain?(n) || n.is_a?(Prism::RegularExpressionNode) || n.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.name)
      return true if n.is_a?(Prism::CallNode) && %i[size length count class name inspect to_s to_i nil? ! equal? is_a? join frozen? message].include?(n.name)

      ks = kinds(n)
      !ks.include?(:unknown) && ks.any?
    end

    # 文面に名前があっても、Range のものとは限らないので、いつも入れなくてよいもの
    def dropped = names_written.include?(:===) || @nodes.any?(Prism::CaseNode) ? [] : [:===]
  end

  # 代わりのクラスのメソッドが返す Enumerator を読めないファイルのための、ブロックなしの呼び出しを対象外で止める RangeValuePass
  class BlockRangePass < RangeValuePass
    private

    def blockless?(_name) = false
  end
end
