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
    INDEXES = %i[slice slice! byteslice []=].freeze
    HIDDEN = /\b(?:instance_methods?|public_methods|(?<!["'])methods|method_defined\?|respond_to_missing\?|define_method|method_missing|class_eval|instance_variables|superclass|ancestors|Marshal|ObjectSpace|prepend|refine|
                    BasicObject|Date|DateTime|full_message|to_enum|enum_for|coerce)(?!\w)/xn

    # そのまま読めても、意味論の Range にならない値で止まりそうなファイルか（harness/ast.rb の read_first）
    def self.better?(source) = source.b.match?(/\.\.|\bRange\b/n) && new(source, Prism.parse(source).value, nil).stops?

    def stops?
      @kinds = {}
      (ranges.map { |n| [n.left, n.right] } + made.map { |n| n.arguments.arguments[0, 2] }).any? { |a, b| odd?(a, b) }
    end

    private

    def ranges = @ranges ||= @nodes.grep(Prism::RangeNode).reject { |n| plain?(n) }

    def made = @made ||= @nodes.select { |n| made?(n) }

    def plan
      return unless stops?
      raise GiveUp if code.match?(HIDDEN) || @nodes.any? { |n| blocked?(n) }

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
      return true if ks == [[:nil], [:nil]] || ks.flatten.intersect?(%i[object text])

      ks.flatten.include?(:unknown) && code.match?(/\bdef succ\b|\bdef <=>|\+["']|\bString\.new\b|\bTime\b/n)
    end

    # 式の値になりうるものの種類
    def kinds(n)
      case n
      when nil, Prism::NilNode then [:nil]
      when Prism::IntegerNode, Prism::FloatNode then [:num]
      when Prism::StringNode, Prism::InterpolatedStringNode then [:string]
      when Prism::SymbolNode, Prism::TrueNode, Prism::FalseNode, Prism::RationalNode, Prism::InterpolatedSymbolNode then [:object]
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) ? kinds(n.body.body.last) : [:unknown]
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
      writes = @nodes.select { |w| (w.is_a?(Prism::LocalVariableWriteNode) || w.is_a?(Prism::InstanceVariableWriteNode) || w.is_a?(Prism::GlobalVariableWriteNode) || w.is_a?(Prism::ConstantWriteNode)) && w.name == name }
      found = writes.flat_map { |w| kinds(w.value) }.uniq
      found |= [:unknown] if writes.empty? || @nodes.any? { |w| (w.is_a?(Prism::RequiredParameterNode) || w.is_a?(Prism::OptionalParameterNode) || w.is_a?(Prism::LocalVariableTargetNode)) && w.name == name }
      @kinds[name] = found
    end

    def called(n)
      r = n.receiver
      if r.is_a?(Prism::ConstantReadNode)
        return [:text] if r.name == :String && n.name == :new
        return [:object] if n.name == :new && @nodes.any? { |c| c.is_a?(Prism::ClassNode) && c.name == r.name } || r.name == :Time
      end
      return kinds(r) == [:num] ? [:num] : [:unknown] if %i[-@].include?(n.name)
      return [:text] if %i[+@ dup].include?(n.name) && n.arguments.nil? && kinds(r).intersect?(%i[string text])
      return [:object] if %i[== != < > <= >= ! nil?].include?(n.name)
      return [:num] if %i[+ - * size length to_i].include?(n.name) && r && (n.arguments&.arguments.to_a + [r]).all? { |a| kinds(a) == [:num] }

      [:unknown]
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
      # 添字の `nil..nil` は、全部を指す
      return @edits[n] = -> { "(0..)" } if kinds(n.left) == [:nil] && kinds(n.right) == [:nil] && (c = @parent[@parent[n]]).is_a?(Prism::CallNode) && INDEXES.include?(c.name) && @parent[n].is_a?(Prism::ArgumentsNode)

      @edits[n] = -> { "#{MAKE}(#{n.left ? value(n.left) : "nil"}, #{n.right ? value(n.right) : "nil"}, #{n.exclude_end?})" }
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
        elsif n.name == :overlap? && as.size == 1 && n.receiver
          raise GiveUp if n.safe_navigation? || n.block || heredocs_in?(n) || as[0].is_a?(Prism::SplatNode)

          @overlaps = true
          @edits[n] = -> { "#{PREFIX}range_overlap(#{text(n.receiver)}, #{value(as[0])})" }
        elsif n.name == :% && as.size == 1 && !settled?(unwrapped(n.receiver)) && !as[0].is_a?(Prism::SplatNode)
          # 意味論のクラスは、`%` を定義できない
          raise GiveUp if n.safe_navigation? || n.block || heredocs_in?(n)

          @steps = true
          t = temp
          @edits[n] = -> { "((#{t} = (#{text(n.receiver)})).is_a?(#{NAME}) ? #{t}.step(#{text(as[0])}) : #{t} % #{value(as[0])})" }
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
      extra << :to_a if @splats || @nodes.any? { |n| n.is_a?(Prism::ForNode) }
      extra << :=== if @nodes.any? { |n| n.is_a?(Prism::CaseNode) || (n.is_a?(Prism::CallNode) && CoreBasePass::PATTERNS.include?(n.name) && n.arguments) }
      extra += %i[== <=>] if equal_asked?
      extra += %i[== <=> eql? hash] if key_asked?
      # 代わりのクラスの中の `==` は、端どうしを比べるもの。クラスに `==` があると、ファイルのクラスが全部ヒープに置かれる
      text = library_class("range_values", extra, {}, dropped + (%i[== eql? hash] - extra))
      text = text.gsub(/return (?:to_enum\(:(\w+)\)|Enumerator\.new \{ .*? \} \}) unless block_given\?/) { |t| blockless?(($1 || "step").to_sym) ? t : "#{PREFIX}out_of_model(\"a Range method without a block\") unless block_given?" }
      text += "; def __sr_time?(e) = #{code.include?(TimePass::NAME) ? "e.is_a?(#{TimePass::NAME})" : '"#{e.class}" == "Time"'}" if text.include?("__sr_time?")
      text = text.gsub(/\b__sr_succ\?/) { defining(:succ).map { |c| "@a.is_a?(#{c})" }.join(" || ").then { |t| t.empty? ? "false" : "(#{t})" } }
      text = text.gsub(/ \|\| __sr_int\?\(e\)/) { defining(:to_int).map { |c| " || (e.is_a?(#{c}) && !e.to_int.nil?)" }.join }
      # `dup` は凍っていない Range を作るが、`clone` は凍ったままにする
      text = text.sub(/def frozen\? = true/) { "def frozen? = #{PREFIX}out_of_model(\"frozen? of a copied Range\")" } if code.match?(/\bdup\b/)
      text += "; def #{PREFIX}range_overlap(r, q) = (r.is_a?(Range) && q.is_a?(#{NAME}) ? #{NAME}.new(r.begin, r.end, r.exclude_end?) : r).overlap?(q)" if @overlaps
      @splats ? "#{text}; def #{PREFIX}range_list(v) = v.is_a?(#{NAME}) ? v.to_a : v" : text
    end

    # メソッド name を定義するクラスの名前。文面から決まらなければ断る
    def defining(name)
      defs = @nodes.select { |n| n.is_a?(Prism::DefNode) && n.name == name }
      other = @nodes.any? { |n| n.is_a?(Prism::SymbolNode) && n.unescaped == name.to_s && !@parent[n].is_a?(Prism::BlockArgumentNode) }
      raise GiveUp if other || defs.any? { |d| d.receiver || !@parent[@parent[d]].respond_to?(:constant_path) }
      # クラスの定義より先に Range のメソッドが動くと、まだないクラスの名前を読む
      first = (ranges + made).reject { |n| enclosing(n, Prism::DefNode) }.map { |n| n.location.start_offset }.min
      raise GiveUp if first && defs.any? { |d| @parent[@parent[d]].location.start_offset > first }

      defs.map { |d| @parent[@parent[d]].constant_path.slice }.uniq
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
      @nodes.any? do |n|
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

    def blockless?(name) = @nodes.any? { |n| n.is_a?(Prism::CallNode) && (n.name == name || name == :step && n.name == :%) && n.receiver && n.block.nil? || n.is_a?(Prism::SymbolNode) && n.unescaped == name.to_s }

    # Range にも、Range の入った配列にもならない式
    def settled?(n)
      return n.elements.all? { |e| settled?(e) } if n.is_a?(Prism::ArrayNode)
      return true if n.is_a?(Prism::RangeNode) && plain?(n) || n.is_a?(Prism::RegularExpressionNode) || n.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.name)
      return true if n.is_a?(Prism::CallNode) && %i[size length count class name inspect to_s to_i nil? ! equal? is_a? join frozen? message].include?(n.name)

      ks = kinds(n)
      !ks.include?(:unknown) && ks.any?
    end

    # 文面に名前があっても、Range のものとは限らないので、いつも入れなくてよいもの
    def dropped = names_written.include?(:===) || @nodes.any? { |n| n.is_a?(Prism::CaseNode) } ? [] : [:===]
  end
end
