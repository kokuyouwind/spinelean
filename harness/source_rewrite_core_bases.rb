# frozen_string_literal: true

require_relative "source_rewrite_libraries"

module SourceRewrite
  # 組み込みのクラスの代わりに親にするクラスの文面
  module LibraryClass
    # 値を `==` で比べるもの
    COMPARES = %i[include? member? index find_index rindex delete count uniq tally - & | assoc rassoc key value? has_value? eql? difference union intersection intersect? group_by to_set hash].freeze
    # そのうち `eql?` と `hash` も使わないもの
    EQUAL_ONLY = %i[include? member? index find_index rindex delete count assoc rassoc value? has_value?].freeze

    private

    # harness/library_sources/ の lib から、ファイルに名前の出てくるメソッドと、extra と、それらが呼ぶメソッドを取り出す。
    # own は、置き換えるメソッドの文面、drop は入れないメソッド
    def library_class(lib, extra, own = {}, drop = [])
      head, defs = LibraryPass.source(lib)
      defs = defs.merge(own.transform_values { |t| Prism.parse(t).value.statements.body[0] }).except(*drop)
      queue = defs.keys & (names_written + extra)
      all = queue.dup
      while (m = queue.pop)
        more = (descendants(defs[m]).grep(Prism::CallNode).map(&:name) & defs.keys) - all
        all.concat(more)
        queue.concat(more)
      end
      "#{head}; #{defs.slice(*defs.keys & all).values.map { |d| LibraryPass.one_line(d.slice) }.join("; ")}; end"
    end

    def names_written = @nodes.filter_map { |n| n.is_a?(Prism::CallNode) || n.is_a?(Prism::DefNode) ? n.name : (n.unescaped.b.to_sym if n.is_a?(Prism::SymbolNode)) }

    def compared? = @compared ||= @nodes.of(Prism::CallNode, Prism::HashNode, Prism::CaseNode).any? { |n| (n.is_a?(Prism::CallNode) && (COMPARES + %i[== !=]).include?(n.name)) || n.is_a?(Prism::HashNode) || n.is_a?(Prism::CaseNode) }

    # 値を Hash のキーと同じに比べうるか
    def keyed? = @nodes.of(Prism::CallNode, Prism::HashNode).any? { |n| (n.is_a?(Prism::CallNode) && (COMPARES - EQUAL_ONLY).include?(n.name)) || (n.is_a?(Prism::HashNode) && !n.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) }) }
  end

  # `class R < Range` と `class N < Numeric`（docs/decisions/2026-12-24-core-bases.md）。
  #
  #   class Money < Numeric; …; end       class Numeric__sr_base; include Comparable; …; end; class Money < Numeric__sr_base; …; end
  #   x.is_a?(Numeric)                    ((t = x).is_a?(Numeric) || t.is_a?(Numeric__sr_base))
  #
  # 親の代わりのクラスは spinelean の Ruby で書いてある（harness/library_sources/core_*.rb）。`super` もそのまま届く。
  # 本物の Range や Numeric の値だけを受け取る組み込みのメソッドには、子クラスの値が渡ったら意味論の対象外で止まる印をつける。
  class CoreBasePass < Pass
    include Prelude
    include LibraryClass

    BASES = { Range: "core_range", Numeric: "core_numeric" }.freeze
    # 文面に名前がなくても、組み込みの操作が呼ぶもの
    IMPLICIT = { Range: %i[include initialize __sr_range each to_a to_s inspect], Numeric: %i[include <=>] }.freeze
    # 子クラスが each を定義し直したとき、その each を通して要素を並べるもの
    OWN_EACH = {
      to_a: "def to_a; raise(RangeError, \"cannot convert endless range to an array\") if @__sr_range.end.nil?; a = []; self.each { |v| a << v }; a; end",
      entries: "def entries; a = []; self.each { |v| a << v }; a; end",
      first: "def first(*n) = n.empty? ? @__sr_range.first : __sr_out_of_model(\"first(n) of a subclass of Range with its own each\")",
      last: "def last(*n) = n.empty? ? @__sr_range.last : self.to_a.last(*n)",
      sum: "def sum(x = 0, &b); return @__sr_range.sum(x) if b.nil? && @__sr_range.begin.is_a?(Integer) && @__sr_range.end.is_a?(Integer); self.each { |v| x += b.nil? ? v : b.call(v) }; x; end",
      min: "def min(*n, &b) = b.nil? && n.empty? ? @__sr_range.min : __sr_out_of_model(\"min(n) of a subclass of Range with its own each\")",
      max: "def max(*n, &b) = b.nil? && n.empty? ? @__sr_range.max : __sr_out_of_model(\"max(n) of a subclass of Range with its own each\")"
    }.freeze
    # メソッドの一覧や上のクラスを見るもの、写すもの、開き直すもの
    HIDDEN = /\b(?:instance_methods?|public_methods|methods|method_defined\?|respond_to\?|respond_to_missing\?|(?<!undefined )method|public_method|define_method|method_missing|class_eval|instance_eval|instance_exec|instance_variables|superclass|ancestors|allocate|Marshal|ObjectSpace|undef|undef_method|remove_method|prepend|refine|BasicObject|full_message|pack|to_enum|enum_for|lazy|initialize_copy|coerce|to_int)(?!\w)/n
    # Range を引数に取るもの。`[]` は添字のほか、Proc と Hash のものもある
    TAKES_RANGE = %i[[] []= slice slice! byteslice fill values_at rand random_number clamp cover?].freeze
    # 値を `===` の左辺にするもの
    PATTERNS = %i[=== grep grep_v any? all? none? one? slice_before slice_after].freeze
    # 引数が Numeric のクラスの値かを見て、変換するもの
    CONVERTS = %i[Rational Complex Integer format sprintf printf rand sleep].freeze

    # 組み込みの数が左にあれば、右の値の coerce を呼ぶもの
    ARITHMETIC = %i[+ - * / % ** < > <= >= <=> div modulo divmod fdiv quo pow remainder].freeze
    # 受け手と引数を `<=>` で比べるもの
    BOUNDS = %i[between? clamp].freeze
    # 数を、整数や Float に変換して使うもの
    TAKES_NUMBER = %i[[] []= first last take drop rotate rotate! << >> & | ^ ljust rjust center round floor ceil truncate digits insert delete_at at fetch sample shuffle combination permutation
                      each_slice each_cons step upto downto chr dig values_at slice slice! fill cycle clamp gcd lcm bit_length new to_s to_i rationalize].freeze
    # 要素どうしを、数と比べるか足すもの
    MIXES = %i[sum sort sort! min max minmax inject reduce].freeze

    private

    def plan
      subs = @nodes.grep(Prism::ClassNode).select { |n| n.superclass.is_a?(Prism::ConstantReadNode) && BASES.key?(n.superclass.name) }
      return if subs.empty?
      raise GiveUp if code.match?(HIDDEN) || @nodes.any? { |n| opened?(n) || (n.is_a?(Prism::DefNode) && HOOKS.include?(n.name)) }

      @guards = {}
      @marked = {}.compare_by_identity
      @used = subs.map { _1.superclass.name }.uniq
      subs.each { |c| k = c.superclass; @edits[k] = -> { base(k.name) } }
      @nodes.each { |n| constant_use(n) }
      ranges if @used.include?(:Range)
      numbers if @used.include?(:Numeric)
      prepend_definitions { "#{[*@guards.values, *@used.map { |k| source(k) }].join("; ")};" }
    end

    def base(k) = "#{k}#{PREFIX}base"

    # 組み込みのクラスを開くか、同じ名前の定数を作る
    def opened?(n)
      case n
      when Prism::ClassNode, Prism::ModuleNode then BASES.key?(n.constant_path.slice.split("::").last.to_sym) || %w[Comparable Enumerable Object Kernel Integer Float].include?(n.constant_path.slice)
      when Prism::ConstantWriteNode then BASES.key?(n.name)
      when Prism::ConstantPathNode then BASES.key?(n.name)
      else false
      end
    end

    # 名前の出てくるメソッドと、それが呼ぶメソッド
    def source(k)
      extra = IMPLICIT[k].dup
      extra << :== if k == :Range && compared?
      extra += %i[== eql? hash] if k == :Range && keyed?
      own = k == :Range && @nodes.grep(Prism::DefNode).any? { |n| n.name == :each && n.receiver.nil? }
      library_class(BASES[k], extra, own ? OWN_EACH : {})
    end

    # `Range` と `Numeric` の定数の、読める使い方
    def constant_use(n)
      return unless n.is_a?(Prism::ConstantReadNode) && @used.include?(n.name) && !@edits.key?(n)

      up = @parent[n]
      call = up.is_a?(Prism::ArgumentsNode) ? @parent[up] : up
      if up.is_a?(Prism::WhenNode) then @edits[n] = -> { "#{n.name}, #{base(n.name)}" }
      elsif call.is_a?(Prism::CallNode) && up.is_a?(Prism::ArgumentsNode) && %i[is_a? kind_of?].include?(call.name) && call.receiver && !heredocs_in?(call)
        either(call, call.receiver) { |t| ["#{t}.is_a?(#{n.name})", "#{t}.is_a?(#{base(n.name)})"] }
      elsif call.is_a?(Prism::CallNode) && call.receiver.equal?(n) && call.name == :=== && !heredocs_in?(call)
        either(call, call.arguments.arguments[0]) { |t| ["#{t}.is_a?(#{n.name})", "#{t}.is_a?(#{base(n.name)})"] }
      elsif call.is_a?(Prism::CallNode) && call.receiver.equal?(n) && call.name == :new && n.name == :Range then nil
      elsif call.is_a?(Prism::CallNode) && (%i[< <=].include?(call.name) ? under?(call.receiver, n.name) : call.name == :include? && listed?(call.receiver, n.name))
        @edits[call] = -> { "true" }
      elsif call.is_a?(Prism::CallNode) && call.name == :instance_of? then nil
      elsif shown?(n) then nil
      else raise GiveUp
      end
    end

    # `(Numeric).inspect` のように、名前を表示するだけか
    def shown?(n)
      up = @parent[n]
      (n = @parent[up]) && up = @parent[n] while up.is_a?(Prism::StatementsNode) && up.body.size == 1 && @parent[up].is_a?(Prism::ParenthesesNode)
      up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[inspect to_s name].include?(up.name) && up.arguments.nil?
    end

    # c が、name を継承すると書いたクラスの名前か
    def under?(c, name) = c.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ClassNode).any? { |k| k.superclass.is_a?(Prism::ConstantReadNode) && k.superclass.name == name && k.name == c.name }

    # `C.ancestors` か
    def listed?(r, name) = r.is_a?(Prism::CallNode) && r.name == :ancestors && r.arguments.nil? && r.block.nil? && !method_names.include?(:ancestors) && under?(r.receiver, name)

    def either(call, value)
      raise GiveUp if call.safe_navigation?

      t = temp
      @edits[call] = lambda do
        a, b = yield(t)
        "(#{t} = (#{text(value)}); #{a} || #{b})"
      end
    end

    # --- 組み込みのメソッドに渡る値 ---

    # 引数に、kind の子クラスの値なら止まる印をつける
    def checked(n, kind) = checked_values(n.is_a?(Prism::CallNode) ? n.arguments&.arguments || [] : [n], kind)

    def checked_values(as, kind)
      as.each do |a|
        next if fixed_value?(a) || literal?(a)
        raise GiveUp if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) || heredocs_in?(a)
        next if @marked[a]&.include?(kind)

        fn = "#{PREFIX}not_#{kind.downcase}"
        @guards[fn] = "def #{fn}(v) = v.is_a?(#{base(kind)}) ? #{PREFIX}out_of_model(\"a subclass of #{kind} passed to a built-in method\") : v"
        was = @edits[a]
        (@marked[a] ||= []) << kind
        @edits[a] = -> { "#{fn}(#{was ? instance_exec(&was) : inner(a)})" }
      end
    end

    def literal?(a) = [Prism::RangeNode, Prism::ArrayNode, Prism::HashNode, Prism::InterpolatedStringNode, Prism::LambdaNode].any? { a.is_a?(_1) }

    def ranges
      real = @nodes.of(Prism::RangeNode, Prism::ConstantReadNode).any? { |n| n.is_a?(Prism::RangeNode) || (n.is_a?(Prism::ConstantReadNode) && n.name == :Range && @parent[n].is_a?(Prism::CallNode)) }
      raise GiveUp if @nodes.any? { |n| pattern?(n) }

      @nodes.each do |n|
        raise GiveUp if [Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode].any? { n.is_a?(_1) } && n.arguments&.arguments&.any? { !fixed_value?(_1) }
        splatted(n) if n.is_a?(Prism::SplatNode) && n.expression
        # 本物の Range と同じキーになる
        checked(n.key, :Range) if real && n.is_a?(Prism::AssocNode) && !n.key.is_a?(Prism::SymbolNode) && @parent[n].is_a?(Prism::HashNode)
        next unless n.is_a?(Prism::CallNode)

        checked(n, :Range) if TAKES_RANGE.include?(n.name)
        # `(1..3) == r` は、本物の Range の `==` が子クラスの値も比べる
        raise GiveUp if real && COMPARES.include?(n.name) && !(n.receiver.is_a?(Prism::RangeNode) || (%i[include? member? count].include?(n.name) && n.arguments.nil?)) && n.arguments
        next unless real && %i[== !=].include?(n.name) && n.arguments

        checked(n, :Range) unless plain_left?(n.receiver)
      end
    end

    # `*r` は `*r.to_a`。意味論は、クラスが定義する to_a を `*` では呼ばない
    def splatted(n)
      e = n.expression
      return unless @parent[n].is_a?(Prism::ArrayNode) || @parent[n].is_a?(Prism::ArgumentsNode) || (@parent[n].is_a?(Prism::MultiWriteNode) && @parent[n].value.equal?(n))
      return if literal?(e)

      fn = "#{PREFIX}splat_range"
      @guards[fn] = "def #{fn}(v) = v.is_a?(#{base(:Range)}) ? v.to_a : v"
      was = @edits[e]
      @edits[e] = -> { "#{fn}(#{was ? instance_exec(&was) : inner(e)})" }
    end

    def plain_left?(r) = fixed_value?(r)

    # `case x when r` の r が Range の子クラスの値かもしれないか（意味論は、クラスが定義する `===` を持たない）
    def pattern?(n)
      as = if n.is_a?(Prism::WhenNode) then n.conditions
           elsif n.is_a?(Prism::CallNode) && PATTERNS.include?(n.name) then n.name == :=== ? [n.receiver] : n.arguments&.arguments || []
           else return n.is_a?(Prism::InNode)
           end
      as.any? { |a| !(fixed_value?(a) || a.is_a?(Prism::ConstantReadNode) || a.is_a?(Prism::RangeNode) || a.is_a?(Prism::RegularExpressionNode)) }
    end

    # `1 + m` は `m.coerce(1)` を呼ぶ。意味論は coerce を呼ばないので、左が本物の数で右が子クラスの値なら止める
    def arithmetic(n)
      return unless (ARITHMETIC + BOUNDS).include?(n.name) && n.receiver && !n.receiver.is_a?(Prism::SelfNode)

      as = (n.arguments&.arguments || []).reject { |a| fixed_value?(a) }
      return if as.empty? || (ARITHMETIC.include?(n.name) && n.arguments.arguments.size != 1)
      raise GiveUp if as.any?(Prism::SplatNode) || heredocs_in?(n) || n.safe_navigation?

      fn = "#{PREFIX}operand"
      @guards[fn] = "def #{fn}(l, r) = l.is_a?(Numeric) && r.is_a?(#{base(:Numeric)}) ? #{PREFIX}out_of_model(\"coerce of a subclass of Numeric\") : r"
      t = temp
      left = n.receiver
      lw = @edits[left]
      as.each do |right|
        rw = @edits[right]
        (@marked[right] ||= []) << :Numeric
        @edits[right] = -> { "#{fn}(#{t}, #{rw ? instance_exec(&rw) : inner(right)})" }
      end
      @edits[left] = -> { "(#{t} = (#{lw ? instance_exec(&lw) : inner(left)}))" }
    end

    # `Float(m)` と `Math.sqrt(m)` は `m.to_f` を使う
    def floats(n)
      (n.arguments&.arguments || []).each do |a|
        next if fixed_value?(a) || a.is_a?(Prism::KeywordHashNode)
        raise GiveUp if a.is_a?(Prism::SplatNode) || heredocs_in?(a)

        @guards["float"] = "def #{PREFIX}as_float(v) = v.is_a?(#{base(:Numeric)}) ? #{PREFIX}float_of(v.to_f) : v; " \
                           "def #{PREFIX}float_of(f) = f.is_a?(Float) ? f : #{PREFIX}out_of_model(\"to_f of a subclass of Numeric that does not return a Float\")"
        was = @edits[a]
        @edits[a] = -> { "#{PREFIX}as_float(#{was ? instance_exec(&was) : inner(a)})" }
      end
    end

    # `[1, m].max` なども、数と子クラスの値を比べると coerce を呼ぶ
    def mixes(n)
      return unless MIXES.include?(n.name) && n.receiver
      return if n.block.is_a?(Prism::BlockNode) && n.name != :sum
      raise GiveUp if n.safe_navigation? || heredocs_in?(n) || !%i[sort sort! min max minmax].include?(n.name)

      fn = "#{PREFIX}not_mixed"
      @guards[fn] = "def #{fn}(v) = v.is_a?(Array) && v.any? { |x| x.is_a?(Numeric) } && v.any? { |x| x.is_a?(#{base(:Numeric)}) } ? #{PREFIX}out_of_model(\"coerce of a subclass of Numeric\") : v"
      left = n.receiver
      left = left.body.body[0] while left.is_a?(Prism::ParenthesesNode) && left.body.is_a?(Prism::StatementsNode) && left.body.body.size == 1
      was = @edits[left]
      if left.is_a?(Prism::ArrayNode) && !left.elements.empty? && left.elements.none?(Prism::SplatNode) && was.nil? && n.arguments.nil?
        # `[a, b].min` は、変数に入れた配列の min と違う順に比べるので、配列のリテラルのまま残す
        ts = left.elements.map { temp }
        return @edits[left] = lambda do
          es = left.elements.each_with_index.map { |e, i| "#{ts[i]} = (#{text(e)})" }
          "[#{[*es[0..-2], "(#{es[-1]}; #{fn}([#{ts.join(", ")}]); #{ts[-1]})"].join(", ")}]"
        end
      end
      @edits[left] = -> { "#{fn}(#{was ? instance_exec(&was) : inner(left)})" }
    end

    def numbers
      @nodes.of(Prism::CallNode, Prism::RangeNode).each do |n|
        case n
        when Prism::CallNode
          math = n.receiver.is_a?(Prism::ConstantReadNode) && %i[Time Random].include?(n.receiver.name)
          floats(n) if (n.receiver.nil? && n.name == :Float) || (n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Math)
          checked(n, :Numeric) if math || (n.receiver.nil? && CONVERTS.include?(n.name))
          arithmetic(n)
          checked(n, :Numeric) if TAKES_NUMBER.include?(n.name) && !(n.name == :new && !(n.receiver.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(n.receiver.name)))
          mixes(n)
          raise GiveUp if n.name == :% && (n.receiver.is_a?(Prism::StringNode) || n.receiver.is_a?(Prism::InterpolatedStringNode))
        # Numeric の値の Range は、`include?` などの動きが違う
        when Prism::RangeNode then checked_values([n.left, n.right].compact, :Numeric)
        end
      end
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |n| %i[hash eql?].include?(n.name) }

      members if @nodes.grep(Prism::RangeNode).any?
    end

    # 数の Range に入るかを調べるもの。CRuby は子クラスの値の coerce を呼ぶ（Numeric#coerce は TypeError になりうる）
    def members
      @nodes.of(Prism::CallNode, Prism::CaseNode, Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode).each do |n|
        case n
        when Prism::CallNode
          as = n.arguments&.arguments || []
          raise GiveUp if PATTERNS.include?(n.name) && n.name != :=== && as.any?
          next unless %i[=== cover? include? member?].include?(n.name) && as.size == 1 && !n.receiver.is_a?(Prism::ArrayNode) && !n.receiver.is_a?(Prism::ConstantReadNode)

          @edits.key?(as[0]) || as[0].is_a?(Prism::RangeNode) ? raise(GiveUp) : checked_values(as, :Numeric)
        when Prism::CaseNode then checked_values([n.predicate], :Numeric) if n.predicate && !@edits.key?(n.predicate)
        else raise GiveUp if descendants(n).any?(Prism::RangeNode)
        end
      end
    end
  end
end
