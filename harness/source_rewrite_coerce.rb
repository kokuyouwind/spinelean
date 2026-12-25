# frozen_string_literal: true

module SourceRewrite
  # ふつうのクラスに書いた `coerce`（docs/decisions/2026-12-24-implicit-conversions-2.md）。
  #
  # `3 * m` は、m が数でなければ `m.coerce(3)` を呼び、返った2つの値で計算し直す。意味論の数の演算子はファイルのメソッドを呼ばないので、
  # メソッドの名前を __sr_coerce に変え、数が左辺になりうる演算子を関数にする。
  #
  #   3 * m  →  __sr_num_times(3, m)     # 3 が数で、m が coerce を持てば、m.__sr_coerce(3) の2つの値で計算し直す
  #
  # 中で数の演算子を呼ぶ操作（sum・sort・Range の ===・step など）があれば、ファイルを書き換えない。
  class CoercePass < Pass
    include Prelude

    NAME = "#{PREFIX}coerce"
    NUM = "#{PREFIX}num"
    # 演算子 => 関数の名前の終わり・左辺がそのクラスなら coerce を呼ぶ、数のクラス
    REAL = %w[Integer Float Rational].freeze
    OPERATORS = { :+ => "plus", :- => "minus", :* => "times", :/ => "divide", :% => "modulo", :** => "power" }.to_h { |op, n| [op, [n, op == :% ? REAL : REAL + %w[Complex]]] }
                .merge({ :& => "and", :| => "or", :^ => "xor" }.to_h { |op, n| [op, [n, %w[Integer]]] })
                .merge({ :< => "lt", :<= => "le", :> => "gt", :>= => "ge", :<=> => "cmp" }.to_h { |op, n| [op, [n, REAL]] }).freeze
    # 中で coerce を呼びうるが、書き出していないもの
    HIDDEN = %i[sum divmod div modulo remainder fdiv quo pow step clamp between? cover? include? member? === sort sort! sort_by sort_by! min max minmax min_by max_by minmax_by
                bsearch bsearch_index upto downto polar rect rectangular gcd lcm gcdlcm ceildiv].freeze
    # 上のうち、関数にするもの => 左辺が整数のとき・Float のときの、coerce した後の計算（docs/decisions/2026-12-25-own-names.md）。
    # d(x) は、coerce した値が数でないときに対象外で止める
    METHODS = {
      fdiv: ["d(p = PAIR(a, r)); NUM_call_fdiv(p[0], p[1])", "NUM_divide(r, a)"],
      div: ["d(p = PAIR(a, r)); NUM_call_div(p[0], p[1])", "d([p = NUM_divide(r, a)]); p.floor"],
      divmod: ["d(p = PAIR(a, r)); NUM_call_divmod(p[0], p[1])"] * 2,
      modulo: ["d(p = PAIR(a, r)); NUM_call_modulo(p[0], p[1])"] * 2,
      remainder: ["d(p = PAIR(a, r)); NUM_own?(p[1]) ? #{PREFIX}out_of_model(\"remainder\") : p[0].remainder(p[1])"] * 2,
      quo: ["p = PAIR(a, Rational(r, 1)); NUM_divide(p[0], p[1])", "NUM_divide(r, a)"],
      ceildiv: ["d([p = NUM_minus(0, a)]); -r.div(p)", "r.ceildiv(a)"],
      pow: ["NUM_power(r, a)", "r.pow(a)"]
    }.freeze
    # 上のうち、引数が coerce を持つ値でなければ呼ばないもの
    BY_ARGUMENT = %i[divmod div modulo remainder fdiv quo pow step clamp between? cover? include? member? === upto downto gcd lcm gcdlcm ceildiv].freeze
    REFLECTION = /\b(?:method_missing|def\s+self\.(?:to_s|name|inspect)|respond_to_missing\?|instance_methods?|public_methods?|method_defined\?|methods|define_method|undef|undef_method|remove_method|prepend|refine|
                       instance_eval|instance_exec|class_eval|module_eval|class_exec|eval|binding|Marshal|ObjectSpace|Ractor|extend|public_send|__send__|send|alias|alias_method|Numeric)(?!\w)/xn
    # coerce を持つ値にならない呼び出し
    PLAIN = %i[to_i to_f to_r to_s to_sym size length count abs ord hash object_id inspect name nil? empty? chars bytes].freeze

    private

    def plan
      @defs = @nodes.select { |n| n.is_a?(Prism::DefNode) && n.name == :coerce }
      return if @defs.empty?
      raise GiveUp if code.match?(REFLECTION) || helpers_redefined? || first_statement.nil? || !@defs.all? { |d| plain_owner?(d) }

      @used = {}
      @nodes.each { |n| visit(n) }
      prepend_definitions { helpers }
    rescue GiveUp
      @edits.clear
    end

    def plain_owner?(d)
      c = owner_class(d)
      d.receiver.nil? && c && !CORE_NAMES.include?(c.name) && unconditional?(d) && !c.slice.match?(/\b(?:private|protected)\b/) &&
        (c.superclass.nil? || (c.superclass.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.superclass.name))) &&
        d.parameters&.requireds&.size == 1 && descendants(d).none? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }
    end

    def visit(n)
      case n
      when Prism::DefNode then n.name == :coerce && @edits[n] = -> { rename(n) }
      when Prism::StringNode then raise GiveUp if n.unescaped == "coerce"
      when Prism::DefinedNode then raise GiveUp if descendants(n).any? { |x| x.is_a?(Prism::CallNode) && x.name == :coerce }
      when Prism::SymbolNode
        s = n.unescaped.to_sym
        raise GiveUp if (s == :coerce || OPERATORS.key?(s) || HIDDEN.include?(s)) && !@parent[n].is_a?(Prism::AssocNode)
      when Prism::WhenNode then raise GiveUp if n.conditions.any? { |c| range?(c) }
      when Prism::RangeNode then raise GiveUp unless [n.left, n.right].compact.all? { plain?(_1) }
      when Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode, Prism::FlipFlopNode then raise GiveUp
      when Prism::CallNode then call(n)
      when Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode
        op = n.binary_operator
        if OPERATORS.key?(op) && !plain?(n.value)
          use(op)
          spell(n) { "#{n.name} = #{helper_name(op)}(#{n.name}, #{text(n.value)})" }
        end
      when Prism::CallOperatorWriteNode, Prism::IndexOperatorWriteNode, Prism::ConstantOperatorWriteNode, Prism::ClassVariableOperatorWriteNode
        raise GiveUp if OPERATORS.key?(n.binary_operator) && !plain?(n.value)
      end
    end

    def range?(n) = n.is_a?(Prism::RangeNode) || (n.is_a?(Prism::ParenthesesNode) && descendants(n).any?(Prism::RangeNode))

    def rename(n)
      at = n.name_loc
      "#{render(n.location.start_offset, at.start_offset, [])}#{NAME}#{render(at.end_offset, n.location.end_offset, n.compact_child_nodes)}".b
    end

    def spell(n, &body)
      raise GiveUp if @edits[n] || heredocs_in?(n)

      @edits[n] = body
    end

    # coerce を持つ値にならないとわかる式
    def plain?(n)
      case n
      when Prism::ParenthesesNode then n.body.is_a?(Prism::StatementsNode) && plain?(n.body.body.last)
      when Prism::CallNode then n.receiver && PLAIN.include?(n.name) && @nodes.none? { |d| d.is_a?(Prism::DefNode) && d.name == n.name }
      when Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode, Prism::ImaginaryNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode,
           Prism::ArrayNode, Prism::HashNode, Prism::RangeNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode then true
      else false
      end
    end

    # 数にならないとわかる左辺
    def other?(n) = [Prism::StringNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::HashNode, Prism::SymbolNode].any? { n.is_a?(_1) }

    def call(n)
      as = n.arguments&.arguments || []
      return explicit(n, as) if n.name == :coerce

      return method(n, as) if METHODS.key?(n.name) && n.receiver && as.size == 1 && !plain?(as[0])
      # 数の引数は1つなので、ほかの数なら例外になるだけ
      return if METHODS.key?(n.name) && n.receiver && n.name != :pow && as.size != 1 && as.none?(Prism::SplatNode)
      return sum(n, as) if n.name == :sum && n.receiver

      raise GiveUp if HIDDEN.include?(n.name) && n.receiver && !(BY_ARGUMENT.include?(n.name) && !as.empty? && as.all? { plain?(_1) })
      raise GiveUp if %i[Rational Complex].include?(n.name) && n.receiver.nil? && as.size > 1 && !plain?(as[1])
      return if n.receiver.nil? || !OPERATORS.key?(n.name) || as.size != 1 || plain?(as[0]) || other?(n.receiver)
      raise GiveUp if n.block || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode)

      use(n.name)
      return spell(n) { "#{helper_name(n.name)}(#{text(n.receiver)}, #{text(as[0])})" } unless n.safe_navigation?

      t = temp
      spell(n) { "((#{t} = #{text(n.receiver)}).nil? ? nil : #{helper_name(n.name)}(#{t}, #{text(as[0])}))" }
    end

    # `r.fdiv(a)` など
    def method(n, as)
      raise GiveUp if n.block || n.safe_navigation? || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode)

      (@methods ||= {})[n.name] = true
      METHODS[n.name].each { |t| { "divide" => :/, "minus" => :-, "power" => :** }.each { |w, op| use(op) if t.include?("NUM_#{w}") } }
      spell(n) { "#{NUM}_call_#{n.name}(#{text(n.receiver)}, #{text(as[0])})" }
    end

    # Array#sum は、数でない値が出たらその後を `+` で足す
    def sum(n, as)
      raise GiveUp if n.safe_navigation? || as.size > 1 || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode) || n.block.is_a?(Prism::BlockArgumentNode)
      raise GiveUp if code.match?(/\bdef (?:self\.)?(?:sum|each)\b/n)

      use(:+)
      (@sums ||= {})[n.block ? "_by" : ""] = true
      spell(n) { "#{NUM}_sum#{"_by" if n.block}(#{text(n.receiver)}, #{as[0] ? text(as[0]) : "0"})".b + (n.block ? " ".b + text(n.block) : "") }
    end

    # `x.coerce(y)`
    def explicit(n, as)
      raise GiveUp if n.safe_navigation? || n.block || as.size != 1 || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode)
      raise GiveUp if (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && @defs.none? { |d| owner_class(d).equal?(enclosing(n, Prism::ClassNode)) }
      return spell(n) { "#{NAME}(#{text(as[0])})" } if n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

      @explicit = true
      spell(n) { "#{NUM}_coerce(#{text(n.receiver)}, #{text(as[0])})" }
    end

    # --- 文面 ---

    def use(op) = @used[op] = true

    def helper_name(op) = "#{NUM}_#{OPERATORS.fetch(op)[0]}"

    # op を定義し直した組み込みのクラスの値は、その定義を呼び、coerce を呼ばない
    def numbers(op)
      OPERATORS.fetch(op)[1].reject { |c| @nodes.any? { |n| n.is_a?(Prism::DefNode) && n.name == op && owner_class(n)&.name.to_s == c } }
    end

    def helpers
      # 意味論は、respond_to? に答える組み込みのクラスが限られるので、数は先に除く
      numbers = %w[Integer Float Rational Complex].map { "a.is_a?(#{_1})" }.join(" || ")
      out = ["def #{NUM}_own?(a) = !(#{numbers}) && a.respond_to?(:#{NAME})",
             "def #{NUM}_pair(a, r); p = a.#{NAME}(r); p.is_a?(Array) && p.size == 2 ? p : raise(TypeError, \"coerce must return [x, y]\"); end"]
      out << "def #{NUM}_try(a, r); p = a.#{NAME}(r); return p if p.nil?; p.is_a?(Array) && p.size == 2 ? p : raise(TypeError, \"coerce must return [x, y]\"); end" if @used.keys.any? { %i[< <= > >= <=>].include?(_1) }
      out << "def #{NUM}_coerce(r, a) = r.respond_to?(:#{NAME}) ? r.#{NAME}(a) : r.coerce(a)" if @explicit
      use(:<=>) if @used.keys.any? { %i[< <= > >=].include?(_1) }
      @used.each_key { |op| out << helper(op) }
      # 数でない値が出ると、CRuby はそれまでの誤差の補正を捨てる。Array でないものの sum は、空でも補正の 0.0 を足す（-0.0 が 0.0 になる）
      (@sums || {}).each_key do |by|
        out << "def #{NUM}_sum#{by}(r, s); return #{PREFIX}out_of_model(\"sum of an object\") unless r.is_a?(Array) || r.is_a?(Hash) || r.is_a?(Range); #{"return r.sum(s) if r.is_a?(Range) && r.begin.is_a?(Integer) && s.is_a?(Integer); " if by.empty?}" \
               "xs = []; n = s.is_a?(Numeric); r.each { |x| #{"x = yield(x); " unless by.empty?}if n && x.is_a?(Numeric) then xs << x else (xs.each { |y| s = #{helper_name(:+)}(s, y) } if n; n = false; s = #{helper_name(:+)}(s, x)) end }; n ? (r.is_a?(Array) ? xs : xs.each).sum(s) : s; end"
      end
      if @methods
        # 比べる相手の `==` を先に呼ぶもの（Float#div）がある
        raise GiveUp if @methods.key?(:div) && @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == :== }

        out << "def #{NUM}_real(xs) = xs[0].is_a?(Integer) || xs[0].is_a?(Float) || xs[0].is_a?(Rational) ? xs : #{PREFIX}out_of_model(\"a coerce that does not return numbers\")"
        @methods.each_key do |m|
          int, float = METHODS[m].map { _1.gsub("PAIR", "#{NUM}_pair").gsub("NUM_", "#{NUM}_").gsub(/\bd\(/, "#{NUM}_real(") }
          raise GiveUp if %w[Integer Float].any? { |c| @nodes.any? { |d| d.is_a?(Prism::DefNode) && [m, :/, :-, :**].include?(d.name) && owner_class(d)&.name.to_s == c } }

          out << "def #{NUM}_call_#{m}(r, a); return r.#{m}(a) unless (r.is_a?(Integer) || r.is_a?(Float) || r.is_a?(Rational) || r.is_a?(Complex)) && #{NUM}_own?(a); return #{PREFIX}out_of_model(\"#{m} of this receiver with coerce\") if r.is_a?(Rational) || r.is_a?(Complex); if r.is_a?(Integer); #{int}; else; #{float}; end; end"
        end
      end
      out.map { "#{_1}; " }.join
    end

    # op を持つ値のクラス。このファイルのクラスは、関数を呼ぶ前にどれも定義してあること
    def bit_owners(op)
      own = @nodes.select { |n| n.is_a?(Prism::DefNode) && n.name == op && n.receiver.nil? }.map { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::DefNode) }
      own.each { |c| raise GiveUp unless (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[c]].is_a?(Prism::ProgramNode) && defines_only?(c) }
      raise GiveUp if code.match?(/\b(?:private|protected|Set)\b/n)

      own.map(&:name).uniq + %w[Integer Array NilClass TrueClass FalseClass]
    end

    def helper(op)
      name = helper_name(op)
      classes = numbers(op)
      return "def #{name}(r, a) = r #{op} a" if classes.empty?

      test = "return r #{op} a unless (#{classes.map { "r.is_a?(#{_1})" }.join(" || ")}) && #{NUM}_own?(a)"
      again = "#{name}(p[0], p[1])"
      body = case op
             when :<=> then "p = #{NUM}_try(a, r); p.nil? ? nil : #{again}"
             when :<, :<=, :>, :>=
               # Rational の比較は Comparable のもので、`<=>` を呼ぶ
               "return (c = #{helper_name(:<=>)}(r, a)).nil? ? raise(ArgumentError, \"comparison of Rational with \#{a.class} failed\") : c #{op} 0 if r.is_a?(Rational); " \
               "p = #{NUM}_try(a, r); v = p.nil? ? nil : #{again}; v.nil? ? raise(ArgumentError, \"comparison of \#{r.class} with \#{a.class} failed\") : v"
             # 変換した左辺が op を持たなければ TypeError
             when :&, :|, :^ then "p = #{NUM}_pair(a, r); #{bit_owners(op).map { "p[0].is_a?(#{_1})" }.join(" || ")} ? #{again} : raise(TypeError, \"\#{a.class} can't be coerced into \#{r.class}\")"
             # Rational の `%` は Numeric のもので、`-`・`*`・`div` を順に呼ぶ
             when :% then "return #{PREFIX}out_of_model(\"Rational#% with coerce\") if r.is_a?(Rational); p = #{NUM}_pair(a, r); #{again}"
             else "p = #{NUM}_pair(a, r); #{again}"
             end
      "def #{name}(r, a); #{test}; #{body}; end"
    end
  end
end
