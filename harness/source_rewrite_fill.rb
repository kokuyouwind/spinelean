# frozen_string_literal: true

# 読めるが、意味論がメソッドの中身を持たないために対象外で止まる呼び出しを、spinelean の Ruby で書いた定義で補う
# （docs/decisions/2026-12-24-heap-objects.md）。ほかの書き換えと違い、そのままで読めるファイルにも使う（`SourceRewrite.fill`）。
module SourceRewrite
  # `Rational("1/3")`・`Complex(nil)` のような、整数のリテラルでないものからの変換と、Struct・Data の `deconstruct_keys`
  class FillPass < Pass
    include Prelude

    # 1つの数の書き方（`1_000`・`.5`・`1.5e3`）
    NUMBER = '(?:\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?|\.\d+(?:_\d+)*)(?:[eE][-+]?\d+(?:_\d+)*)?'

    # 名前 => [引数, 本体, 一緒に置く定義]
    DEFS = {
      # `can't convert nil into Rational` の、クラスの代わりに出る名前
      fill_kind: ["x", 'x.nil? ? "nil" : x.is_a?(TrueClass) ? "true" : x.is_a?(FalseClass) ? "false" : x.class.name', []],
      fill_class_name: ["x", "x.class.name", []],
      # 文字列の全体が数でなければ ArgumentError。`1.` のように、後ろに数字のない小数点を含むものと、
      # 分母が 0 で始まるもの（後ろに余分な文字があっても ZeroDivisionError になりうる）は決めない
      fill_rational_text: ["s", <<~RUBY, []],
        t = s.strip
        if s.include?("\\0") then __sr_out_of_model("Rational() of a String that contains a null character")
        elsif t.match?(/\\A[-+]?#{NUMBER}(?:\\/#{NUMBER})?\\z/) then t.to_r
        elsif t.match?(/\\.(?!\\d)|\\/[.0]/) || !s.ascii_only? then __sr_out_of_model("Rational() of a String that the harness does not decide")
        else raise(ArgumentError, "invalid value for convert(): \#{s.inspect}")
        end
      RUBY
      fill_rational_part: ["x", <<~'RUBY', %i[fill_rational_text]],
        if x.is_a?(Integer) then Rational(x, 1)
        elsif x.is_a?(Rational) then x
        elsif x.is_a?(Float) then x.to_r
        elsif x.is_a?(String) then __sr_fill_rational_text(x)
        else __sr_out_of_model("Rational() of a value other than a number or a String")
        end
      RUBY
      # 数でも文字列でもない値か。to_r・to_i などを持つかもしれない値（Time など）は決めない
      fill_other: ["x", <<~'RUBY', []],
        if x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational) || x.is_a?(Complex) || x.is_a?(String) then false
        elsif x.is_a?(Numeric) || x.class.name == "Time" then __sr_out_of_model("Rational() or Complex() of this class")
        else true
        end
      RUBY
      fill_rational1: ["x", <<~'RUBY', %i[fill_kind fill_other fill_rational_part fill_rational_text]],
        raise(TypeError, "can't convert #{__sr_fill_kind(x)} into Rational") if __sr_fill_other(x)
        __sr_fill_rational_part(x)
      RUBY
      # 数と文字列を左から変換した後で、ほかの値があれば TypeError
      fill_rational2: ["x, y", <<~'RUBY', %i[fill_other fill_rational_part fill_rational_text]],
        raise(TypeError, "can't convert nil into Rational") if x.nil? || y.nil?
        if x.is_a?(Integer) && y.is_a?(Integer) then Rational(x, y)
        else
          a = __sr_fill_other(x) ? nil : __sr_fill_rational_part(x)
          b = __sr_fill_other(y) ? nil : __sr_fill_rational_part(y)
          raise(TypeError, "not an integer") if a.nil? || b.nil?
          a / b
        end
      RUBY
      fill_complex1: ["x", <<~'RUBY', %i[fill_kind fill_other fill_complex_text]],
        raise(TypeError, "can't convert #{__sr_fill_kind(x)} into Complex") if __sr_fill_other(x)
        x.is_a?(String) ? __sr_fill_complex_text(x) : Complex(x)
      RUBY
      fill_complex_text: ["x", <<~'RUBY', []],
        if x.match?(/\A[-+]?\d+(?:\.\d+)?(?:[-+]\d+(?:\.\d+)?i)?\z/) then x.to_c
        elsif x.match?(/\A[a-dg-hk-zA-DF-Z]*\z/) then raise(ArgumentError, "invalid value for convert(): #{x.inspect}")
        else __sr_out_of_model("Complex() of a String that the harness does not decide")
        end
      RUBY
      # 1つ目が数でなく2つ目が nil か文字列のときは、どちらのせいで例外になるかが Spinel と違うので決めない
      fill_complex2: ["x, y", <<~'RUBY', %i[fill_other fill_complex_text]]
        __sr_out_of_model("Complex() of these two values") if y.nil? && !x.nil? && (x.is_a?(String) || __sr_fill_other(x)) || y.is_a?(String) && !x.nil? && __sr_fill_other(x)
        raise(TypeError, "can't convert nil into Complex") if x.nil? || y.nil?
        x = __sr_fill_complex_text(x) if x.is_a?(String)
        y = __sr_fill_complex_text(y) if y.is_a?(String)
        raise(TypeError, "not a real") if __sr_fill_other(x) || __sr_fill_other(y)
        x = x.real if x.is_a?(Complex) && x.imaginary.is_a?(Integer) && x.imaginary == 0
        y = y.real if y.is_a?(Complex) && y.imaginary.is_a?(Integer) && y.imaginary == 0
        Complex(x, y)
      RUBY
    }.freeze

    private

    def plan
      return if helpers_redefined? || @root.statements.body.empty? || @src.include?("BasicObject")

      @used = []
      @nodes.grep(Prism::CallNode).each { |n| conversion(n) }
      @nodes.each { |n| record(n) } if deconstructs?
      # 最初の文の書き換えに足すので、ほかの書き換えを決めた後に置く
      prepend_definitions { @used.flat_map { |k| [*DEFS[k][2], k] }.uniq.map { |k| definition(k) }.join } unless @used.empty?
    end

    def deconstructs?
      @nodes.any? { |n| n.is_a?(Prism::HashPatternNode) || n.is_a?(Prism::ArrayPatternNode) || n.is_a?(Prism::FindPatternNode) || (n.is_a?(Prism::CallNode) && %i[deconstruct deconstruct_keys].include?(n.name)) }
    end

    def definition(k)
      params, code, = DEFS[k]
      # Numeric の子クラスを書いていないファイルに Numeric の名前を足すと、coerce を持つクラスの書き換え（CoercePass）が諦める
      code = code.sub("x.is_a?(Numeric) || ", "") unless self.code.match?(/\bNumeric\b/)
      code = with_time_subclasses(code)
      "def #{PREFIX}#{k}(#{params}); #{code.lines.map(&:strip).join("; ")}; end;"
    end

    def conversion(n)
      return unless n.receiver.nil? && %i[Rational Complex].include?(n.name) && n.block.nil? && !heredocs_in?(n)
      return if defines_any?([n.name, :===]) || own_conversions?

      return if symbols?([n.name])

      as = n.arguments&.arguments || []
      return unless [1, 2].include?(as.size) && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
      # 数のリテラルは、そのままで意味論の値になる
      return if as.all? { |a| a.is_a?(Prism::IntegerNode) || (n.name == :Complex && a.is_a?(Prism::FloatNode)) }

      k = :"fill_#{n.name.downcase}#{as.size}"
      @used |= [k]
      @edits[n] = -> { "#{PREFIX}#{k}(#{as.map { text(_1) }.join(", ")})" }
    end

    # `Struct.new(:a, …)`・`Data.define(:a, …)` のクラスに `deconstruct_keys` を足す
    def record(n)
      made = n.is_a?(Prism::ClassNode) ? n.superclass : (n.value if n.is_a?(Prism::ConstantWriteNode))
      return unless made.is_a?(Prism::CallNode) && made.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[made.name] == made.receiver.name

      as = (made.arguments&.arguments || []).reject { |a| a.is_a?(Prism::KeywordHashNode) }
      return unless as.any? && as.all? { |a| a.is_a?(Prism::SymbolNode) && a.unescaped.match?(/\A[a-z_]\w*\z/) }
      return if made.block.is_a?(Prism::BlockArgumentNode) || symbols?(%i[deconstruct deconstruct_keys])
      # 足した定義は、中身をメンバーの名前のメソッドで読む
      return if own_method?([n.name], %i[deconstruct deconstruct_keys]) || own_method?(descendants(n.name), as.map { _1.unescaped.to_sym })

      @used |= [:fill_class_name]
      code = deconstruct_keys(as.map(&:unescaped), made.receiver.name)
      if n.is_a?(Prism::ClassNode) then after(n, made, "; #{code};")
      elsif made.block then after(made, made.block.opening_loc, " #{code};", params: made.block.parameters)
      elsif made.closing_loc then after(n, made, " do #{code}; end")
      end
    end

    # classes のクラスか、それに取り込まれるかもしれないモジュール・ブロックが、names のメソッドを定義するか
    def own_method?(classes, names)
      @nodes.any? do |d|
        next false unless d.is_a?(Prism::DefNode) && names.include?(d.name)

        (c = owner_class(d)).nil? ? !(enclosing(d, Prism::BlockNode) || enclosing(d, Prism::ModuleNode)).nil? : classes.include?(c.name)
      end
    end

    # name と、このファイルで name を継承するクラスの名前
    def descendants(name)
      out = [name]
      loop do
        more = @nodes.grep(Prism::ClassNode).select { |k| k.superclass.is_a?(Prism::ConstantReadNode) && out.include?(k.superclass.name) }.map(&:name) - out
        return out if more.empty?

        out += more
      end
    end

    # names を Symbol で書いているか（`alias`・`alias_method`・`define_method` で定義しうる）
    def symbols?(names) = @nodes.any? { |s| s.is_a?(Prism::SymbolNode) && names.include?(s.unescaped.to_sym) }

    # ノード n の中の at のすぐ後ろに文面を挟む
    def after(n, at, code, params: nil)
      return if params

      to = at.is_a?(Prism::Location) ? at.end_offset : at.location.end_offset
      @edits[n] = -> { render(n.location.start_offset, to, n.compact_child_nodes) + code.b + render(to, n.location.end_offset, n.compact_child_nodes) }
    end

    # rb_struct_deconstruct_keys・rb_data の deconstruct_keys。知らない名前が来たら、そこまでの組を返す
    # （本体に `.class` を書くと、StructKeywordPass がそのクラスを書き換えなくなる）
    def deconstruct_keys(members, kind)
      index = "k.is_a?(Symbol) || k.is_a?(String) ? [#{members.map { ":#{_1}" }.join(", ")}].index(k.to_sym)"
      other = if kind == :Data then 'raise(TypeError, "#{k.inspect} is not a symbol nor a string")'
              else "(k.is_a?(Integer) ? (k >= -#{members.size} && k < #{members.size} ? k : nil) : #{PREFIX}out_of_model(\"Struct#deconstruct_keys with a key that is not a Symbol, a String or an Integer\"))"
              end
      "def deconstruct_keys(keys); return { #{members.map { "#{_1}: self.#{_1}" }.join(", ")} } if keys.nil?; " \
        'raise(TypeError, "wrong argument type #{__sr_fill_class_name(keys)} (expected Array or nil)") unless keys.is_a?(Array); ' \
        "h = {}; return h if keys.size > #{members.size}; vs = [#{members.map { "self.#{_1}" }.join(", ")}]; " \
        "keys.each { |k| i = #{index} : #{other}; return h if i.nil?; h[k] = vs[i] }; h; end#{"; def deconstruct() = [#{members.map { "self.#{_1}" }.join(", ")}]" if kind == :Data}"
    end
  end

  module_function

  # source に、読めるファイルでも要る段（FillPass と、文面にあるものだけの DefaultProcPass・PackPass・ProcSamePass・CopyPass）を当てたもの（書き換えるものがなければ source）
  def fill(source)
    code = source.b
    passes = []
    passes << FillPass if code.match?(/\b(?:Rational|Complex)\s*\(|\bdeconstruct|\bin\b|=>/n)
    passes << DefaultProcPass if code.match?(/\.\s*default_proc\s*=/n)
    passes << PackPass if code.match?(/\.\s*(?:un)?pack1?\b/n)
    passes << ErrorNamePass if code.match?(/\brescue\b/n) && code.match?(/\.\s*name\b/n)
    passes << FillLacksPass if code.match?(/\brescue\b/n)
    passes.push(ProcSamePass, CopyPass) if code.match?(/\b(?:dup|clone)\b/n)
    passes << ClampPass if code.match?(/\.\s*clamp\b/n)
    passes << LiteralValuePass if code.match?(/['"_)]\s*\.\s*frozen\?|\$~/n)
    passes << CountPass
    apply(source, passes)
  end
end
