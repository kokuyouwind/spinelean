# frozen_string_literal: true

require_relative "source_rewrite_number_convert"

# 読めるが、意味論がメソッドの中身を持たないために対象外で止まる呼び出しを、spinelean の Ruby で書いた定義で補う
# （docs/decisions/2026-12-24-heap-objects.md）。ほかの書き換えと違い、そのままで読めるファイルにも使う（`SourceRewrite.fill`）。
module SourceRewrite
  # `Rational("1/3")`・`Complex(nil)` のような、整数のリテラルでないものからの変換と、Struct・Data の `deconstruct_keys`
  class FillPass < Pass
    include Prelude

    # 名前 => [引数, 本体, 一緒に置く定義]
    DEFS = {
      fill_class_name: ["x", "x.class.name", []]
    }.freeze

    private

    def plan
      return if helpers_redefined? || @root.statements.body.empty? || @src.include?("BasicObject")

      @used = []
      @converted = []
      @nodes.grep(Prism::CallNode).each { |n| conversion(n) }
      @nodes.each { |n| record(n) } if deconstructs?
      # 最初の文の書き換えに足すので、ほかの書き換えを決めた後に置く
      prepend_definitions { (@used.map { |k| definition(k) } + conversions).join } if @used.any? || @converted.any?
    end

    def deconstructs?
      @nodes.of(Prism::HashPatternNode, Prism::ArrayPatternNode, Prism::FindPatternNode, Prism::CallNode).any? { |n| n.is_a?(Prism::HashPatternNode) || n.is_a?(Prism::ArrayPatternNode) || n.is_a?(Prism::FindPatternNode) || (n.is_a?(Prism::CallNode) && %i[deconstruct deconstruct_keys].include?(n.name)) }
    end

    def definition(k)
      params, code, = DEFS[k]
      "def #{PREFIX}#{k}(#{params}); #{code.lines.map(&:strip).join("; ")}; end;"
    end

    def conversion(n)
      return unless n.receiver.nil? && %i[Rational Complex].include?(n.name) && n.block.nil? && !heredocs_in?(n)
      return if defines_any?([n.name, :===, :to_r, :to_c]) || own_classifiers?

      return if symbols?([n.name])

      as = n.arguments&.arguments || []
      return unless [1, 2].include?(as.size) && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
      # 数のリテラルは、そのままで意味論の値になる
      return if as.all? { |a| a.is_a?(Prism::IntegerNode) || (n.name == :Complex && a.is_a?(Prism::FloatNode)) }

      k = "__sr_#{n.name.downcase}#{2 if as.size == 2}"
      @converted |= [k]
      @edits[n] = -> { "#{own_name(k)}(#{as.map { text(_1) }.join(", ")}, true)" }
    end

    # `NumberConvert` の定義。`exception:` つきの呼び出しの書き換えが置く同じ名前の定義とぶつからない名前にする
    def conversions
      NumberConvert.closure(@converted, @src).map { |k| "#{own_name(NumberConvert.code(k, @src))};" }
    end

    def own_name(code) = code.gsub(/\b__sr_(?=(?:#{NumberConvert::DEFS.keys.map { _1.delete_prefix("__sr_") }.join("|")})\b)/, "__sr_fill_")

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
      @nodes.grep(Prism::DefNode).any? do |d|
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
    def symbols?(names) = @nodes.grep(Prism::SymbolNode).any? { |s| names.include?(s.unescaped.to_sym) }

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
    passes.push(MarshalPass, OwnNewPass, IvarListPass, ReflectionPass) if code.match?(/\bMarshal\b/n)
    passes << FormatPass if code.match?(/%/n)
    passes << ErrorNamePass if code.match?(/\brescue\b/n) && code.match?(/\.\s*name\b/n)
    passes << FillLacksPass if code.match?(/\brescue\b/n)
    passes.push(ProcSamePass, CopyPass) if code.match?(/\b(?:dup|clone)\b/n)
    passes << ClampPass if code.match?(/\.\s*clamp\b/n)
    passes << LiteralValuePass if code.match?(/['"_)]\s*\.\s*frozen\?|\$~/n)
    passes << SplatRangePass if code.match?(/(?<![\w)\]"'*])\s*\*\s*[^\s*=]/n)
    passes << CountPass
    apply(source, passes)
  end
end
