# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_functions"

module SourceRewrite
  # 意味論の `format` が持たない書式や値を使う `format`・`sprintf`・`printf`・`String#%` を、spinelean の Ruby で書いた関数の呼び出しにする
  # （docs/decisions/2026-12-25-format-directives.md）。
  #
  #   format("%-5c|%.3g", c, x)   __sr_format("%-5c|%.3g", [c, x])
  #   printf("%#x\n", n)          print(__sr_format("%#x\n", [n]))
  #   f % x                       (f = f; x = x; f.is_a?(String) ? __sr_format(f, x.is_a?(Array) ? x : [x]) : f % x)
  #
  # 意味論がそのまま読む書式と値だけなら、書き換えない。関数の中身は harness/library_sources/format.rb
  class FormatPass < Pass
    include LibraryFunctions

    SOURCE = File.join(__dir__, "library_sources", "format.rb")
    # 意味論が持つ指示子（lean/SpinelSem/FormatOps.lean）
    NATIVE = /\G[-+ 0]*\d*(?:\.\d*)?[diuxXobfs]/n
    PLAIN = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::NilNode].freeze
    # `%s` にオブジェクトを渡しうるファイル
    OBJECTS = /\b(?:class|Struct|Data|Class|Object|Time|Set|StringIO|Proc|proc|lambda|method|Range|Rational|Complex|rescue)\b|->|\.\.|\d[ri]\b/n
    # 有限の Float のほかの値を `%f` に渡しうるファイル
    ODD_FLOATS = /\b(?:INFINITY|NAN|Rational|to_f|to_r|Float|rescue)\b|\d+r\b|\/\s*-?0(?:\.0)?\b|\*\*|<<|\d{16}/n
    # 引数を配列に変えうるもの、文字列や Hash の代わりになりうるもの
    CONVERSIONS = /\bBasicObject\b|\b(?:to_ary|to_str|to_hash|def\s+coerce|:coerce)\b|\brefine\b|\$(?:VERBOSE|DEBUG)\s*=/n
    KERNEL = %i[format sprintf printf].freeze

    private

    def plan
      return if @root.statements.body.empty? || code.match?(CONVERSIONS)

      named = @nodes.grep(Prism::DefNode).map(&:name)
      calls = @nodes.select { |n| n.is_a?(Prism::CallNode) && !named.include?(n.name) && formats?(n) && !added?(n) && wanted?(n) }
      return if calls.empty?

      used = closure(calls.any? { |n| n.name != :% && n.arguments.arguments[0].is_a?(Prism::SplatNode) } ? [:"#{PREFIX}format_all"] : [:"#{PREFIX}format"])
      # 足りないキーの KeyError を自分で上げると、`e.key`・`e.receiver` を持たない
      return if library_redefined?(used) || @nodes.any? { |c| c.is_a?(Prism::CallNode) && %i[key receiver].include?(c.name) && rescue_variable?(c.receiver) }

      calls.each { |n| @edits[n] = n.name == :% ? -> { operator(n) } : -> { call(n) } }
      prepend_library(used)
    end

    # 書き換えが足した関数の中か（意味論が持つ書式だけで書いてある）
    def added?(n)
      while (n = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode))
        return true if n.name.to_s.include?("__sr")
      end
      false
    end

    def formats?(n)
      as = n.arguments&.arguments || []
      return false if n.safe_navigation? || n.block || as.empty? || heredocs_in?(n) || as.any?(Prism::ForwardingArgumentsNode)
      return n.receiver && as.size == 1 && !as[0].is_a?(Prism::SplatNode) && !numeric?(n.receiver) && !bare(n.receiver).is_a?(Prism::RangeNode) if n.name == :%
      return false unless KERNEL.include?(n.name) && (n.receiver.nil? || (n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Kernel) || (n.name == :printf && stream?(n.receiver)))
      return false if n.name == :printf && !string?(as[0])

      as.none? { |a| a.is_a?(Prism::KeywordHashNode) && a.elements.any?(Prism::AssocSplatNode) }
    end

    # 意味論がそのまま扱えるとは言えない呼び出しか
    def wanted?(n)
      x = n.arguments.arguments[0] if n.name == :%
      # `"%s" % x` の x は配列かもしれない。数の指示子が1つだけなら、意味論がそのまま読む
      return true if x && string?(n.receiver) && !x.is_a?(Prism::ArrayNode) && !plain?(x) && !one_number?(n.receiver)

      f, *as = n.name == :% ? [n.receiver, *operands(n.arguments.arguments[0])] : n.arguments.arguments
      f = bare(f)
      return true if f.is_a?(Prism::SplatNode)
      return odd?(f.unescaped.b, as.any?(Prism::SplatNode) ? nil : as) if f.is_a?(Prism::StringNode)

      # 書式が動くまで決まらないときは、ファイルに書いた文字列のどれかが、意味論の持たない書式か
      # （"%" だけのものは、演算子の名前か区切り。FillLacksPass も足す）
      pieces = @nodes.grep(Prism::StringNode).map { _1.unescaped.b }.select { _1.include?("%") && _1 != "%" }
      return true if pieces.any? { |s| odd?(s, nil) }

      n.name != :% && as.any? { !plain?(_1) } && code.match?(OBJECTS)
    end

    def one_number?(f) = (f = bare(f)).is_a?(Prism::StringNode) && f.unescaped.b.gsub("%%", "").scan(/%[^a-zA-Z<{]*./n).then { |ds| ds.size == 1 && ds[0].match?(/[dioxXbBeEfgGaAu]\z/n) }

    # `f % x` の x が、書いた配列なら、その要素
    def operands(x) = x.is_a?(Prism::ArrayNode) ? x.elements : [x]

    # 書式 s と引数 as（書いてある形で決まらなければ nil）を、意味論が持たないことがありうるか
    def odd?(s, as)
      at = 0
      k = 0
      while (at = s.index("%".b, at))
        at += 1
        if s.getbyte(at) == 37
          at += 1
          next
        end
        m = NATIVE.match(s, at) or return true
        return true if odd_value?(m[0], as && (as[k] || :missing))

        k += 1
        at = m.end(0)
      end
      false
    end

    # 指示子 d に渡す a（nil は決まらない値、:missing は足りない引数）を、意味論が扱えないことがありうるか
    def odd_value?(d, a)
      return false if a == :missing

      case d[-1]
      when "s" then (a.nil? || !plain?(a)) && code.match?(OBJECTS)
      when "f" then a ? !(numeric?(a) && a.slice.size < 16) && (plain?(a) || code.match?(ODD_FLOATS)) : code.match?(ODD_FLOATS)
      when "d", "i", "u" then a ? !numeric?(a) && (plain?(a) || code.match?(/\brescue\b/n)) : code.match?(/\brescue\b/n)
      else !d.match?(/[+ ]/) && !(a && natural?(a)) && (signed? || (!a.nil? && (plain?(a) || a.slice.match?(/(?<![\w)\s])\s*[-~]/))))
      end
    end

    # 変数や配列に負の整数を書いたファイルか。`%x` などに渡す値が書いてある形で決まらないとき、意味論が持たない負の数がありうると見る
    # （引き算などで負になる値は見ない。そのときは、前と同じに意味論の対象外で止まる）
    def signed?
      return @signed unless @signed.nil?

      @signed = @nodes.any? { |n| n.is_a?(Prism::IntegerNode) ? n.value.negative? && !@parent[n].is_a?(Prism::ArgumentsNode) : n.is_a?(Prism::CallNode) && %i[-@ ~].include?(n.name) }
    end

    # 負にならないとわかる整数の式か
    NATURAL = %i[ord getbyte size length bytesize].freeze
    def natural?(a)
      a = bare(a)
      return !a.value.negative? if a.is_a?(Prism::IntegerNode)
      return false unless a.is_a?(Prism::CallNode)

      NATURAL.include?(a.name) || (%i[% &].include?(a.name) && (m = a.arguments&.arguments&.first).is_a?(Prism::IntegerNode) && m.value.positive?)
    end

    def bare(e)
      e = e.body.body[0] while e.is_a?(Prism::ParenthesesNode) && e.body&.body&.size == 1
      e
    end

    def plain?(a) = PLAIN.any? { a.is_a?(_1) }
    def numeric?(a) = [Prism::IntegerNode, Prism::FloatNode].any? { bare(a).is_a?(_1) }
    def string?(a) = [Prism::StringNode, Prism::InterpolatedStringNode].any? { bare(a).is_a?(_1) }

    def call(n)
      as = n.arguments.arguments
      made = if as[0].is_a?(Prism::SplatNode)
               "#{PREFIX}format_all([#{as.map { element(_1) }.join(", ")}])"
             else
               "#{PREFIX}format(#{text(as[0])}, [#{as.drop(1).map { element(_1) }.join(", ")}])"
             end
      n.name == :printf ? "#{"#{text(n.receiver)}." if stream?(n.receiver)}print(#{made})" : made
    end

    def stream?(r) = r.is_a?(Prism::GlobalVariableReadNode) ? %i[$stdout $stderr].include?(r.name) : r.is_a?(Prism::ConstantReadNode) && %i[STDOUT STDERR].include?(r.name)

    # 引数を、配列の要素に書く
    def element(a) = a.is_a?(Prism::KeywordHashNode) ? "{#{text(a)}}" : text(a)

    def operator(n)
      f, x = n.receiver, n.arguments.arguments[0]
      if string?(f)
        return "#{PREFIX}format(#{text(f)}, #{text(x)})" if x.is_a?(Prism::ArrayNode)
        return "#{PREFIX}format(#{text(f)}, [#{text(x)}])" if plain?(x) || x.is_a?(Prism::HashNode)
      end
      g, y = temp, temp
      made = "#{PREFIX}format(#{g}, #{y}.is_a?(Array) ? #{y} : [#{y}])"
      # 受け手を先に計算する
      made = "#{g}.is_a?(String) ? #{made} : #{g} % #{y}" unless string?(f)
      "(#{g} = (#{text(f)}); #{y} = (#{text(x)}); #{made})"
    end
  end
end
