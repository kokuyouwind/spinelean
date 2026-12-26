# frozen_string_literal: true

# `Kernel#Rational`・`Kernel#Complex` の中身を spinelean の Ruby で書いたもの（CRuby 4.0.4 の `nurat_convert`・`nucomp_convert`。
# docs/decisions/2026-12-25-numeric-conversions.md）。`FillPass`（ふつうの呼び出し）と `BuiltinKeywordPass`（`exception:` つき）が使う。
module SourceRewrite
  module NumberConvert
    # 1つの数の書き方（`1_000`・`.5`・`1.5e3`）
    NUMBER = '(?:\d+(?:_\d+)*(?:\.\d+(?:_\d+)*)?|\.\d+(?:_\d+)*)(?:[eE][-+]?\d+(?:_\d+)*)?'
    # Complex の1つの部分
    PART = "#{NUMBER}(?:\\/\\d+(?:_\\d+)*)?"

    # 名前 => 定義。must が false なら、変換できない値は nil
    DEFS = {
      "__sr_rational" => <<~'RUBY',
        def __sr_rational(x, must)
          v = __sr_rational_operand(x, must)
          if v.is_a?(Integer) then Rational(v, 1)
          elsif v.is_a?(Rational) then v
          elsif v.nil? && x.is_a?(String) then nil
          elsif !v.nil? && v.respond_to?(:to_r) then __sr_rational_of(v, must)
          else __sr_unconverted(x, "Rational", must)
          end
        end
      RUBY
      "__sr_rational2" => <<~'RUBY',
        def __sr_rational2(a, b, must)
          raise(TypeError, "can't convert nil into Rational") if must && (a.nil? || b.nil?)
          return nil if a.nil? || b.nil?
          x = __sr_rational_operand(a, must)
          return nil if x.nil?
          y = __sr_rational_operand(b, must)
          return nil if y.nil?
          x = __sr_rational_of(x, must) if !(x.is_a?(Integer) || x.is_a?(Rational)) && x.respond_to?(:to_r)
          y = __sr_rational_of(y, must) if !(y.is_a?(Integer) || y.is_a?(Rational)) && y.respond_to?(:to_r)
          return nil if !must && (x.nil? || y.nil?)
          if !(x.is_a?(Integer) || x.is_a?(Rational)) || !(y.is_a?(Integer) || y.is_a?(Rational))
            raise(TypeError, "not an integer") if must
            return nil
          end
          x.is_a?(Integer) && y.is_a?(Integer) ? Rational(x, y) : x / y
        end
      RUBY
      # 自作の `to_r` は1度だけ呼び、Rational を返したかを確かめる
      "__sr_rational_of" => <<~'RUBY',
        def __sr_rational_of(x, must)
          v = x.to_r
          return v if v.is_a?(Rational)
          raise(TypeError, "can't convert #{x.class} to Rational (#{x.class}#to_r gives #{v.class})") if must
          nil
        end
      RUBY
      # はじめの変換: 数はそのまま、文字列は全体が数のときだけ、`to_r` のない値は `to_int`
      "__sr_rational_operand" => <<~'RUBY',
        def __sr_rational_operand(x, must)
          if x.is_a?(Integer) || x.is_a?(Rational) then x
          elsif x.is_a?(Float) then x.to_r
          elsif x.is_a?(String) then __sr_rational_text(x, must)
          elsif x.is_a?(Complex)
            __sr_out_of_model("Rational() of a Complex whose imaginary part is not 0") unless x.imaginary.is_a?(Integer) && x.imaginary == 0
            x.real.is_a?(Float) ? x.real.to_r : x.real
          elsif x.nil? || x.is_a?(TrueClass) || x.is_a?(FalseClass) || x.is_a?(Symbol) || x.is_a?(Array) || x.is_a?(Hash) then x
          elsif !x.respond_to?(:to_r) && x.respond_to?(:to_int)
            v = x.to_int
            __sr_out_of_model("Rational() of an object whose to_int does not return an Integer") unless v.is_a?(Integer)
            v
          else x
          end
        end
      RUBY
      # `1.`・`5e `・`1_`・`1/.5` など、CRuby が後ろを読まずに受け取ることのある書き方は決めない
      "__sr_rational_text" => <<~RUBY,
        def __sr_rational_text(s, must)
          t = s.strip
          if s.include?("\\0") || !s.ascii_only? then __sr_out_of_model("Rational() of a String with a null or non-ASCII character")
          elsif t.match?(/\\A[-+]?#{NUMBER}(?:\\/#{NUMBER})?\\z/)
            return nil if !must && t.match?(/\\/[0_.]+(?:[eE].*)?\\z/)
            t.to_r
          elsif t.match?(/\\A[-+]?(?:\\.(?!\\d)|[\\d.].*(?:\\d\\.(?!\\d)|\\d[eE][-+]?(?!\\d)|\\d_(?!\\d)|\\/[0.])|\\d(?:\\.|[eE][-+]?|_)(?!\\d))/) then __sr_out_of_model("Rational() of a String that the harness does not decide")
          else __sr_invalid(s, must)
          end
        end
      RUBY
      "__sr_complex" => <<~'RUBY',
        def __sr_complex(x, must)
          if x.is_a?(Complex) then x
          elsif x.is_a?(Integer) || x.is_a?(Rational) || x.is_a?(Float) then Complex(x)
          elsif x.is_a?(String) then __sr_complex_text(x, must)
          else
            __sr_out_of_model("Complex() of an object that defines to_c") if !x.nil? && x.respond_to?(:to_c)
            __sr_unconverted(x, "Complex", must)
          end
        end
      RUBY
      # must が false でも、2つ目だけが数なら TypeError になる
      "__sr_complex2" => <<~'RUBY',
        def __sr_complex2(a, b, must)
          raise(TypeError, "can't convert nil into Complex") if must && (a.nil? || b.nil?)
          return nil if a.nil? || b.nil?
          x = a.is_a?(String) ? __sr_complex_text(a, must) : a
          return nil if x.nil?
          y = b.is_a?(String) ? __sr_complex_text(b, must) : b
          return nil if y.nil?
          x = x.real if x.is_a?(Complex) && x.imaginary.is_a?(Integer) && x.imaginary == 0
          y = y.real if y.is_a?(Complex) && y.imaginary.is_a?(Integer) && y.imaginary == 0
          __sr_out_of_model("Complex() of a Complex whose imaginary part is not 0") if x.is_a?(Complex) || y.is_a?(Complex)
          __sr_out_of_model("Complex() of a number class that the program defines") if __sr_own_numeric(x) || __sr_own_numeric(y)
          if !(y.is_a?(Integer) || y.is_a?(Rational) || y.is_a?(Float))
            raise(TypeError, "not a real") if must
            return nil
          end
          raise(TypeError, "not a real") if !(x.is_a?(Integer) || x.is_a?(Rational) || x.is_a?(Float))
          Complex(x, y)
        end
      RUBY
      "__sr_own_numeric" => <<~'RUBY',
        def __sr_own_numeric(x)
          x.is_a?(Numeric) && !(x.is_a?(Integer) || x.is_a?(Rational) || x.is_a?(Float))
        end
      RUBY
      # 極形式（`1@2`）と、`1/0` の後ろに余分な文字があるもの、分子が 0 の虚部（`0/2i`）は決めない
      "__sr_complex_text" => <<~RUBY,
        def __sr_complex_text(s, must)
          t = s.strip
          if s.include?("\\0") || s.include?("@") || !s.ascii_only? || (s.include?("/0") && !t.match?(/\\A[-+]?\\d+\\/0+\\z/)) || t.match?(/(?:\\A|[-+])[0_.]+(?:[eE][-+]?[\\d_]+)?\\/[\\d_]+[ijIJ]\\z/)
            __sr_out_of_model("Complex() of a String that the harness does not decide")
          elsif t.match?(/\\A(?:[-+]?#{PART}(?:[-+](?:#{PART})?[ijIJ])?|[-+]?(?:#{PART})?[ijIJ])\\z/) then t.to_c
          else __sr_invalid(s, must)
          end
        end
      RUBY
      "__sr_invalid" => <<~'RUBY',
        def __sr_invalid(x, must)
          raise(ArgumentError, "invalid value for convert(): #{x.inspect}") if must
          nil
        end
      RUBY
      "__sr_unconverted" => <<~'RUBY',
        def __sr_unconverted(x, name, must)
          raise(TypeError, "can't convert #{x.nil? || x.is_a?(TrueClass) || x.is_a?(FalseClass) ? x.inspect : x.class} into #{name}") if must
          nil
        end
      RUBY
    }.freeze

    # 組み込みの値と Time のほかに `to_r`・`to_int`・`to_c` を持つ値が、文面 source のプログラムにありうる
    OPEN = /\bNumeric\b|<\s*(?:::)?Time\b|\(\s*(?:::)?Time\s*\)|\bdef\s+(?:\w+\.)?to_(?:r|int|c)\b|:to_(?:r|int|c)\b|["']to_(?:r|int|c)["']|\bmethod_missing\b/n

    # 定義 name の、1行にした文面。ありえなければ `respond_to?` を false にする（`respond_to?` があると止まる書き換えのため）
    def self.code(name, source)
      line = DEFS.fetch(name).lines.map(&:strip).join("; ")
      # Numeric の子クラスを書いていないファイルに Numeric の名前を足すと、coerce を持つクラスの書き換え（CoercePass）が諦める
      line = line.sub(/x\.is_a\?\(Numeric\) && !\(.*?\)\)/, "false") unless source.b.match?(/\bNumeric\b/n)
      return line if source.b.match?(OPEN)

      # 組み込みの値の `to_r` は、いつも Rational を返す
      line = line.gsub(/(?<!def )__sr_rational_of\((\w+), must\)/, '\1.to_r')
      # `to_r` を持つ組み込みの値は、数のほかには Time だけ
      line = line.gsub(/(\w+)\.respond_to\?\(:to_r\)/, '(\1.class.name == "Time")') if source.b.match?(/\bTime\b/n)

      line.gsub(/\w+\.respond_to\?\(:to_(?:r|int|c)\)/, "false")
    end

    # names の定義と、それが使う定義の名前
    def self.closure(names, source)
      out = names.dup
      out.each { |n| out.concat(code(n, source).scan(/\b__sr_\w+/).uniq.select { DEFS.key?(_1) } - out) }
      out
    end
  end
end
