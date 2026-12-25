# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

# 組み込みのメソッドに渡すキーワード引数（docs/decisions/2026-12-24-builtin-keywords.md）と、
# キーワード引数を受け取らない自作のメソッドに渡すもの（docs/decisions/2026-12-24-own-method-keywords.md）
require_relative "source_rewrite_strings"

module SourceRewrite
  module OwnNames
    private

    # このファイルが定義するメソッドの名前（def・attr_reader・Struct のメンバーなど）
    def own_names(defs = true)
      makers = %i[attr_reader attr_writer attr_accessor define_method define_singleton_method alias_method def_delegator def_delegators def_instance_delegator
                  def_instance_delegators def_single_delegator def_single_delegators instance_delegate delegate]
      names = defs ? @nodes.grep(Prism::DefNode).map(&:name) : []
      @nodes.each do |n|
        if n.is_a?(Prism::AliasMethodNode) then names.concat(descendants(n).grep(Prism::SymbolNode).map { _1.unescaped.to_sym })
        elsif n.is_a?(Prism::CallNode) && (makers.include?(n.name) || (n.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data].include?(n.receiver.name)))
          names.concat(descendants(n).select { |x| x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode) }.map { _1.unescaped.b.to_sym })
        end
      end
      names.to_h { [_1, true] }
    end

    # モジュールやクラスの中で、このファイルが定義する定数 name か。`Hash.new` などが、組み込みのクラスとは限らない
    def own_constant?(name)
      @nodes.any? do |n|
        case n
        when Prism::ClassNode, Prism::ModuleNode then n.name == name && (n.constant_path.is_a?(Prism::ConstantPathNode) || !enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::DefNode).nil?)
        when Prism::ConstantWriteNode, Prism::ConstantOrWriteNode, Prism::ConstantTargetNode, Prism::ConstantPathTargetNode then n.name == name
        when Prism::ConstantPathWriteNode then n.target.name == name
        when Prism::CallNode then n.name == :const_set
        end
      end
    end

    # `private :methods`・`undef size` など、このファイルが見えなくする名前
    def closed_names
      @nodes.flat_map do |n|
        if n.is_a?(Prism::UndefNode) then n.names.grep(Prism::SymbolNode)
        elsif n.is_a?(Prism::CallNode) && %i[private protected undef_method remove_method private_constant].include?(n.name) then descendants(n).select { |x| x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode) }
        else []
        end
      end.to_h { [_1.unescaped.b.to_sym, true] }
    end
  end

  # `x.round(half: :even)`・`s.lines(chomp: true)` などを、同じ値を作る関数の呼び出しに書き換える。関数は、使うものだけを先頭の文の行に足す。
  #
  #   price.round(-2, half: :even)      __sr_round_to(price, -2, :even)
  #   xs.push(a: 1)                     xs.push({a: 1})
  #   xs.push(**h)                      (t = {}.merge(h); t.empty? ? xs.push : xs.push(t))
  #
  # 受け手のクラスは文面から決まらないので、関数が実行時に見る。同じ名前のメソッドをこのファイルが定義していれば、
  # そのどれもがキーワード引数を受け取らず、組み込みのほうも最後の引数の Hash にするときだけ、上の2つ目と3つ目の形に書き換える。
  class BuiltinKeywordPass < Pass
    include Prelude
    include OwnNames

    # 位置の引数の数・受け取るキーワード・置き換える関数。関数の引数は、受け手、位置の引数（書いていなければ missing）、キーワードの値
    Rule = Struct.new(:positional, :keyword, :helper, :missing)
    RULES = {
      round: Rule.new(0..1, "half", "__sr_round", []),
      lines: Rule.new(0..1, "chomp", "__sr_lines", ['"\n"']),
      gets: Rule.new(0..1, "chomp", "__sr_gets", ['"\n"']),
      readline: Rule.new(0..1, "chomp", "__sr_readline", ['"\n"']),
      readlines: Rule.new(0..1, "chomp", "__sr_readlines", ['"\n"']),
      named_captures: Rule.new(0..0, "symbolize_names", "__sr_named_captures", []),
      unpack: Rule.new(1..1, "offset", "__sr_unpack", []),
      unpack1: Rule.new(1..1, "offset", "__sr_unpack1", []),
      clone: Rule.new(0..0, "freeze", "__sr_clone", [])
    }.freeze

    # 足す関数。1行に1つの文だけを書く。意味論が挙動を定めない値では __sr_out_of_model で止まる
    HELPERS = {
      # 大文字の混じった "EVEN" は、CRuby では受け取り、Spinel では例外
      "__sr_half" => <<~'RUBY',
        def __sr_half(h)
          return :up if h.nil?
          s = h.is_a?(Symbol) ? h.to_s : h
          return :up if s == "up"
          return :even if s == "even"
          return :down if s == "down"
          __sr_out_of_model("round(half:) with a mode in upper case") if s.is_a?(String) && %w[up even down].include?(s.downcase)
          raise(ArgumentError, "invalid rounding mode: #{h}")
        end
      RUBY
      # Integer と Rational。up は半分を0から遠いほうに、low は0に近いほうに丸めた値。ちょうど半分のときだけ mode を見る
      "__sr_round_exact" => <<~'RUBY',
        def __sr_round_exact(x, digits, mode)
          up = x.round(digits)
          low = x.truncate(digits)
          return up if mode == :up || up == low || x - low != up - x
          return low if mode == :down
          (low / (up - low)).to_i.even? ? low : up
        end
      RUBY
      # CRuby の numeric.c の round_half_even・round_half_down（どちらも x の絶対値で計算する）
      "__sr_round_scaled" => <<~'RUBY',
        def __sr_round_scaled(x, scale, mode)
          a = x.abs
          whole = a >= 4503599627370496.0 ? a : a.floor.to_f
          if mode == :even
            rest = (a - whole) * scale
            f = rest >= 4503599627370496.0 ? rest : rest.floor.to_f
            u = whole * scale + f
            d = rest - f
            d = d > 0.5 ? 1.0 : d == 0.5 || (u + 0.5) / scale <= a ? u % 2.0 : 0.0
            r = whole * scale + (f + d)
          else
            r = a * scale
            r = r.round.to_f if r < 4503599627370496.0
            r = r - 1.0 if (r - 0.5) / scale >= a
          end
          x < 0.0 ? -r : r
        end
      RUBY
      # Infinity.round(half: :even) の例外は FloatDomainError の「NaN」
      "__sr_round_float" => <<~'RUBY',
        def __sr_round_float(x, digits, mode)
          return (x - x).to_i if x.infinite? && mode == :even && digits == 0
          return x.round(digits) if mode == :up || x.nan? || x.infinite? || x == 0.0
          return __sr_round_exact(x.to_i, digits, mode) if digits < 0
          return __sr_round_scaled(x, 1.0, mode).to_i if digits == 0
          e = Math.frexp(x)[1]
          return x if digits >= 17 - (e > 0 ? e / 4 : -(-e / 3) - 1)
          return 0.0 if digits < -(e > 0 ? e / 3 + 1 : -(-e / 4))
          return __sr_round_exact(x.to_r, digits, mode).to_f if digits > 14
          s = 10.0 ** digits
          __sr_round_scaled(x, s, mode) / s
        end
      RUBY
      # 桁を書かない Integer#round は、CRuby では half: の値を見ず、Spinel では調べる。食い違う値は対象外
      "__sr_round" => <<~'RUBY',
        def __sr_round(x, h)
          return x.round if x.nil?
          if x.is_a?(Integer)
            __sr_out_of_model("Integer#round with an unknown rounding mode") unless h.nil? || %w[up even down].include?(h.to_s)
            return x
          end
          return __sr_round_exact(x, 0, __sr_half(h)) if x.is_a?(Rational)
          return __sr_round_float(x, 0, __sr_half(h)) if x.is_a?(Float)
          __sr_out_of_model("round(half:) of this class")
        end
      RUBY
      "__sr_round_to" => <<~'RUBY',
        def __sr_round_to(x, digits, h)
          return x.round(digits) if x.nil?
          if x.is_a?(Rational) && !digits.is_a?(Integer)
            __sr_half(h)
            raise(TypeError, "not an integer")
          end
          if !digits.is_a?(Integer) && (x.is_a?(Integer) || x.is_a?(Float))
            raise(TypeError, "no implicit conversion from nil to integer") if digits.nil?
            raise(TypeError, "no implicit conversion of #{digits == true || digits == false ? digits : digits.class} into Integer") if digits == true || digits == false || digits.is_a?(String) || digits.is_a?(Symbol) || digits.is_a?(Array) || digits.is_a?(Hash)
            __sr_out_of_model("round(half:) with digits that are not a number") unless digits.is_a?(Float) || digits.is_a?(Rational)
            raise(RangeError, "float #{digits.nan? ? "NaN" : digits > 0 ? "Inf" : "-Inf"} out of range of integer") if digits.is_a?(Float) && (digits.nan? || digits.infinite?)
            digits = digits.to_i
          end
          return __sr_round_exact(x, digits, __sr_half(h)) if x.is_a?(Integer) || x.is_a?(Rational)
          return __sr_round_float(x, digits, __sr_half(h)) if x.is_a?(Float)
          __sr_out_of_model("round(half:) of this class")
        end
      RUBY
      # 1行の終わりの区切りを落とす。"\n" は、その前の "\r" も落とす（"\n" のない最後の行の "\r" は残る）
      "__sr_chomp" => <<~'RUBY',
        def __sr_chomp(line, sep)
          return line.delete_suffix(sep) unless sep == "\n"
          line.end_with?("\n") ? line.chomp : line
        end
      RUBY
      "__sr_separator" => <<~'RUBY',
        def __sr_separator(sep)
          __sr_out_of_model("chomp: with an empty separator or a limit") unless sep.is_a?(String) && !sep.empty?
        end
      RUBY
      "__sr_lines" => <<~'RUBY',
        def __sr_lines(s, sep, chomp)
          __sr_out_of_model("lines(chomp:) of this class") unless s.is_a?(String)
          return __sr_blank_lines(s, chomp ? true : false) if sep == ""
          return s.lines(sep) if sep.nil? || !chomp
          __sr_separator(sep)
          s.lines(sep).map { |line| __sr_chomp(line, sep) }
        end
      RUBY
      # 区切りが "" のとき（段落に分ける）
      "__sr_blank_lines" => StringFormPass::PARAGRAPHS.sub("__sr_paragraphs", "__sr_blank_lines").sub(/return [^;]*String\); /, "").gsub("; ", "\n"),
      "__sr_gets" => <<~'RUBY',
        def __sr_gets(io, sep, chomp)
          __sr_separator(sep)
          line = io.gets(sep)
          line.nil? || !chomp ? line : __sr_chomp(line, sep)
        end
      RUBY
      "__sr_readline" => <<~'RUBY',
        def __sr_readline(io, sep, chomp)
          __sr_separator(sep)
          line = io.readline(sep)
          chomp ? __sr_chomp(line, sep) : line
        end
      RUBY
      "__sr_readlines" => <<~'RUBY',
        def __sr_readlines(io, sep, chomp)
          __sr_separator(sep)
          lines = io.readlines(sep)
          chomp ? lines.map { |line| __sr_chomp(line, sep) } : lines
        end
      RUBY
      "__sr_named_captures" => <<~'RUBY',
        def __sr_named_captures(m, names)
          h = m.named_captures
          names ? h.transform_keys { |k| k.to_sym } : h
        end
      RUBY
      # `@` と `X` は、offset より前も見る
      "__sr_from" => <<~'RUBY',
        def __sr_from(s, format, offset)
          __sr_out_of_model("unpack(offset:) of these values") unless s.is_a?(String) && format.is_a?(String) && offset.is_a?(Integer) && !format.include?("@") && !format.include?("X")
          raise(RangeError, "bignum too big to convert into 'long'") if offset > 9223372036854775807 || offset < -9223372036854775808
          raise(ArgumentError, "offset can't be negative") if offset < 0
          raise(ArgumentError, "offset outside of string") if offset > s.bytesize
          s.byteslice(offset, s.bytesize - offset)
        end
      RUBY
      "__sr_unpack" => "def __sr_unpack(s, format, offset) = __sr_from(s, format, offset).unpack(format)\n",
      "__sr_unpack1" => "def __sr_unpack1(s, format, offset) = __sr_from(s, format, offset).unpack1(format)\n",
      # キーワードの Hash から name の値を取り出す。ほかのキーがあれば例外。right は、受け手 x がキーワードを受け取るクラスのものか
      "__sr_keyword" => <<~'RUBY',
        def __sr_keyword(x, right, h, name)
          return nil if x.nil?
          __sr_out_of_model("keyword arguments of this class") unless right
          extra = h.keys - [name]
          raise(ArgumentError, "unknown keyword#{extra.size > 1 ? "s" : ""}: #{extra.map { |k| k.inspect }.join(", ")}") unless extra.empty?
          h.fetch(name, nil)
        end
      RUBY
      # Kernel#Rational・Kernel#Complex。must が false なら、変換できない値は nil。読めるかどうかが確かな文字列だけ
      "__sr_rational" => <<~'RUBY',
        def __sr_rational(x, must)
          return x.to_r if x.is_a?(Integer) || x.is_a?(Rational) || x.is_a?(Float)
          if x.is_a?(String)
            return __sr_invalid(x, must) if x.match?(/\A\s*[-+]?(?:[^\d\s.+\-]|\d+[^\d\s._eE\/])/) || x == ""
            __sr_out_of_model("Rational() of this String") unless x.match?(/\A\s*[-+]?\d+(?:\.\d+)?(?:[eE][-+]?\d{1,2})?(?:\/\d+)?\s*\z/)
            return nil if !must && x.match?(/\/0+\s*\z/)
            return x.to_r
          end
          __sr_unconverted(x, "Rational", must)
        end
      RUBY
      "__sr_rational2" => <<~'RUBY',
        def __sr_rational2(a, b, must)
          return __sr_unconverted(nil, "Rational", must) if a.nil? || b.nil?
          x = __sr_unnumbered(a) ? nil : __sr_rational(a, must)
          y = __sr_unnumbered(b) ? nil : __sr_rational(b, must)
          return x / y unless x.nil? || y.nil?
          raise(TypeError, "not an integer") if must
          nil
        end
      RUBY
      "__sr_complex" => <<~'RUBY',
        def __sr_complex(x, must)
          return Complex(x) if x.is_a?(Integer) || x.is_a?(Rational) || x.is_a?(Float)
          return x if x.is_a?(Complex)
          if x.is_a?(String)
            return __sr_invalid(x, must) if x.match?(/\A\s*[-+]?(?:[^\d\s.+\-ijIJ]|[iI][nN][fF]|0[xX])/) || x == ""
            __sr_out_of_model("Complex() of this String") unless x.match?(/\A\s*[-+]?\d+(?:\.\d+)?(?:[-+](?:\d+(?:\.\d+)?)?i)?\s*\z/)
            return x.to_c
          end
          __sr_unconverted(x, "Complex", must)
        end
      RUBY
      # must でなくても、数でない値が1つ目だけなら TypeError。1つ目が数でなく2つ目が nil のときは、どちらのせいで例外になるかが
      # Spinel と違うので決めない
      "__sr_complex2" => <<~'RUBY',
        def __sr_complex2(a, b, must)
          __sr_out_of_model("Complex() of these values") if must && b.nil? && !a.nil? && (a.is_a?(String) || __sr_unnumbered(a))
          return __sr_unconverted(nil, "Complex", must) if a.nil? || b.nil?
          if [a, b].all? { |v| __sr_unnumbered(v) || v.is_a?(Integer) || v.is_a?(Rational) || v.is_a?(Float) }
            return nil if !must && __sr_unnumbered(b)
            raise(TypeError, "not a real") if __sr_unnumbered(a) || __sr_unnumbered(b)
            return Complex(a, b)
          end
          __sr_out_of_model("Complex() of these values")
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
          __sr_out_of_model("Rational() or Complex() of this class") unless __sr_unnumbered(x)
          raise(TypeError, "can't convert #{x.nil? || x.is_a?(TrueClass) || x.is_a?(FalseClass) ? x.inspect : x.class} into #{name}") if must
          nil
        end
      RUBY
      # 数でも文字列でもない値か。to_r・to_i などを持つかもしれない値（Time など）は決めない
      "__sr_unnumbered" => <<~'RUBY',
        def __sr_unnumbered(x)
          return false if x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational) || x.is_a?(Complex) || x.is_a?(String)
          __sr_out_of_model("Rational() or Complex() of this class") if x.is_a?(Numeric) || x.class.name == "Time" || __sr_convertible(x)
          true
        end
      RUBY
      # Hash.new の `**h`。知らないキーワードと、Integer でない capacity: は例外
      "__sr_capacity" => <<~'RUBY',
        def __sr_capacity(h, args)
          raise(ArgumentError, "wrong number of arguments (given #{args.size}, expected 0..1)") if args.size > 1
          extra = h.keys - [:capacity]
          raise(ArgumentError, "unknown keyword#{extra.size > 1 ? "s" : ""}: #{extra.map { |k| k.inspect }.join(", ")}") unless extra.empty?
          c = h.fetch(:capacity, 0)
          raise(TypeError, "no implicit conversion of String into Integer") if c.is_a?(String)
          __sr_out_of_model("Hash.new with this capacity") unless c.is_a?(Integer) && c < 1048576 && c > -1048576
        end
      RUBY
      "__sr_clone" => <<~'RUBY',
        def __sr_clone(x, freeze)
          raise(ArgumentError, "unexpected value for freeze: #{freeze.class}") unless freeze.nil? || freeze == true || freeze == false
          if x.nil? || x == true || x == false || x.is_a?(Numeric) || x.is_a?(Symbol)
            raise(ArgumentError, "can't unfreeze #{x.class}") if freeze == false
            return x
          end
          __sr_out_of_model("clone of a Hash with a default value") if x.is_a?(Hash) && !(x.default.nil? && x.default_proc.nil?)
          copy = x.is_a?(Hash) ? {}.merge(x) : x.dup
          copy.freeze if freeze || (freeze.nil? && x.frozen?)
          copy
        end
      RUBY
    }.transform_values { |d| d.lines.map(&:strip).join("; ") }.freeze

    # キーワードを、最後の引数の Hash として受け取る組み込みのメソッド。上の表のものと、キーワードを受け取るもの・ほかのメソッドに渡すものは除く
    TAKING = %i[round lines each_line named_captures unpack unpack1 clone sample shuffle shuffle! pack encode encode! new pop shift step send __send__ public_send
                exception full_message detailed_message warn raise fail call yield curry === [] instance_exec to_enum enum_for each each_entry each_with_index
                each_with_object each_slice each_cons with_index with_object tap then yield_self system exec spawn require load gets readline readlines
                open print printf format sprintf putc puts p display initialize method_missing respond_to_missing? initialize_clone initialize_copy initialize_dup
                instance_eval extend loop catch throw Integer Float Rational Complex String Array Hash proc lambda binding eval with members
                to_set lazy chunk_while slice_when chunk slice_before slice_after rand srand trap autoload select].freeze
    HASHES = ([Array, Hash, String, Symbol, Integer, Float, Rational, Range, MatchData, NilClass, Comparable, Enumerable].flat_map { |c| c.instance_methods(false) } +
              %i[select select!]).uniq.-(TAKING - %i[select]).to_h { [_1, true] }.freeze
    # キーワードを受け取る、上の表のほかの組み込みのメソッド（IO・Time・Thread など）
    KEYWORDED = %i[read_nonblock write_nonblock set_encoding accept_nonblock at now glob children each_child entries foreach popen pipe start compact
                   garbage_collect parameters linear_time? produce product enable bind_call compile timeout resume wait notify_all enq deq to_a reopen].to_h { [_1, true] }.freeze
    # このファイルが同じ名前のメソッドを定義しているとき、組み込みのほうもキーワードを最後の引数の Hash として受け取るか
    def self.own_target?(name) = name != :initialize && name != :new && (!TAKING.include?(name) || name == :rand) && !KEYWORDED[name]
    # clone が、中身と凍結のほかにも写すものがありうるファイル
    CLONED = /\bextend\b|singleton|compare_by_identity|\bdef (?!self\b)\w+\.|class\s*<<(?!\s*self\b)|\b(?:instance_eval|class_eval|instance_variable_set|allocate|Class\.new|Module\.new|OpenStruct|\w*Queue)\b/n
    # each_line の値を、続けて呼ぶメソッドが順に読むだけのもの
    READING = %i[map to_a each with_index each_with_index map! flat_map filter_map select filter reject each_with_object inject reduce find detect first count].freeze

    private

    def plan
      return unless @nodes.any? { |n| n.is_a?(Prism::KeywordHashNode) || (n.is_a?(Prism::CallNode) && (n.name == :clone || n.name == :%)) }
      return if @src.match?(/BasicObject|Delegat|\.args\b/n) || helpers_redefined? || core_opened?

      @own = own_names
      return if @own[:method_missing]

      @plain = plain_names

      @used = {}
      @converting = @nodes.any? { |n| n.is_a?(Prism::CallNode) && %i[Rational Complex].include?(n.name) && n.receiver.nil? && n.arguments&.arguments&.last.is_a?(Prism::KeywordHashNode) }
      @nodes.each { |n| call(n) if n.is_a?(Prism::CallNode) && !@edits[n] }
      prepend_definitions { HELPERS.keys.select { @used[_1] }.map { "#{helper_text(_1)};" }.join(" ") } unless @used.empty?
    end

    # 組み込みのクラスを開くか、String などを継承しているか（関数の中で呼ぶ組み込みのメソッドが、差し替えられていることがある）
    def core_opened?
      code.match?(/\b(?:prepend|refine)\b/n) || @nodes.any? do |n|
        # 書き換えが置いた File や IO の代わりは、ここで呼ぶ組み込みのクラスを変えない
        next false if stand_in?(n)
        next CORE_NAMES.include?(n.name) if n.is_a?(Prism::ModuleNode)

        n.is_a?(Prism::ClassNode) && (CORE_NAMES.include?(n.name) || (n.superclass.is_a?(Prism::ConstantReadNode) && %i[Array Hash String Integer Float Numeric Range].include?(n.superclass.name)))
      end
    end

    # Numeric の子クラスを書いていないファイルに Numeric の名前を足すと、coerce を持つクラスの書き換え（CoercePass）が諦める。
    # to_r などを定義しているファイルでは、組み込みの値のほかは決めない（定義し直した class なども呼ばない）
    def helper_text(name, text = HELPERS[name])
      return text unless name == "__sr_unnumbered"

      text = text.sub("x.is_a?(Numeric) || ", "") unless code.match?(/\bNumeric\b/)
      builtin = "!(x.is_a?(NilClass) || x.is_a?(TrueClass) || x.is_a?(FalseClass) || x.is_a?(Symbol) || x.is_a?(Array) || x.is_a?(Hash))"
      own_conversions? ? text.sub('x.class.name == "Time" || __sr_convertible(x)', builtin) : with_time_subclasses(text.sub(" || __sr_convertible(x)", ""))
    end

    def call(n)
      as = n.arguments&.arguments || []
      kh = as.last.is_a?(Prism::KeywordHashNode) ? as.last : nil
      pos = kh ? as[0..-2] : as
      # レシーバつきの puts などは、出力先が StringIO かもしれないので変えない
      return convert(n, pos, kh) if n.receiver.nil? && %i[Rational Complex].include?(n.name) && (kh || @converting) && !@own[n.name]
      return if kh && n.name == :new && n.receiver && !heredocs_in?(n) && made_by_new(n, pos, filled(kh))
      return own_call(n, pos, kh) if kh && @plain[n.name] && !heredocs_in?(n)
      return shared(n, pos, kh) if kh && @own[n.name] && SHARED.include?(n.name)
      return if @own[n.name] || heredocs_in?(n) || (n.receiver.nil? && !%i[p puts print format sprintf printf].include?(n.name))
      return named_format(n, pos[0], pos.drop(1), kh) if n.receiver.nil? && %i[format sprintf printf].include?(n.name) && kh
      return named_format(n, n.receiver, [], as[0]) if n.name == :% && as.size == 1 && as[0].is_a?(Prism::HashNode)

      els = kh ? filled(kh) : []
      return plain(n, pos) if kh && els.empty? && (n.receiver.nil? || HASHES[n.name] || RULES[n.name])
      return builtin_new(n, pos, els) if kh && n.name == :new
      return each_line(n, pos, els) if kh && (n.name == :each_line || (n.name == :lines && n.block))
      return ruled(n, pos, els) if RULES[n.name] && (kh || (n.name == :clone && as.empty?))

      hash_argument(n, pos, kh, els) if kh && (n.receiver ? value_method?(n) : true)
    end

    # このファイルのクラスにも、キーワードを取る同じ名前のメソッドがあっても、受け手のクラスで分けて書くもの
    SHARED = %i[round lines each_line step].freeze
    STEP = :"#{PREFIX}kw_step"

    # `(t = x; t.is_a?(Foo) ? t.round(half: :even) : __sr_round(t, :even))`
    def shared(n, pos, kh)
      return if n.safe_navigation? || n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode) || n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode) || heredocs_in?(n) || n.location.slice.include?("\n") || own_names(false)[n.name] || !kh.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.value && !e.value.is_a?(Prism::ImplicitNode) && read_only?(e.value) } || !pos.all? { read_only?(_1) }
      return if n.block.is_a?(Prism::BlockArgumentNode) && !read_only?(n.block.expression)

      owners = @nodes.select { |d| d.is_a?(Prism::DefNode) && d.name == n.name }.map { |d| [enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode, Prism::BlockNode), d.receiver] }
      return unless owners.all? { |c, r| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.constant_path.is_a?(Prism::ConstantReadNode) && enclosing(c, Prism::ClassNode, Prism::ModuleNode).nil? && (r.nil? ? true : r.is_a?(Prism::SelfNode)) }
      # クラスの関数は、下のクラスからも呼べる
      return if owners.any? { |c, r| r && @nodes.any? { |k| k.is_a?(Prism::ClassNode) && k.superclass.respond_to?(:name) && k.superclass.name == c.name } }

      # まだ定義していないクラスの値は、トップレベルの文にはない。def やブロックの中からは、いつ呼ばれるかわからない
      late = owners.select { |c, _| c.location.start_offset > n.location.start_offset }
      return if late.any? && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)

      owners -= late
      made = builtin_text(n, pos, kh) or return
      tests = owners.map { |c, r| [c.name, r] }.uniq { |c, r| [c, r.nil?] }
      @edits[n] = lambda do
        t = temp
        recv = text(n.receiver)
        with = @edits[n.receiver]
        @edits[n.receiver] = -> { t }
        other = made.call
        with ? @edits[n.receiver] = with : @edits.delete(n.receiver)
        own = "#{t}.#{n.name}(#{render(n.arguments.location.start_offset, n.arguments.location.end_offset, [n.arguments])}#{", #{text(n.block)}" if n.block.is_a?(Prism::BlockArgumentNode)})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}"
        next "(#{t} = (#{recv}); #{other})" if tests.empty?

        "(#{t} = (#{recv}); #{tests.map { |c, r| r ? "#{t} == #{c}" : "#{t}.is_a?(#{c})" }.join(" || ")} ? #{own} : #{other})"
      end
    end

    # 受け手が組み込みのクラスの値のときの文面を作る手続き。読めない形なら nil
    def builtin_text(n, pos, kh)
      if n.name == :step
        ks = kh.elements.map { _1.key.unescaped }
        return nil unless (ks - %w[to by]).empty? && ks.uniq.size == ks.size && (pos.empty? || (pos.size == 1 && ks == %w[by])) && !splats?(pos) && !n.block.is_a?(Prism::BlockArgumentNode)

        return lambda do
          args = [*(pos.empty? ? [] : [":to", text(pos[0])]), *kh.elements.flat_map { [":#{_1.key.unescaped}", text(_1.value)] }]
          "#{text(n.receiver)}.#{STEP}(#{args.join(", ")})#{" #{text(n.block)}" if n.block}"
        end
      end
      n.name == :each_line || (n.name == :lines && n.block) ? each_line(n, pos, filled(kh)) : ruled(n, pos, filled(kh))
      made = @edits.delete(n)
      made
    end

    # 空の `**{}` を除いた組
    def filled(kh) = kh.elements.reject { |e| e.is_a?(Prism::AssocSplatNode) && e.value.is_a?(Prism::HashNode) && e.value.elements.empty? }

    # このファイルが `def` だけで定義し、どの `def` もキーワードを受け取らないメソッドの名前。渡したキーワードは、最後の位置の引数の Hash になる
    def plain_names
      return {} if code.match?(/\bruby2_keywords\b/n)

      others = own_names(false)
      @nodes.grep(Prism::DefNode).group_by(&:name).select do |name, ds|
        !others[name] && ds.all? { |d| (q = d.parameters).nil? || (q.keywords.empty? && q.keyword_rest.nil? && !q.rest.is_a?(Prism::ImplicitRestNode)) }
      end.transform_values { true }
    end

    # このファイルのメソッドと同じ名前の、キーワードを Hash として受け取るメソッドに渡すもの。受け手がどのクラスでも、Hash を1つ渡すのと同じ
    def own_call(n, pos, kh)
      return if !self.class.own_target?(n.name) || class_function?(n)
      # Set#merge はキーワードを断る
      return if n.name == :merge && code.match?(/\bSet\b|\bto_set\b/n)
      return if @own[:each] && Enumerable.method_defined?(n.name)

      els = filled(kh)
      return plain(n, pos) if els.empty?
      # 組み込みにない名前は、名前だけで決まる（KeywordPass）
      return if !BUILTIN[n.name] && els.any?(Prism::AssocNode) && splat_hash?(els)

      hash_argument(n, pos, kh, els)
    end

    # `C.new(…, **h)`。書き換えたら true
    def made_by_new(n, pos, els)
      r = n.receiver
      return false if els.empty? || @own[:new] || @own[:allocate] || n.safe_navigation? || pos.any?(Prism::ForwardingArgumentsNode) || repeated_keys?(els)
      return class_new(n, pos, els) if r.is_a?(Prism::CallNode) && r.name == :class && r.receiver && r.arguments.nil? && els.all?(Prism::AssocNode)
      return false unless els.any?(Prism::AssocSplatNode) && els.none? { |e| e.is_a?(Prism::AssocSplatNode) && e.value.nil? }
      return hash_new(n, pos, els) if r.is_a?(Prism::ConstantReadNode) && r.name == :Hash
      return false unless els.all?(Prism::AssocSplatNode)

      if r.is_a?(Prism::ConstantReadNode)
        return false unless @plain[:initialize] && own_initialize?(r.name)

        hash_argument(n, pos, n.arguments.arguments.last, els)
      elsif r.is_a?(Prism::LocalVariableReadNode) && n.block.nil? && !n.location.slice.include?("\n")
        # クラスが値として渡ってくるとき。キーワードがなければ、位置の引数だけの呼び出しと同じ
        bound(n, pos, els) { |args, h, recv| "#{h}.empty? ? #{call_text(n, args, recv)} : __sr_out_of_model(\"keyword arguments of new of a class that is a value\")" }
      end
      @edits.key?(n)
    end

    def own_initialize?(name)
      cs = @nodes.select { |c| c.is_a?(Prism::ClassNode) && c.name == name }
      cs.size == 1 && @nodes.any? { |d| d.is_a?(Prism::DefNode) && d.name == :initialize && owner_class(d).equal?(cs[0]) }
    end

    def hash_new(n, pos, els)
      return false if n.block || n.location.slice.include?("\n")

      use("__sr_capacity")
      bound(n, pos, els) { |args, h, _| "__sr_capacity(#{h}, [#{args.join(", ")}]); Hash.new#{"(#{args.join(", ")})" unless args.empty?}" }
      true
    end

    # `x.class.new(k: v)`。x のクラスが、同じメンバーの Data のどれかのときだけ
    def class_new(n, pos, els)
      return false unless pos.empty? && n.block.nil? && els.all? { |e| e.key.is_a?(Prism::SymbolNode) } && !n.location.slice.include?("\n")

      keys = els.map { _1.key.unescaped }.sort
      made = @root.statements.body.grep(Prism::ConstantWriteNode).select do |c|
        v = c.value
        v.is_a?(Prism::CallNode) && v.name == :define && v.receiver.is_a?(Prism::ConstantReadNode) && v.receiver.name == :Data && v.block.nil? &&
          (v.arguments&.arguments || []).then { |as| as.all?(Prism::SymbolNode) && as.map(&:unescaped).sort == keys }
      end
      return false if made.empty?

      @edits[n] = lambda do
        t = temp
        "(#{t} = #{text(n.receiver)}; #{made.map { |c| "#{t} == #{c.name} ? #{call_text(n, [pairs_text(els)], c.name)} : " }.join}__sr_out_of_model(\"keyword arguments of new of this class\"))"
      end
      true
    end

    # 組み込みのクラスの関数（`Time.at`）かもしれない呼び出し
    def class_function?(n)
      r = n.receiver
      return false unless r.is_a?(Prism::ConstantPathNode) || (r.is_a?(Prism::ConstantReadNode) && r.name.match?(/[a-z]/) || r.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(r.name))

      BUILTIN[n.name] && !(r.is_a?(Prism::ConstantReadNode) && @nodes.any? { |c| (c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ModuleNode)) && c.name == r.name })
    end

    # 組み込みの値のメソッドか。クラスの関数（`Time.at`・`Dir.entries`）と、このファイルの each に引数を渡す Enumerable のメソッドは違う
    def value_method?(n)
      return false if n.receiver.is_a?(Prism::ConstantPathNode) || (n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name.match?(/[a-z]/))

      HASHES[n.name] && !(@own[:each] && Enumerable.method_defined?(n.name))
    end

    # 受け手・引数・ブロックから、呼び出しの文面を作る
    def call_text(n, args, recv = n.receiver && text(n.receiver))
      "#{"#{recv}#{n.call_operator}" if recv}#{n.name}(#{args.join(", ")})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}".b
    end

    # 空の `**{}` は何も渡さない
    def plain(n, pos)
      @edits[n] = -> { call_text(n, pos.map { text(_1) }) } unless n.block.is_a?(Prism::BlockArgumentNode)
    end

    # els が書いた `key: 値` 1つだけなら、その組
    def only(els, *names)
      els.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && names.include?(e.key.unescaped) } && !repeated_keys?(els) ? els : nil
    end

    # `Rational(x, exception: false)`・`Complex(x, exception: false)`。このファイルに1つでもあれば、`exception:` のない呼び出しも同じ関数にする
    def convert(n, pos, kh)
      e = kh && only(kh.elements, "exception")&.first
      return if kh && !(e && (e.value.is_a?(Prism::TrueNode) || e.value.is_a?(Prism::FalseNode))) || n.block || splats?(pos) || !pos.size.between?(1, 2) || heredocs_in?(n)

      h = "__sr_#{n.name.downcase}#{"2" if pos.size == 2}"
      use(h)
      @edits[n] = -> { "#{h}(#{[*pos.map { text(_1) }, e ? text(e.value) : "true"].join(", ")})" }
    end

    def splats?(pos) = pos.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

    def use(helper)
      return if @used[helper]

      @used[helper] = true
      HELPERS.fetch(helper).scan(/\b__sr_\w+/).uniq.each { |h| use(h) if HELPERS.key?(h) }
    end

    def ruled(n, pos, els)
      r = RULES[n.name]
      kw = only(els, r.keyword) || (options?(n, pos, els) ? [] : nil)
      return if kw.nil? || n.block || splats?(pos) || !r.positional.cover?(pos.size) || n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode)
      # 特異メソッドと、写すときに呼ばれるメソッド。gets は、呼んだところの `$_` に入れる
      return if n.name == :clone && (%i[initialize_clone initialize_dup dup freeze].any? { @own[_1] } || code.match?(CLONED))
      # メモリの使い方を見るプログラムでは、足した関数が作る値も数えられる
      return if code.match?(/\bObjectSpace\b|\bGC\.(?!start\b)/n)
      return if %i[gets readline].include?(n.name) && code.match?(/\$_\b|\$LAST_READ_LINE/n)

      h = r.helper
      h = "__sr_round_to" if n.name == :round && !pos.empty?
      use(h)
      use("__sr_keyword") if kw.empty? && els.any?
      @edits[n] = lambda do
        given = if kw.any? then value_text(kw[0])
                else els.empty? ? "nil" : "__sr_keyword(#{text(n.receiver)}, #{text(n.receiver)}.is_a?(#{KLASS.fetch(n.name)}), #{hash_text(els)}, :#{r.keyword})"
                end
        # 桁を書かない Integer#round は、キーワードを調べない
        given = "(#{text(n.receiver)}.is_a?(Integer) ? (#{hash_text(els)}; nil) : #{given})" if n.name == :round && pos.empty? && kw.empty? && els.any?
        args = pos.map { text(_1) } + r.missing.drop(pos.size) + [given]
        next "#{h}(#{[text(n.receiver), *args].join(", ")})" unless n.safe_navigation?

        t = temp
        "((#{t} = #{text(n.receiver)}).nil? ? nil : #{h}(#{[t, *args].join(", ")}))"
      end
    end

    # キーワードを Hash にまとめて調べる形（`**h`、知らないキーワード）。受け手と位置の引数を2回読むか、調べる順が変わるので、読むだけのもの・書いた値だけ
    KLASS = { round: "Numeric", lines: "String", unpack: "String", unpack1: "String" }.freeze
    def options?(n, pos, els)
      KLASS.key?(n.name) && !n.safe_navigation? && read_only?(n.receiver) && pos.all? { constant?(_1) } && splat_hash?(els)
    end

    # ブロックのある each_line は、分けた行を順に渡して受け手を返す（CRuby も、回す前の中身を写しておく）
    def each_line(n, pos, els)
      kw = only(els, "chomp")
      return if kw.nil? || kw.size != 1 || n.safe_navigation? || splats?(pos) || pos.size > 1 || n.block.is_a?(Prism::BlockArgumentNode)
      return if n.block.nil? && !((c = @parent[n]).is_a?(Prism::CallNode) && c.receiver.equal?(n) && READING.include?(c.name))

      use("__sr_lines")
      list = ->(s) { "__sr_lines(#{[s, *(pos.empty? ? ['"\n"'] : [text(pos[0])]), value_text(kw[0])].join(", ")})" }
      return lines_block(n, list) if n.block

      @edits[n] = -> { "#{list[text(n.receiver)]}.each" }
    end

    # 行の配列 list を回して、受け手を返す。ブロックの break は、その値を返す
    def lines_block(n, list)
      breaks = descendants(n.block).select { |b| b.is_a?(Prism::BreakNode) && enclosing(b, Prism::BlockNode, Prism::LambdaNode, Prism::WhileNode, Prism::UntilNode, Prism::ForNode).equal?(n.block) }
      stopped = temp if breaks.any?
      breaks.each { |b| @edits[b] = -> { "(#{stopped} = true; break#{" #{text(b.arguments)}" if b.arguments})" } }
      @edits[n] = lambda do
        t = temp
        next "(#{t} = #{text(n.receiver)}; #{list[t]}.each #{text(n.block)}; #{t})" unless stopped

        v = temp
        "(#{t} = #{text(n.receiver)}; #{stopped} = false; #{v} = #{list[t]}.each #{text(n.block)}; #{stopped} ? #{v} : #{t})"
      end
    end

    # String.new の capacity: と encoding:、Hash.new の capacity:。書いた値だけ
    def builtin_new(n, pos, els)
      return unless n.receiver.is_a?(Prism::ConstantReadNode) && !own_constant?(n.receiver.name) && !splats?(pos) && !n.safe_navigation?

      kw = only(els, *{ String: %w[capacity encoding], Hash: %w[capacity] }.fetch(n.receiver.name) { return }) or return
      by = kw.to_h { |e| [e.key.unescaped, e.value] }
      return if by.key?("capacity") && !(by["capacity"].is_a?(Prism::IntegerNode) && by["capacity"].value.between?(0, 1 << 20))

      enc = by["encoding"]
      return unless enc.nil? || enc.is_a?(Prism::StringNode) || (enc.is_a?(Prism::ConstantPathNode) && enc.parent.is_a?(Prism::ConstantReadNode) && enc.parent.name == :Encoding)

      @edits[n] = lambda do
        made = "#{n.receiver.name}.new#{"(#{pos.map { text(_1) }.join(", ")})" unless pos.empty?}#{" #{text(n.block)}" if n.block}"
        enc ? "#{made}.force_encoding(#{text(enc)})" : "(#{made})"
      end
    end

    # キーワードを Hash の引数にする
    def hash_argument(n, pos, kh, els)
      # SizedQueue#push は timeout: を受け取る
      return if %i[push << append].include?(n.name) && @src.include?("Queue")
      return if n.attribute_write? || repeated_keys?(els) || els.any? { |e| e.is_a?(Prism::AssocSplatNode) && e.value.nil? } || (kh && pos.any?(Prism::SplatNode) && uncopied?(n)) || pos.any?(Prism::ForwardingArgumentsNode)
      return if %i[format sprintf printf].include?(n.name)

      if els.any?(Prism::AssocNode)
        made = -> { els.any?(Prism::AssocSplatNode) ? hash_text(els) : "{#{pairs_text(els)}}" }
        return @edits[kh] = made if n.opening_loc && kh.location.slice.count("\n").zero?
        return if n.block.is_a?(Prism::BlockArgumentNode)

        return @edits[n] = -> { call_text(n, pos.map { text(_1) } + [instance_exec(&made)]) }
      end
      # `**h` だけなら、空のときは何も渡さない。ブロックは2か所に写すので、行の数が変わらない1行のものだけ。`&x` の to_proc が Hash を変えるかもしれないファイルも読まない
      return if n.safe_navigation? || n.location.slice.include?("\n") || (n.block.is_a?(Prism::BlockArgumentNode) && (n.block.expression.nil? || @own[:to_proc]))

      bound(n, pos, els) do |args, h, recv, block|
        "#{h}.empty? ? #{call_text(n, args + block, recv)} : #{call_text(n, args + [h] + block, recv)}"
      end
    end

    # 受け手・位置の引数・キーワードの Hash・`&b` を順に評価して変数に入れ、それを使う式を yield の値にする
    def bound(n, pos, els)
      @edits[n] = lambda do
        pre = []
        bind = ->(e) { constant?(e) || e.is_a?(Prism::ConstantReadNode) ? text(e) : temp.tap { |t| pre << "#{t} = #{text(e)}" } }
        recv = n.receiver && bind[n.receiver]
        args = pos.map { |a| a.is_a?(Prism::SplatNode) ? "*#{temp.tap { |t| pre << "#{t} = #{splat_array_text([a])}" }}" : bind[a] }
        h = temp
        pre << "#{h} = #{hash_text(els)}"
        block = n.block.is_a?(Prism::BlockArgumentNode) ? ["&#{bind[n.block.expression]}"] : []
        "(#{pre.join("; ")}; #{yield(args, h, recv, block)})"
      end
    end

    DIRECTIVE = /%(?<before>[-+ #0-9.]*)(?:<(?<name>[^>]*)>(?<after>[-+ #0-9.]*)(?<type>[a-zA-Z])|\{(?<braced>[^}]*)\}|(?<percent>%)|(?<other>.|\z))/m

    # 書いた書式の `%<x>5d`・`%{x}` を、順番の引数に直す
    def named_format(n, string, rest, hash)
      return unless string.is_a?(Prism::StringNode) && rest.empty? && n.block.nil? && !heredoc?(string) && string.unescaped.valid_encoding? && string.unescaped.match?(/%[^%a-zA-Z]*[<{]/)
      return unless hash.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) } && !repeated_keys?(hash.elements)

      by = hash.elements.to_h { |e| [e.key.unescaped, e] }
      order = []
      plain = string.unescaped.gsub(DIRECTIVE) do
        m = Regexp.last_match
        next m[0] if m[:percent] && m[:before].empty?

        name = m[:name] || m[:braced]
        return if name.nil? || !by.key?(name)

        order << name
        "%#{m[:before]}#{m[:after]}#{m[:type] || "s"}"
      end
      @edits[n] = lambda do
        pre = []
        still = by.each_value.all? { |e| read_only?(e.value) }
        values = by.transform_values { |e| still ? value_text(e) : temp.tap { |t| pre << "#{t} = #{value_text(e)}" } }
        made = "#{n.receiver ? "format" : n.name}(#{[plain.inspect.gsub("\\e", "\\x1B").b, *order.map { values[_1] }].join(", ")})"
        pre.empty? ? made : "(#{pre.join("; ")}; #{made})"
      end
    end
  end
end
