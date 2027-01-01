# frozen_string_literal: true

require_relative "source_rewrite_builtin_keywords"

# 前の段が読める形にできなかった、組み込みのメソッドに渡すキーワード引数（docs/decisions/2026-12-25-keyword-calls.md）
module SourceRewrite
  # BuiltinKeywordPass は、キーワードを文面で並べ直す。値が式のとき・`**h` のとき・知らないキーワードのときは、受け手と位置の引数とキーワードの Hash を
  # 順に渡す関数にして、実行時に CRuby と同じ順で調べる。
  #
  #   s.encode("US-ASCII", undef: mode)    __sr_kw_encode(s, ["US-ASCII"], {undef: mode})
  #   x.clone(**h)                         __sr_kw_clone(x, [], {}.merge(h))
  #
  # ほかの段が全部すんだ後に使うので、ここで書き換えるのは、残っていれば読めない呼び出しだけ。
  class KeywordCallPass < BuiltinKeywordPass
    # 受け手を取る関数にする、組み込みのメソッド
    VALUES = %i[round lines named_captures unpack unpack1 clone encode encode! detailed_message gets readline readlines].to_h { [_1, "__sr_kw_#{_1.to_s.sub("!", "_self")}"] }.freeze
    # クラスを書いた new
    NEWS = { String: "__sr_kw_string_new", Hash: "__sr_kw_hash_new" }.freeze
    # キーワードを取らない、組み込みのモジュールの関数（知らないキーワードは、最後の引数の Hash になる）
    MATH = %i[Math].freeze
    # 例外のクラスの、キーワードつきの new
    FIELDS = { KeyError: %w[receiver key], FrozenError: %w[receiver], NameError: %w[receiver], NoMethodError: %w[receiver], NoMatchingPatternKeyError: %w[matchee key] }.freeze

    MORE = {
      "__sr_options" => <<~'RUBY',
        def __sr_options(h, names)
          extra = h.keys - names
          raise(ArgumentError, "unknown keyword#{extra.size > 1 ? "s" : ""}: #{extra.map { |k| k.inspect }.join(", ")}") unless extra.empty?
          nil
        end
      RUBY
      "__sr_kw_given" => <<~'RUBY',
        def __sr_kw_given(a, min, max)
          raise(ArgumentError, "wrong number of arguments (given #{a.size}, expected #{min == max ? min : "#{min}..#{max}"})") if a.size < min || a.size > max
        end
      RUBY
      "__sr_kw_round" => <<~'RUBY',
        def __sr_kw_round(x, a, h)
          return x.round if a.empty? && h.empty?
          return x.round(a[0]) if a.size == 1 && h.empty?
          __sr_out_of_model("round with keyword arguments of this class") unless x.is_a?(Integer) || x.is_a?(Float) || x.is_a?(Rational)
          __sr_options(h, [:half]) if x.is_a?(Rational)
          __sr_kw_given(a, 0, 1)
          return x if a.empty? && x.is_a?(Integer) && h.keys == [:half] && __sr_round(x, h[:half]) == x
          __sr_options(h, [:half])
          a.empty? ? __sr_round(x, h[:half]) : __sr_round_to(x, a[0], h[:half])
        end
      RUBY
      "__sr_kw_lines" => <<~'RUBY',
        def __sr_kw_lines(x, a, h)
          __sr_out_of_model("lines with keyword arguments of this class") unless x.is_a?(String)
          __sr_kw_given(a, 0, 1)
          __sr_options(h, [:chomp])
          sep = a.empty? ? "\n" : a[0]
          h[:chomp] ? __sr_lines(x, sep, true) : x.lines(sep)
        end
      RUBY
      # 大きさのわからない Enumerator。引数はまだ調べない
      "__sr_kw_lines_size" => <<~'RUBY',
        def __sr_kw_lines_size(x, a, h)
          __sr_out_of_model("each_line with keyword arguments of this class") unless x.is_a?(String)
          nil
        end
      RUBY
      "__sr_kw_named_captures" => <<~'RUBY',
        def __sr_kw_named_captures(x, a, h)
          __sr_out_of_model("named_captures with keyword arguments of this class") unless x.class == MatchData
          __sr_kw_given(a, 0, 0)
          __sr_options(h, [:symbolize_names])
          __sr_named_captures(x, h[:symbolize_names])
        end
      RUBY
      "__sr_kw_unpack" => <<~'RUBY',
        def __sr_kw_unpack(x, a, h)
          __sr_out_of_model("unpack with keyword arguments of these values") unless x.is_a?(String) && a.size == 1
          __sr_options(h, [:offset])
          h.empty? ? x.unpack(a[0]) : __sr_unpack(x, a[0], h[:offset])
        end
      RUBY
      "__sr_kw_unpack1" => <<~'RUBY',
        def __sr_kw_unpack1(x, a, h)
          __sr_out_of_model("unpack1 with keyword arguments of these values") unless x.is_a?(String) && a.size == 1
          __sr_options(h, [:offset])
          h.empty? ? x.unpack1(a[0]) : __sr_unpack1(x, a[0], h[:offset])
        end
      RUBY
      "__sr_kw_clone" => <<~'RUBY',
        def __sr_kw_clone(x, a, h)
          __sr_kw_given(a, 0, 0)
          __sr_options(h, [:freeze])
          __sr_clone(x, h[:freeze])
        end
      RUBY
      "__sr_kw_gets" => <<~'RUBY',
        def __sr_kw_gets(x, a, h)
          __sr_out_of_model("gets with keyword arguments and these values") unless a.size < 2 && (h.keys - [:chomp]).empty?
          __sr_gets(x, a.empty? ? "\n" : a[0], h[:chomp])
        end
      RUBY
      "__sr_kw_readline" => <<~'RUBY',
        def __sr_kw_readline(x, a, h)
          __sr_out_of_model("readline with keyword arguments and these values") unless a.size < 2 && (h.keys - [:chomp]).empty?
          __sr_readline(x, a.empty? ? "\n" : a[0], h[:chomp])
        end
      RUBY
      "__sr_kw_readlines" => <<~'RUBY',
        def __sr_kw_readlines(x, a, h)
          __sr_out_of_model("readlines with keyword arguments and these values") unless a.size < 2 && (h.keys - [:chomp]).empty?
          __sr_readlines(x, a.empty? ? "\n" : a[0], h[:chomp])
        end
      RUBY
      # 変換先・変換元の名前。US-ASCII・UTF-8・ASCII-8BIT だけ
      "__sr_encoding_name" => <<~'RUBY',
        def __sr_encoding_name(e)
          s = e.is_a?(String) ? e.upcase : e.to_s
          return "UTF-8" if s == "UTF-8"
          return "US-ASCII" if s == "US-ASCII" || s == "ASCII"
          return "ASCII-8BIT" if s == "ASCII-8BIT" || s == "BINARY"
          __sr_out_of_model("encode with options to or from this encoding")
        end
      RUBY
      # 知らないキーは無視する。replace: があれば、undef: も :replace と同じになる。xml:・fallback: と、改行の指定が重なるものは扱わない
      "__sr_encoded" => <<~'RUBY',
        def __sr_encoded(x, a, h)
          __sr_out_of_model("encode with keyword arguments of these values") unless x.class == String && a.size < 3
          __sr_out_of_model("encode with these options") if h.key?(:xml) || h.key?(:fallback) || h.key?(:newline)
          raise(ArgumentError, "unknown value for invalid character option") unless h[:invalid].nil? || :replace == h[:invalid]
          raise(ArgumentError, "unknown value for undefined character option") unless h[:undef].nil? || :replace == h[:undef]
          rep = h[:replace]
          raise(TypeError, "no implicit conversion of #{rep.class} into String") if rep.is_a?(Integer) || rep.is_a?(Symbol)
          __sr_out_of_model("encode with this replacement") unless rep.nil? || (rep.is_a?(String) && rep.ascii_only?)
          from = a.size == 2 ? __sr_encoding_name(a[1]) : (x.ascii_only? ? "UTF-8" : __sr_encoding_name(x.encoding))
          to = a.empty? ? from : __sr_encoding_name(a[0])
          lines = [:universal_newline, :lf_newline, :crlf_newline, :cr_newline].select { |k| h[k] }
          __sr_out_of_model("encode with two newline options") if lines.size > 1
          s = a.empty? && x.ascii_only? ? String.new(x) : __sr_transcoded(x, from, to, !h[:invalid].nil?, !h[:undef].nil? || !rep.nil?, rep, lines.empty?)
          return s if lines.empty?
          return s.gsub("\r\n", "\n").gsub("\r", "\n") if lines[0] == :universal_newline || lines[0] == :lf_newline
          s.gsub("\n", lines[0] == :cr_newline ? "\r" : "\r\n")
        end
      RUBY
      # 中身のバイトを変えずに、エンコーディングを to にした新しい String。意味論は ASCII だけの文字列の UTF-8 と US-ASCII を分けず、
      # encoding を尋ねると対象外で止まる（docs/decisions/2026-12-19-byte-strings.md）。b.chr は、CRuby では US-ASCII になる
      "__sr_tagged" => <<~'RUBY',
        def __sr_tagged(s, to)
          return s.b if to == "ASCII-8BIT"
          return s.dup.force_encoding("UTF-8") if to == "UTF-8"
          __sr_out_of_model("a String in US-ASCII with other bytes") unless s.ascii_only?
          s.bytes.map { |b| b.chr }.join
        end
      RUBY
      "__sr_transcoded" => <<~'RUBY',
        def __sr_transcoded(x, from, to, invalid, undefined, rep, plain)
          return __sr_tagged(x, to) if x.ascii_only?
          if from == to
            __sr_out_of_model("newline options with broken text") unless plain || x.valid_encoding?
            return __sr_tagged(invalid ? x.scrub(rep.nil? ? (to == "UTF-8" ? "\uFFFD" : "?") : rep) : x, to)
          end
          rep = (to == "UTF-8" ? "\uFFFD" : "?") if rep.nil?
          bad = from == "UTF-8" ? invalid : (from == "US-ASCII" ? invalid : undefined)
          return x.b.encode(to, from) if from != "UTF-8" && !bad
          return __sr_tagged(x.bytes.map { |b| b < 128 ? b.chr : rep }.join, to) if from != "UTF-8"
          s = __sr_tagged(x, from)
          broken = !s.valid_encoding?
          wide = s.scrub("").bytes.any? { |b| b > 127 }
          __sr_out_of_model("encode of broken text with characters to replace") if broken && wide && invalid != undefined
          return s.encode(to) if (!invalid && broken) || (!undefined && wide)
          __sr_tagged(s.scrub(rep).each_char.map { |c| c.ascii_only? ? c : rep }.join, to)
        end
      RUBY
      "__sr_kw_encode" => "def __sr_kw_encode(x, a, h) = __sr_encoded(x, a, h)\n",
      "__sr_kw_encode_self" => <<~'RUBY',
        def __sr_kw_encode_self(x, a, h)
          x.replace(x) if x.class == String
          s = __sr_encoded(x, a, h)
          x.replace(s)
        end
      RUBY
      "__sr_kw_string_new" => <<~'RUBY',
        def __sr_kw_string_new(a, h)
          __sr_kw_given(a, 0, 1)
          __sr_options(h, [:encoding, :capacity])
          raise(TypeError, "no implicit conversion #{a[0].nil? ? "of nil" : "of #{a[0].class}"} into String") if a.size == 1 && (a[0].nil? || a[0].is_a?(Integer) || a[0].is_a?(Symbol) || a[0].is_a?(Array) || a[0].is_a?(Hash))
          __sr_out_of_model("String.new of this value") unless a.empty? || a[0].is_a?(String)
          e = h[:encoding]
          if h.key?(:encoding) && !e.is_a?(String)
            raise(TypeError, "no implicit conversion of #{e.nil? ? "nil" : e.class} into String") if e.nil? || e.is_a?(Integer) || e.is_a?(Symbol)
            __sr_out_of_model("String.new with this encoding") unless e.class == Encoding
          end
          String.new.force_encoding(e) if h.key?(:encoding)
          __sr_kw_size(h[:capacity]) if h.key?(:capacity)
          s = a.empty? ? String.new : String.new(a[0])
          h.key?(:encoding) ? s.force_encoding(e) : s
        end
      RUBY
      "__sr_kw_size" => <<~'RUBY',
        def __sr_kw_size(c)
          raise(TypeError, "no implicit conversion from nil to integer") if c.nil?
          raise(TypeError, "no implicit conversion of #{c.class} into Integer") if c.is_a?(String) || c.is_a?(Symbol) || c.is_a?(Array) || c.is_a?(Hash)
          __sr_out_of_model("this capacity") unless c.is_a?(Integer) && c < 1048576 && c > -1048576
        end
      RUBY
      "__sr_kw_hash_new" => <<~'RUBY',
        def __sr_kw_hash_new(a, h)
          __sr_kw_given(a, 0, 1)
          __sr_options(h, [:capacity])
          __sr_kw_size(h[:capacity]) if h.key?(:capacity)
          a.empty? ? {} : Hash.new(a[0])
        end
      RUBY
      "__sr_kw_detailed_message" => <<~'RUBY',
        def __sr_kw_detailed_message(x, a, h)
          __sr_out_of_model("detailed_message with keyword arguments of this class") unless x.is_a?(Exception) && a.empty?
          v = h[:highlight]
          raise(ArgumentError, "expected true or false as highlight: #{v.inspect}") unless v.nil? || true == v || false == v
          m = x.message
          return m.empty? && x.class != RuntimeError ? x.class.to_s : x.detailed_message unless v
          return "\e[1;4m#{x.class}\e[m" if m.empty? && x.class != RuntimeError
          return "\e[1;4munhandled exception\e[m" if m.empty?
          i = m.index("\n")
          s = "\e[1m#{i.nil? ? m : m[0, i]} (\e[1;4m#{x.class}\e[m\e[1m)\e[m"
          return s if i.nil? || i + 1 == m.size
          "#{s}\n#{m[i + 1, m.size].split("\n", -1).map { |l| l.empty? ? l : "\e[1m#{l}\e[m" }.join("\n")}"
        end
      RUBY
      "__sr_kw_must" => <<~'RUBY',
        def __sr_kw_must(h)
          __sr_options(h, [:exception])
          v = h.fetch(:exception, true)
          raise(ArgumentError, "expected true or false as exception: #{v.inspect}") unless true == v || false == v
          v
        end
      RUBY
      # 出力先は標準エラー出力なので、uplevel: が足す行の番号は比べない
      "__sr_kw_warn" => <<~'RUBY',
        def __sr_kw_warn(a, h)
          __sr_options(h, [:uplevel, :category])
          up = h[:uplevel]
          __sr_out_of_model("warn with these options") unless h[:category].nil? && (up.nil? || up.is_a?(Integer))
          raise(ArgumentError, "negative level (#{up})") if !up.nil? && up < 0 && !a.empty?
          a.flatten.each { |m| "#{m}" }
          nil
        end
      RUBY
      "__sr_kw_error" => <<~'RUBY',
        def __sr_kw_error(k, a, h, names)
          __sr_options(h, names)
          a.empty? ? k.new : k.new(a[0])
        end
      RUBY
      "__sr_kw_missing" => "def __sr_kw_missing(done, name) = raise(KeyError, \"key\#{name} not found\")\n",
      "__sr_kw_mixed" => "def __sr_kw_mixed(done, message) = raise(ArgumentError, message)\n"
    }.transform_values { |d| d.lines.map(&:strip).join("; ") }.freeze
    ALL = HELPERS.merge(MORE).freeze

    private

    def plan
      return unless @nodes.any?(Prism::KeywordHashNode)
      return if @src.match?(/BasicObject|Delegat/n) || helpers_redefined? || code.match?(/\b(?:prepend|refine)\b/n)

      @own = own_names
      return if @own[:method_missing]

      @closed = closed_names
      @taking = keyword_names
      @used = {}
      @nodes.grep(Prism::CallNode).each { |n| call(n) if !@edits[n] && n.arguments&.arguments&.last.is_a?(Prism::KeywordHashNode) }
      made = @nodes.grep(Prism::DefNode).to_h { [_1.name.to_s, true] }
      names = ALL.keys.select { @used[_1] && !made[_1] }
      raise GiveUp if names.any? && (KeywordCallPass.called(names) & core_names).any?

      prepend_definitions { names.map { "#{helper_text(_1, ALL[_1])};" }.join(" ") } unless names.empty?
    end

    # 関数 names の中で呼ぶメソッドの名前
    def self.called(names)
      stack = [Prism.parse(names.map { ALL.fetch(_1) }.join("\n")).value]
      found = []
      while (n = stack.pop)
        found << n.name if n.is_a?(Prism::CallNode)
        stack.concat(n.compact_child_nodes)
      end
      found.uniq
    end

    # 組み込みのクラスを開いた本体か、そのサブクラスか、モジュールが定義する名前。関数の中の呼び出しが、差し替えられていることがある
    def core_names
      @nodes.grep(Prism::DefNode).select do |d|
        c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
        c && (c.is_a?(Prism::ModuleNode) || CORE_NAMES.include?(c.name) || (c.superclass && !(c.superclass.respond_to?(:name) && @nodes.grep(Prism::ClassNode).any? { |k| k.name == c.superclass.name })))
      end.map(&:name)
    end

    # このファイルの、キーワードを受け取る def の名前
    def keyword_names
      @nodes.grep(Prism::DefNode).select { |d| (q = d.parameters) && (!q.keywords.empty? || q.keyword_rest) }.to_h { [_1.name, true] }
    end

    def use(helper)
      return if @used[helper]

      @used[helper] = true
      ALL.fetch(helper).scan(/\b__sr_\w+/).uniq.each { |h| use(h) if ALL.key?(h) }
    end

    def call(n)
      *pos, kh = n.arguments.arguments
      return if heredocs_in?(n) || pos.any?(Prism::ForwardingArgumentsNode) || repeated_keys?(kh.elements) || kh.elements.any? { |e| e.is_a?(Prism::AssocSplatNode) && e.value.nil? }

      name = n.name
      if %i[send __send__ public_send].include?(name) && n.receiver && !@own[name] && (pos[0].is_a?(Prism::SymbolNode) || pos[0].is_a?(Prism::StringNode))
        name = pos.shift.unescaped.to_sym
        return if n.name != :public_send && !public_method?(name)
      end
      return if @taking[name] || @closed[name]
      return bare(n, pos, kh) if n.receiver.nil?
      return made(n, pos, kh) if name == :new
      if name == :start && !own_constant?(:GC) && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :GC && pos.empty?
        use("__sr_options")
        return @edits[n] = -> { "__sr_options(#{options_text(kh)}, [:full_mark, :immediate_mark, :immediate_sweep])" }
      end
      return if constant_receiver?(n.receiver) && (!MATH.include?(n.receiver.name) || own_constant?(:Math))
      return each_line(n, pos, kh) if name == :each_line && !@own[name]
      return value(n, name, pos, kh) if VALUES[name] && n.block.nil?

      hash_last(n, name, pos, kh) if taken_as_hash?(name)
    end

    def public_method?(name) = [Array, Hash, String, Symbol, Integer, Float, Rational, Range, NilClass].any? { _1.public_method_defined?(name) }

    # クラスかモジュールの名前（全部大文字の定数は、このファイルが値を入れたもの）
    def constant_receiver?(r)
      return true if r.is_a?(Prism::ConstantPathNode) && r.name.match?(/[a-z]/)

      r.is_a?(Prism::ConstantReadNode) && (r.name.match?(/[a-z]/) || CORE_NAMES.include?(r.name) || @nodes.grep(Prism::ConstantWriteNode).none? { |c| c.name == r.name })
    end

    # 名前だけで、キーワードを最後の引数の Hash にすると決まるか
    def taken_as_hash?(name)
      return false if @own[:each] && Enumerable.method_defined?(name)
      return false if %i[push << append].include?(name) && @src.include?("Queue")
      return false if name == :merge && code.match?(/\bSet\b|\bto_set\b/n)

      BUILTIN[name] && name != :transfer && self.class.own_target?(name)
    end

    def list(pos) = pos.any?(Prism::SplatNode) ? splat_array_text(pos) : "[#{pos.map { text(_1) }.join(", ")}]"

    def options_text(kh) = kh.elements.empty? ? "{}" : hash_text(kh.elements)

    def value(n, name, pos, kh)
      return if name == :clone && (%i[initialize_clone initialize_dup dup freeze].any? { @own[_1] } || code.match?(CLONED))
      return if code.match?(/\bObjectSpace\b|\bGC\.(?!start\b)/n) || (%i[gets readline].include?(name) && code.match?(/\$_\b|\$LAST_READ_LINE/n))

      own = @own[name] ? owners(name) : []
      return if own.nil? || (own.any? && (n.safe_navigation? || splats?(pos)))

      use(VALUES[name])
      return @edits[n] = -> { on(n) { |r| "#{VALUES[name]}(#{r}, #{list(pos)}, #{options_text(kh)})" } } if own.empty?

      # このファイルのクラスの同じ名前のメソッドは、キーワードを最後の引数の Hash として受け取る
      bound(n, pos, kh.elements) do |args, h, recv, _|
        "[#{own.map { "\"#{_1}\"" }.join(", ")}].index(#{recv}.class.to_s).nil? ? #{VALUES[name]}(#{recv}, [#{args.join(", ")}], #{h}) : " \
          "(#{h}.empty? ? #{named_call(n, name, args, recv, [])} : #{named_call(n, name, args + [h], recv, [])})"
      end
    end

    # 名前 name の def を持つ、いちばん外側のクラスの名前。ほかの所で定義しているか、継承されていれば nil
    def owners(name)
      return if own_names(false)[name] || @own[:class]

      ks = @nodes.grep(Prism::DefNode).select { _1.name == name }.map do |d|
        c = owner_class(d)
        return unless c && d.receiver.nil? && unconditional?(d) && c.constant_path.is_a?(Prism::ConstantReadNode) && enclosing(c, Prism::ClassNode, Prism::ModuleNode).nil?

        c.name
      end
      ks.uniq unless @nodes.grep(Prism::ClassNode).any? { |c| c.superclass.respond_to?(:name) && ks.include?(c.superclass.name) }
    end

    # 受け手 r の文面を渡す。`&.` なら、nil のときは引数を読まない
    def on(n)
      return yield(text(n.receiver)) unless n.safe_navigation?

      t = temp
      "((#{t} = #{text(n.receiver)}).nil? ? nil : #{yield(t)})"
    end

    def each_line(n, pos, kh)
      return if n.safe_navigation? || n.block.is_a?(Prism::BlockArgumentNode)

      parent = @parent[n]
      asked = parent.is_a?(Prism::CallNode) && parent.receiver.equal?(n) ? parent.name : nil
      return if n.block.nil? && !READING.include?(asked) && !(asked == :size && parent.arguments.nil?)

      if n.block.nil? && asked == :size
        use("__sr_kw_lines_size")
        return @edits[parent] = -> { "__sr_kw_lines_size(#{text(n.receiver)}, #{list(pos)}, #{options_text(kh)})" }
      end
      use("__sr_kw_lines")

      lines = ->(s) { "#{VALUES[:lines]}(#{s}, #{list(pos)}, #{options_text(kh)})" }
      return lines_block(n, lines) if n.block

      @edits[n] = -> { "#{lines[text(n.receiver)]}.each" }
    end

    def bare(n, pos, kh)
      return if @own[n.name] || n.block
      # to_s と to_ary の定義し直しは前の段が別の名前にしているので、ここで足す `"#{m}"` や format からは呼べない
      return if %i[warn format sprintf printf].include?(n.name) && %i[to_s to_str to_ary inspect __sr_op_to_s __sr_op_inspect].any? { @own[_1] }
      if n.name == :warn && !code.match?(/\$stderr|\bSTDERR\b|\bWarning\b/n)
        use("__sr_kw_warn")
        return @edits[n] = -> { "__sr_kw_warn(#{list(pos)}, #{options_text(kh)})" }
      end
      return formatted(n, pos, kh) if %i[format sprintf printf].include?(n.name)
      return unless %i[Rational Complex].include?(n.name) && !splats?(pos) && pos.size.between?(1, 2)

      h = "__sr_#{n.name.downcase}#{"2" if pos.size == 2}"
      use(h)
      use("__sr_kw_must")
      @edits[n] = -> { "#{h}(#{[*pos.map { text(_1) }, "__sr_kw_must(#{options_text(kh)})"].join(", ")})" }
    end

    def made(n, pos, kh)
      r = n.receiver
      return if n.safe_navigation? || @nodes.grep(Prism::DefNode).any? { |d| %i[initialize new].include?(d.name) && NEWS.key?(enclosing(d, Prism::ClassNode)&.name) }
      return class_value(n, pos, kh) if r.is_a?(Prism::LocalVariableReadNode) && !@own[:new] && !@own[:allocate] && !n.block.is_a?(Prism::BlockNode)
      return if n.block || !r.is_a?(Prism::ConstantReadNode) || own_constant?(r.name)

      if NEWS[r.name]
        use(NEWS[r.name])
        return @edits[n] = -> { "#{NEWS[r.name]}(#{list(pos)}, #{options_text(kh)})" }
      end
      # 例外の receiver・key を読まないファイルでは、message だけが見える
      return unless FIELDS[r.name] && !splats?(pos) && pos.size <= 1 && !code.match?(/\.\s*(?:receiver|key|matchee|name|args)\b(?!\?)|:(?:receiver|key|matchee|name)\b(?!:)|\bdeconstruct_keys\b/n)

      use("__sr_kw_error")
      @edits[n] = -> { "__sr_kw_error(#{r.name}, #{list(pos)}, #{options_text(kh)}, [#{FIELDS[r.name].map { ":#{_1}" }.join(", ")}])" }
    end

    # クラスが値として渡ってくる new。String・Hash か、キーワードが実行時に空のとき
    def class_value(n, pos, kh)
      return if splats?(pos) || n.location.slice.include?("\n") || (n.block && (n.block.expression.nil? || @own[:to_proc]))

      plain = @nodes.grep(Prism::DefNode).none? { |d| d.name == :initialize && @taking[:initialize] }
      return unless plain

      NEWS.each_value { use(_1) }
      bound(n, pos, kh.elements) do |args, h, recv, block|
        none = "#{h}.empty? ? #{named_call(n, :new, args, recv, block)} : "
        given = "[#{args.join(", ")}], #{h}"
        "#{none}(#{recv} == String ? __sr_kw_string_new(#{given}) : #{"#{recv} == Hash ? __sr_kw_hash_new(#{given}) : #{RecordKeywords.arms(@root, @nodes, recv, args, h, n)}" if n.block.nil?}__sr_out_of_model(\"keyword arguments of new of a class that is a value\"))"
      end
    end

    # キーワードを、最後の引数の Hash にする。`**h` だけなら、空のときは何も渡さない
    def hash_last(n, name, pos, kh)
      els = filled(kh)
      return if n.attribute_write? || pos.any?(Prism::SplatNode)

      if els.empty? || els.any?(Prism::AssocNode)
        return if n.block.is_a?(Prism::BlockArgumentNode) && els.empty?

        return @edits[n] = lambda do
          args = pos.map { text(_1) }
          block = n.block.is_a?(Prism::BlockArgumentNode) ? [text(n.block)] : []
          els.empty? ? named_call(n, name, args, text(n.receiver), block) : named_call(n, name, [*args, hash_text(els)], text(n.receiver), block)
        end
      end
      return if n.safe_navigation? || n.location.slice.include?("\n") || (n.block.is_a?(Prism::BlockArgumentNode) && (n.block.expression.nil? || @own[:to_proc]))

      bound(n, pos, els) do |args, h, recv, block|
        "#{h}.empty? ? #{named_call(n, name, args, recv, block)} : #{named_call(n, name, [*args, h], recv, block)}"
      end
    end

    def named_call(n, name, args, recv, block)
      args += block
      "#{recv}#{n.call_operator}#{name}#{"(#{args.join(", ")})" unless args.empty?}#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}".b
    end

    # 書いた書式の `%<x>5d`・`%{x}`。ない名前と、名前と順番の混ざったものは、そこまでを作ってから例外にする
    def formatted(n, pos, kh)
      string, *rest = pos
      return unless string.is_a?(Prism::StringNode) && !heredoc?(string) && string.unescaped.valid_encoding? && rest.none?(Prism::SplatNode)
      return unless kh.elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) }
      # 例外の receiver・key は持たない
      return if code.match?(/\.\s*(?:receiver|key)\b(?!\?)/n)

      by = kh.elements.to_h { |e| [e.key.unescaped, e] }
      plain = +""
      order = []
      stop = nil
      at = 0
      counted = 0
      while stop.nil? && (m = DIRECTIVE.match(string.unescaped, at))
        plain << string.unescaped[at...m.begin(0)]
        at = m.end(0)
        name = m[:name] || m[:braced]
        if m[:percent]
          return unless m[:before].empty?

          plain << "%%"
        elsif name
          shown = m[:name] ? "<#{name}>" : "{#{name}}"
          return if m[0].include?("*")

          if counted.positive? then stop = ["__sr_kw_mixed", "named#{shown} after unnumbered(#{counted})"]
          elsif !rest.empty? then stop = ["__sr_kw_mixed", "one hash required"]
          elsif !by.key?(name) then stop = ["__sr_kw_missing", shown]
          else
            order << name
            plain << "%#{m[:before]}#{m[:after]}#{m[:type] || "s"}"
          end
        else
          return if m[0].include?("*") || m[:other].nil? || !m[:other].match?(/[a-zA-Z]/)

          if order.any? then stop = ["__sr_kw_mixed", "unnumbered(1) mixed with named"]
          else
            counted += 1
            return if counted > rest.size + 1

            plain << m[0]
          end
        end
      end
      plain << string.unescaped[at..] unless stop
      return if order.empty? && stop.nil? && counted != rest.size + 1

      use(stop[0]) if stop
      @edits[n] = lambda do
        pre = []
        # 後の引数を計算する間に、前の引数の変数が書き換わることがある
        still = (rest + by.values).all? { |e| read_only?(e.is_a?(Prism::AssocNode) ? e.value : e) }
        hold = ->(e) { still ? nil : temp.tap { |t| pre << "#{t} = #{e.is_a?(Prism::AssocNode) ? value_text(e) : text(e)}" } }
        front = rest.map { |e| hold[e] || text(e) }
        values = by.transform_values { |e| hold[e] || value_text(e) }
        args = counted.positive? ? [*front, "{#{by.map { |k, e| "#{text(e.key)}#{" =>" if e.operator_loc} #{values[k]}" }.join(", ")}}"].first(counted) : order.map { values[_1] }
        shown = plain.inspect.gsub("\\e", "\\x1B").b
        out = if stop then "#{stop[0]}(format(#{[shown, *args].join(", ")}), #{stop[1].inspect})"
              else "#{n.name}(#{[shown, *args].join(", ")})"
              end
        pre.empty? ? out : "(#{pre.join("; ")}; #{out})"
      end
    end
  end

  # Proc に書いた引数の並びを、`parameters` の答えの文面にする（ParametersPass・ParameterShapePass）
  module ParameterLists
    private

    # `proc { |x| }`・`->(x) { }` と書いたもの
    def literal(r)
      if r.is_a?(Prism::LocalVariableReadNode)
        # 1度だけ代入する変数
        writes = @nodes.select { |x| x.respond_to?(:name) && x.name == r.name && x.class.name.match?(/LocalVariable\w*(?:Write|Target)|Parameter/) }
        return unless writes.size == 1 && writes[0].is_a?(Prism::LocalVariableWriteNode) && writes[0].location.start_offset < r.location.start_offset

        r = writes[0].value
      end
      r = r.body.body[0] if r.is_a?(Prism::ParenthesesNode) && r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1
      return r if r.is_a?(Prism::LambdaNode)

      r.block if r.is_a?(Prism::CallNode) && r.receiver.nil? && %i[proc lambda].include?(r.name) && r.block.is_a?(Prism::BlockNode) && @nodes.grep(Prism::DefNode).none? { |d| d.name == r.name }
    end

    def listed(b, must)
      ps = b.parameters
      return "[]" if ps.nil?
      return "[#{(1..ps.maximum).map { "[#{must}, :_#{_1}]" }.join(", ")}]" if ps.is_a?(Prism::NumberedParametersNode)
      return "[[#{must}]]" if ps.is_a?(Prism::ItParametersNode)

      q = ps.is_a?(Prism::ParametersNode) ? ps : ps.parameters
      return "[]" if q.nil?

      one = ->(x) { x.is_a?(Prism::RequiredParameterNode) ? "[#{must}, #{x.name.inspect}]" : "[#{must}]" }
      kws = q.keywords.partition { _1.is_a?(Prism::RequiredKeywordParameterNode) }
      rest = q.rest if q.rest.is_a?(Prism::RestParameterNode)
      tail = case (k = q.keyword_rest)
             when nil then nil
             when Prism::NoKeywordsParameterNode then "[:nokey]"
             else "[:keyrest#{", #{(k.name || :**).inspect}"}]"
             end
      [*q.requireds.map(&one), *q.optionals.map { "[:opt, #{_1.name.inspect}]" }, *("[:rest, #{(rest.name || :*).inspect}]" if rest), *q.posts.map(&one),
       *kws[0].map { "[:keyreq, #{_1.name.inspect}]" }, *kws[1].map { "[:key, #{_1.name.inspect}]" }, *tail, *("[:block, #{(q.block.name || :&).inspect}]" if q.block)].then { "[#{_1.join(", ")}]" }
    end
  end

  # `f.parameters(lambda: v)`（docs/decisions/2026-12-25-keyword-calls.md）。ブロックの引数を書き換える段より前に使う。
  #
  #   proc { |x| }.parameters(lambda: true)    [[:req, :x]]
  #   f.parameters(lambda: false)              f.parameters.map { … :req を :opt に … }
  class ParametersPass < Pass
    include ParameterLists

    private

    def plan
      return if @nodes.grep(Prism::DefNode).any? { |n| n.name == :parameters }

      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :parameters && n.receiver && !n.safe_navigation? && n.block.nil? && n.arguments&.arguments&.size == 1

        kh = n.arguments.arguments[0]
        e = kh.elements[0] if kh.is_a?(Prism::KeywordHashNode) && kh.elements.size == 1
        next unless e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "lambda" && constant?(e.value)

        shape(n, e.value)
      end
    end

    def shape(n, v)
      return @edits[n] = -> { "#{text(n.receiver)}.parameters" } if v.is_a?(Prism::NilNode)

      req = !v.is_a?(Prism::FalseNode)
      b = literal(n.receiver)
      return @edits[n] = -> { listed(b, req ? ":req" : ":opt") } if b
      return if from_methods?
      # :opt は、必須の引数と既定値のある引数のどちらにもなる
      return if req && (optional_blocks? || !n.receiver.is_a?(Prism::LocalVariableReadNode))

      from, to = req ? %w[:opt :req] : %w[:req :opt]
      @edits[n] = -> { "#{text(n.receiver)}.parameters.map { |#{t = temp}| #{t}[0] == #{from} ? [#{to}] + #{t}.drop(1) : #{t} }" }
    end

    def optional_blocks?
      @nodes.grep(Prism::OptionalParameterNode).any? { |x| !enclosing(x, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode).is_a?(Prism::DefNode) }
    end

    # 組み込みのメソッドから作った Proc があるか。名前のない引数は、`lambda:` に何を渡しても変わらない
    def from_methods? = code.match?(/&:/n) || @nodes.grep(Prism::CallNode).any? { |x| %i[method to_proc instance_method].include?(x.name) }
  end
end
