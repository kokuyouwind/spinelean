# frozen_string_literal: true

module SourceRewrite
  # InputPass（harness/source_rewrite_input.rb）の続き。標準入力を行より細かく、または行と違う区切りで読む形
  # （docs/decisions/2026-12-24-stdin-pieces.md）。
  #
  #   getc・readchar・each_char、getbyte・readbyte・each_byte、read(n)、
  #   gets(sep)・gets(nil)・gets("")・gets(limit) と、同じ引数の readline・readlines・each_line
  #
  # 読み残しは、行の配列の先頭に戻す。文字の途中で止まりうるもの（バイトで読むもの）が1つでもあるファイルでは、
  # 先頭の行は元のまま残し、読んだバイト数を `$__sr_pos` に持つ。配列の中の行がいつも正しい UTF-8 なので、つなぐことができる
  # （意味論は壊れた UTF-8 の文字列をつなげない）。`$__sr_pos` は、先頭の行のバイト数より小さい（行がなければ 0）。
  class InputPass < Pass
    # 1回に読む単位
    CHAR_CALLS = { getc: :char, readchar: :char, each_char: :char, getbyte: :byte, readbyte: :byte, each_byte: :byte }.freeze
    SEP_CALLS = %i[gets readline readlines each_line].freeze
    # ASCII だけの文字列が UTF-8 か ASCII-8BIT かで結果が変わりうるもの。どれもないファイルでは、`read(n)` の値が ASCII だけなら
    # UTF-8 のままにする（意味論が ASCII-8BIT の String で読めるメソッドは少ない。書き換えると意味論の対象外で止まる）
    ENCODING_SEEN = /encod|Encoding|compatible|unicode_normal|Marshal|frozen\?|FrozenError|equal\?|object_id|__id__|compare_by_identity/n
    END_OF_FILE = 'def __sr_or_eof(s) = s.nil? ? raise(EOFError, "end of file reached") : s'
    MIDDLE = '__sr_out_of_model("reading lines from the middle of a character")'

    private

    def piece?(c) = CHAR_CALLS.key?(c.name) || (%i[read each_line readlines readline gets].include?(c.name) && positional(c).any?)

    def positional(c)
      as = c.arguments&.arguments.to_a
      as.last.is_a?(Prism::KeywordHashNode) ? as[0...-1] : as
    end

    def chomped?(c) = c.arguments&.arguments.to_a.last.is_a?(Prism::KeywordHashNode)

    # 1回に何を読むか。:bytes は read(n)、:all は残り全部、:para は段落、:any は引数の値で決まる
    def unit(c)
      return CHAR_CALLS[c.name] if CHAR_CALLS.key?(c.name)
      return :bytes if c.name == :read

      case (a = positional(c)[0])
      when Prism::NilNode then :all
      when Prism::StringNode then a.unescaped.empty? ? :para : :sep
      when Prism::IntegerNode then a.value.positive? ? :limit : :any
      else :any
      end
    end

    def piece_readable?(c)
      # Spinel が受け手のないものの引数を断り、ARGF の1文字ずつ読むものを断る
      return false if c.receiver.nil? || (argf?(c) && !%i[gets readlines].include?(c.name))
      # Spinel は `STDIN.getbyte` のコンパイルに失敗する（`$stdin.getbyte` は通る）
      return false if c.name == :getbyte && c.receiver.is_a?(Prism::ConstantReadNode)
      return false if CHAR_CALLS.key?(c.name) ? c.arguments : !sep_args?(c)

      c.name.start_with?("each_") ? c.block.is_a?(Prism::BlockNode) && unused_value?(c) : c.block.nil?
    end

    # ふつうの引数が1つと、`chomp: true` だけか
    def sep_args?(c)
      as = positional(c)
      return false unless as.size == 1 && !heredocs_in?(as[0])
      return false if [Prism::SplatNode, Prism::BlockArgumentNode, Prism::ForwardingArgumentsNode].any? { |k| as[0].is_a?(k) }
      return false if chomped?(c) && (c.name == :read || !chomp_only?(c.arguments.arguments.last))

      # 値で決まるものは、`chomp:` の働きと、上限 0 の readlines・each_line の例外が決まらない
      unit(c) != :any || (!chomped?(c) && %i[gets readline].include?(c.name))
    end

    def chomp_only?(kw) = kw.elements.size == 1 && kw.elements[0].slice.match?(/\Achomp:\s*true\z/)

    # --- 書き換えた文面 ---

    def piece_text(c)
      arg = positional(c)[0]
      return "__sr_#{c.name}#{suffix(c)}#{"(#{text(arg)})" if arg} #{text(c.block)}" if c.name.start_with?("each_")
      return files_guard(c, "__sr_readlines#{suffix(c)}(#{text(arg)})") if c.name == :readlines

      x = one(c, arg && text(arg))
      x = "__sr_or_eof(#{x})" if c.name.start_with?("readline", "readchar", "readbyte")
      files_guard(c, x)
    end

    def files_guard(c, x) = argf?(c) ? "(ARGV.empty? ? #{x} : #{FILES})" : x

    def suffix(c) = ("_#{unit(c)}#{"_chomp" if chomped?(c)}" if SEP_CALLS.include?(c.name))

    # 1回分を読む式。`t` は区切り・上限・バイト数の式
    def one(c, t)
      x = "__sr_get_#{unit(c)}#{"(#{t})" if %i[sep limit any bytes].include?(unit(c))}"
      return x if %i[byte bytes].include?(unit(c))

      fresh(chomped?(c) ? chomp_text(c, x, t) : x)
    end

    # `chomp: true` は、段落では改行2つ、区切りではその区切りを除く。区切りが改行なら `"\r\n"` も除く
    def chomp_text(c, x, t)
      case unit(c)
      when :all then x
      when :para then "__sr_chomp_end(#{x}, \"\\n\\n\")"
      when :sep then positional(c)[0].unescaped == "\n" ? "__sr_chomp(#{x})" : "__sr_chomp_end(#{x}, #{t})"
      else "__sr_chomp(#{x})"
      end
    end

    # 読んだ文字列を書き換えうるファイルでは、新しい String にする
    def fresh(x) = @fresh ? "__sr_fresh(#{x})" : x

    # --- 定義 ---

    def piece_defs(pieces)
      pieces.each do |c|
        @defs.concat(unit_defs(unit(c)))
        @defs << END_OF_FILE if c.name.start_with?("readline", "readchar", "readbyte")
        @defs.push(CHOMP, "def __sr_chomp_end(s, t) = s.nil? ? s : s.delete_suffix(t)") if chomped?(c)
        x = one(c, "t")
        param = "(t)" if positional(c).any?
        @defs << "def __sr_#{c.name}#{suffix(c)}#{param}; while (s = #{x}); yield s; end; end" if c.name.start_with?("each_")
        @defs << "def __sr_readlines#{suffix(c)}#{param}; a = []; while (s = #{x}); a << s; end; a; end" if c.name == :readlines
      end
      @defs << "def __sr_fresh(s) = s.nil? || !s.valid_encoding? ? s : #{FRESH}" if @fresh && (@bytes || pieces.any?)
    end

    # バイトで読むファイルの土台。`__sr_take` は読み始めた行の残りか次の行、`__sr_advance` は先頭の行を k バイト進める
    def take_defs
      return ["def __sr_take = __sr_stdin.shift", SLICE] unless @bytes

      ["$__sr_pos = 0", SLICE,
       "def __sr_take; s = __sr_stdin.shift; i = $__sr_pos; $__sr_pos = 0; i == 0 ? s : __sr_slice(s, i, s.bytesize - i); end",
       "def __sr_advance(k); $__sr_pos += k; if $__sr_pos == __sr_stdin[0].bytesize; __sr_stdin.shift; $__sr_pos = 0; end; end"]
    end

    # 値をしまう位置に `byteslice` を書くと、harness/fresh_strings.rb が、意味論では ASCII の文字列だけの、書き換えできる String を
    # 作る形に読む。`||` の左はしまう位置に入らない（範囲の中だけを切るので nil にはならない）
    SLICE = 'def __sr_slice(s, i, n) = s.byteslice(i, n) || ""'

    def unit_defs(unit)
      case unit
      when :char then @bytes ? [*take_defs, CHAR_IN_BYTES] : [CHAR]
      when :byte then [*take_defs, BYTE]
      when :bytes then [*take_defs, *read_defs, BYTES, @src.b.match?(ENCODING_SEEN) ? "def __sr_binary(s) = s.b" : PLAIN]
      when :all then [*read_defs, ALL]
      when :any then [*%i[all para sep limit].flat_map { unit_defs(_1) }, ANY]
      when :limit then [*take_defs, *gets_defs, LIMIT]
      when :para then [*take_defs, whole(PARA)]
      when :sep then [*take_defs, whole(SEP)]
      end
    end

    # 文字の途中から行をつなぐところは、意味論の対象外で止める
    def whole(text) = text.sub("%WHOLE%", @bytes ? "#{MIDDLE} unless a.nil? || a.valid_encoding?; " : "")

    CHAR = "def __sr_get_char; s = __sr_stdin.shift; if !s.nil? && s.size > 1; __sr_stdin.unshift(s[1, s.size]); s = s[0, 1]; end; s; end"
    # 文字の途中からは、残りのバイトを1つずつ読む
    CHAR_IN_BYTES = "def __sr_get_char; return nil if __sr_stdin.empty?; s = __sr_stdin[0]; r = __sr_slice(s, $__sr_pos, s.bytesize - $__sr_pos); " \
                    "c = r.valid_encoding? ? r[0, 1] : __sr_slice(r, 0, 1); __sr_advance(c.bytesize); c; end"
    BYTE = "def __sr_get_byte; return nil if __sr_stdin.empty?; b = __sr_stdin[0].getbyte($__sr_pos); __sr_advance(1); b; end"
    # CRuby は先に n バイトの場所をとるので、大きすぎる n は対象外にする
    BYTES = "def __sr_get_bytes(n); return __sr_read if n.nil?; " \
            '__sr_out_of_model("a length for read that is not a small Integer") unless n.is_a?(Integer) && n < 1073741824; ' \
            'raise ArgumentError, "negative length #{n} given" if n < 0; return __sr_binary("") if n == 0; ' \
            "return nil if __sr_stdin.empty?; s = __sr_stdin.shift; i = $__sr_pos; $__sr_pos = 0; " \
            "while s.bytesize - i < n && !__sr_stdin.empty?; s += __sr_stdin.shift; end; " \
            "if s.bytesize - i > n; __sr_stdin.unshift(s); $__sr_pos = i + n; else; n = s.bytesize - i; end; __sr_binary(__sr_slice(s, i, n)); end"
    # 制御文字は `inspect` が UTF-8 では `\u0001`、ASCII-8BIT では `\x01` と書くので、UTF-8 のままにしない
    PLAIN = 'def __sr_binary(s) = s.ascii_only? && s.count("\\0-\\x06\\x0E-\\x1A\\x1C-\\x1F\\x7F") == 0 ? s : s.b'
    ALL = "def __sr_get_all; s = __sr_read; s.bytesize == 0 ? nil : s; end"
    ANY = 'def __sr_get_any(t) = t.nil? ? __sr_get_all : t.is_a?(String) ? (t.empty? ? __sr_get_para : __sr_get_sep(t)) : t.is_a?(Integer) ? __sr_get_limit(t) : ' \
          '__sr_out_of_model("a separator that is not a String, an Integer or nil")'
    # 上限のバイト数が文字の途中なら、その文字の終わりまで読む
    LIMIT = "def __sr_get_limit(n); return \"\" if n == 0; s = __sr_take; return s if s.nil? || n < 0 || s.bytesize <= n; #{MIDDLE} unless s.valid_encoding?; " \
            "k = n; while !__sr_slice(s, 0, k).valid_encoding?; k += 1; end; return s if k == s.bytesize; __sr_stdin.unshift(__sr_slice(s, k, s.bytesize - k)); __sr_slice(s, 0, k); end"
    # 空行の並びまで。前と後ろの空行は読み捨てる
    PARA = "def __sr_get_para; a = __sr_take; %WHOLE%while a == \"\\n\"; a = __sr_stdin.shift; end; return nil if a.nil?; " \
           "while (s = __sr_stdin.shift); a += s; next if s != \"\\n\"; while __sr_stdin[0] == \"\\n\"; __sr_stdin.shift; end; return a; end; a; end"
    SEP = "def __sr_get_sep(t); a = __sr_take; %WHOLE%return nil if a.nil?; i = a.index(t); " \
          "while i.nil? && !__sr_stdin.empty?; a += __sr_stdin.shift; i = a.index(t); end; return a if i.nil?; " \
          "i += t.size; __sr_stdin.unshift(a[i, a.size]) if i < a.size; a[0, i]; end"
  end
end
