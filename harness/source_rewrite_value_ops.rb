# frozen_string_literal: true

module SourceRewrite
  # 意味論が決まった種類の値でだけ持つ組み込みのメソッドを、`def __sr_value_…` の呼び出しにする
  # （docs/decisions/2026-12-24-value-ops.md）。
  #
  #   xs.sum(init) { … }   配列の中身が Integer・Float だけでなければ、CRuby の ary_sum・enum_sum と同じ順に足す。
  #                        Float の初めの値から配列を足すとき、誤差を直すかは CRuby 4.0.4 と 4.0.7（Spinel）で違う。値が変われば対象外にする
  #   e.name               NameError・NoMethodError の文から名前を取り出す
  #   f % x・format(f, x)  `%s` に渡すオブジェクトは to_s で文字列にし、`%{a}`・`%<a>d` は Hash から取り出して順に並べる
  #   x.clamp(a..b)        端がオブジェクトの Range は意味論にないので、2つの端を渡す `x.clamp(a, b)` にする
  #   s << n.chr           名前のない制御文字の `n.chr` は、inspect の結果が CRuby と Spinel で違うので意味論の対象外。UTF-8 の文字列に
  #                        足す、長さやバイトを読む、print するところでは違いが見えないので、UTF-8 の1文字にする
  class ValueOpPass < Pass
    include Prelude

    MARK = "def #{PREFIX}value_"
    DEFS = {
      sum: ["xs, v, given, block", <<~'RUBY', %i[sum each + - all? abs is_a? nan? infinite? to_a]],
        ary = xs.is_a?(Array)
        !xs.is_a?(Range) || block || v.is_a?(Integer) || v.is_a?(Float) || !xs.begin.is_a?(Integer) || !xs.end.is_a?(Integer) || xs.none? || __sr_out_of_model("Range#sum with this initial value")
        walked = block && xs.is_a?(Enumerator)
        xs = xs.to_a if !walked && xs.is_a?(Enumerator) || (xs.is_a?(Range) && (block || !v.is_a?(Integer)))
        if !xs.is_a?(Array) && !xs.is_a?(Hash) && !walked
        if given; block ? xs.sum(v) { |e| yield(e) } : xs.sum(v); else block ? xs.sum { |e| yield(e) } : xs.sum; end
        elsif !block && !xs.is_a?(Hash) && v.is_a?(Integer) && xs.all? { |e| e.is_a?(Integer) || e.is_a?(Float) }; xs.sum(v)
        else
        f = ary && v.is_a?(Float)
        init = v
        es = []
        m = v.is_a?(Integer) || v.is_a?(Rational) ? 0 : v.is_a?(Float) ? 1 : 2
        c = 0.0
        xs.each_with_index { |x, _|
        e = block ? yield(x) : x
        es.push(e) if f
        ary || m < 2 || !(v.is_a?(Integer) || v.is_a?(Rational) || v.is_a?(Float)) || __sr_out_of_model("Enumerable#sum that goes back to a number")
        if m == 0 && e.is_a?(Float); m = 1; v = v.to_f; c = 0.0
        elsif m < 2 && !(e.is_a?(Integer) || e.is_a?(Rational) || (m == 1 && e.is_a?(Float))); m = 2
        end
        if m == 1
        y = e.to_f
        if v.nan?; v
        elsif y.nan?; v = y
        elsif y.infinite?; v = v.infinite? && v.infinite? != y.infinite? ? 0.0 / 0.0 : y
        elsif v.infinite?; v
        else
        t = v + y
        c = v.abs >= y.abs ? c + ((v - t) + y) : c + ((y - t) + v)
        v = t
        end
        elsif v.is_a?(Hash); raise(NoMethodError, "undefined method '+' for an instance of Hash")
        else v = v + e
        end
        }
        if m != 1; v
        elsif !f; v + c
        elsif xs.empty? || (v + c).to_s == v.to_s; v
        elsif es.all? { |e| e.is_a?(Integer) || e.is_a?(Float) }; es.sum(init)
        else __sr_out_of_model("Array#sum with a Float initial value")
        end
        end
      RUBY
      chr: ["n", "n.is_a?(Integer) && n >= 0 && n < 128 ? \"#{(0..127).map { format('\\u%04X', _1) }.join}\"[n] : n.chr", %i[chr]],
      clamp: ["x, a, b, open", <<~'RUBY', %i[clamp <=>]],
        a.nil? || b.nil? || !(a <=> b).nil? || raise(ArgumentError, "bad value for range")
        !open || b.nil? || raise(ArgumentError, "cannot clamp with an exclusive range")
        x.clamp(a, b)
      RUBY
      name: ["e", <<~'RUBY', %i[name message to_sym]],
        if e.is_a?(NameError)
        t = e.message
        if t =~ /\Auninitialized constant (?:[\w:]*::)?(\w+)\z/; $1.to_sym
        elsif t =~ /\A(?:undefined|private|protected) (?:local variable or )?method '([^']+)' (?:for|called for) (?!(?:class|module) ')/; $1.to_sym
        else __sr_out_of_model("NameError#name of a message in another form")
        end
        else e.name
        end
      RUBY
      # format(f, x) の f が String でなければ TypeError（f % x は f のクラスの % を呼ぶ）。to_str を持つかもしれない値は決めない
      sprintf: ["f, x", <<~'RUBY', %i[class is_a? nil? inspect]],
        if f.is_a?(String); __sr_value_format(f, x)
        elsif f.nil? || f.is_a?(TrueClass) || f.is_a?(FalseClass); raise(TypeError, "no implicit conversion of #{f.inspect} into String")
        elsif f.is_a?(Integer) || f.is_a?(Float) || f.is_a?(Symbol) || f.is_a?(Array) || f.is_a?(Hash); raise(TypeError, "no implicit conversion of #{f.class} into String")
        else; __sr_out_of_model("format with a value that is not a String")
        end
      RUBY
      format: ["f, x", <<~'RUBY', %i[% format gsub scan to_s to_sym key? [] each_with_index size]],
        if !f.is_a?(String) || x.is_a?(Integer) || x.is_a?(Float); f % x
        elsif f.match?(/%[-+ 0#\d.]*[*$]/); __sr_out_of_model("format with * or $ and an object")
        else
        h = x.is_a?(Array) && x.size == 1 ? x[0] : x
        if h.is_a?(Hash) && f.match?(/%[-+ 0#\d.]*[<{]/)
        f.match?(/%[-+ 0#\d.]*[a-zA-Z]/) && __sr_out_of_model("format that mixes named and unnumbered references")
        h.default.nil? || __sr_out_of_model("format with a Hash that has a default value")
        vs = []
        f = f.gsub(/%([-+ 0#\d.]*)<(\w+)>([-+ 0#\d.]*[a-zA-Z])|%([-+ 0#\d.]*)\{(\w+)\}|%%/) { |t|
        if t == "%%"; t
        else
        a, n, b, w, l = $1, $2, $3, $4, $5
        k = (n || l).to_sym
        h.key?(k) || raise(KeyError, n ? "key<#{n}> not found" : "key{#{l}} not found")
        vs << (n ? h[k] : "#{h[k]}")
        n ? "%#{a}#{b}" : "%#{w}s"
        end
        }
        else vs = x.is_a?(Array) ? x : [x]
        end
        ds = f.scan(/%[-+ 0#\d.]*[a-zA-Z%]/)
        zs = []
        i = 0
        f = f.gsub(/%([-+ 0#\d.]*)[pc]|%%/) { |t| t == "%%" ? t : "%#{$1}s" }
        ds.each { |d|
        if d != "%%"
        if i < vs.size
        v = vs[i]
        if d.end_with?("s"); zs << "#{v}"
        elsif d.end_with?("p"); zs << "#{v.inspect}"
        elsif d.end_with?("c")
        d == "%c" || d.match?(/\A%-?[1-9]\d*c\z/) || __sr_out_of_model("format with %c and flags")
        v.is_a?(String) || v.is_a?(Integer) && v >= 0 && v < 55296 || __sr_out_of_model("format %c of this value")
        zs << (v.is_a?(String) ? v[0, 1] : v.chr("UTF-8"))
        else zs << v
        end
        end
        i += 1
        end
        }
        k = zs.size
        if k == 0; format(f)
        elsif k == 1; format(f, zs[0])
        elsif k == 2; format(f, zs[0], zs[1])
        elsif k == 3; format(f, zs[0], zs[1], zs[2])
        elsif k == 4; format(f, zs[0], zs[1], zs[2], zs[3])
        elsif k == 5; format(f, zs[0], zs[1], zs[2], zs[3], zs[4])
        elsif k == 6; format(f, zs[0], zs[1], zs[2], zs[3], zs[4], zs[5])
        else __sr_out_of_model("format with more than 6 values and an object")
        end
        end
      RUBY
    }.freeze
    LITERAL = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::NilNode].freeze
    NUMERIC = [Prism::IntegerNode, Prism::FloatNode, Prism::RationalNode, Prism::ImaginaryNode].freeze

    # この呼び出しを書き換えの相手にするか（ast.rb が、書き換えた文面で読むかを決めるのにも使う）
    def self.wanted?(n)
      as = n.arguments&.arguments || []
      return false if n.safe_navigation? || as.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { a.is_a?(_1) } }

      case n.name
      when :sum then !n.receiver.nil? && as.size <= 1
      when :clamp then !n.receiver.nil? && as.size == 1 && as[0].is_a?(Prism::RangeNode) && [as[0].left, as[0].right].compact.any? { |e| !plain?(e) }
      when :chr then !n.receiver.nil? && as.empty? && n.block.nil? && !printable?(n.receiver)
      when :name then n.receiver.is_a?(Prism::LocalVariableReadNode) && as.empty? && n.block.nil?
      when :% then as.size == 1 && n.block.nil? && !n.receiver.nil? && (as[0].is_a?(Prism::ArrayNode) ? format?(n.receiver, false, as[0].elements) : string?(n.receiver) && !plain?(as[0]) && !one_number?(n.receiver))
      when :format, :sprintf then n.receiver.nil? && as.size.between?(2, 7) && n.block.nil? && format?(as[0], true, as.drop(1))
      else false
      end
    end

    # `(e % 95) + 32` のように、印字できる ASCII の番号だとわかる式か（意味論がそのまま読む）
    def self.printable?(e)
      e = bare(e)
      return e.value.between?(32, 126) if e.is_a?(Prism::IntegerNode)
      return false unless e.is_a?(Prism::CallNode) && e.name == :+ && (low = e.arguments&.arguments&.first).is_a?(Prism::IntegerNode)

      m = bare(e.receiver)
      m.is_a?(Prism::CallNode) && m.name == :% && (n = m.arguments&.arguments&.first).is_a?(Prism::IntegerNode) && n.value.positive? && low.value >= 32 && low.value + n.value <= 127
    end

    def self.bare(e)
      e = e.body.body[0] while e.is_a?(Prism::ParenthesesNode) && e.body&.body&.size == 1
      e
    end

    # 書式 f に、オブジェクトを文字列にする指定（`%s`・`%p`）や名前、`%c` があるか。書いた文字列でなければ other
    def self.format?(f, other, as)
      return other && as.any? { !plain?(_1) } unless string?(f)

      f.slice.b.match?(/%[-+ 0#\d.]*[pc<{]/n) || (f.slice.b.match?(/%[-+ 0#\d.]*s/n) && as.any? { !plain?(_1) })
    end

    # 数の指定が1つだけの、書いた書式か（`"%04x" % n`。意味論がそのまま読む）
    def self.one_number?(f) = f.is_a?(Prism::StringNode) && f.unescaped.b.gsub("%%", "").scan(/%[^a-zA-Z<{]*./n).then { |ds| ds.size == 1 && ds[0].match?(/[dioxXbBeEfgGaAu]\z/n) }

    # `"…"`・`(x + "%s")` のように、文字列だとわかる式か
    def self.string?(f)
      f = bare(f)
      f.is_a?(Prism::StringNode) || f.is_a?(Prism::InterpolatedStringNode) || f.is_a?(Prism::CallNode) && f.name == :+ && f.arguments&.arguments&.first.is_a?(Prism::StringNode)
    end

    # 意味論がそのまま扱える、値の決まった引数か
    def self.plain?(a) = LITERAL.any? { a.is_a?(_1) }

    private

    def plan
      return if helpers_redefined? || @src.match?(/\bBasicObject\b|\bdef\s+(?:to_ary|to_str|to_hash|coerce)\b|\brefine\b/n) || @root.statements.body.empty?

      @named = @nodes.grep(Prism::DefNode).map(&:name)
      @rescued = @nodes.grep(Prism::RescueNode).filter_map { |r| r.reference.name if r.reference.is_a?(Prism::LocalVariableTargetNode) }
      @used = []
      @nodes.grep(Prism::CallNode).each { |n| call(n) if self.class.wanted?(n) && !heredocs_in?(n) }
      prepend_definitions { @used.uniq.map { |k| definition(k) }.join } unless @used.empty?
    end

    def definition(k)
      params, body = DEFS[k]
      # 自作の `+` があると、OperatorPass は、組み込みの sum を呼ぶファイルを読まない。数だけの配列も1つずつ足せば同じ値になる
      if k == :sum && @named.include?(:+)
        body = body.sub(/^if given;.*$/, "#{PREFIX}out_of_model(\"sum of a value that is not a collection\")").sub(/^elsif !block && !xs.*$/, "").sub(/^elsif es\.all\?.*$/, "")
                   .sub("(xs.is_a?(Range) && (block || !v.is_a?(Integer)))", "xs.is_a?(Range)")
      end
      "#{MARK}#{k}(#{params}); #{body.lines.map(&:strip).join("; ").gsub(/([{|]);/, '\1')}; end;"
    end

    def call(n)
      as = n.arguments&.arguments || []
      case n.name
      when :sum
        block = block_text(n) or return
        return if @named.include?(:sum) || @named.include?(:+) && core_open? || !exotic?(n, as)

        use(n, :sum) { "#{PREFIX}value_sum(#{text(n.receiver)}, #{as.empty? ? "0, false" : "#{text(as[0])}, true"}, #{!block.empty?})#{block}" }
      when :clamp
        r = as[0]
        use(n, :clamp) { "#{PREFIX}value_clamp(#{[n.receiver, r.left, r.right].map { |e| e ? text(e) : "nil" }.join(", ")}, #{r.exclude_end?})" } unless @named.include?(:clamp)
      when :chr
        use(n, :chr) { "#{PREFIX}value_chr(#{text(n.receiver)})" } if !@named.include?(:chr) && unseen_encoding?(n)
      when :name
        return if !@rescued.include?(n.receiver.name) || string_named? || @src.match?(/\b(?:NameError|NoMethodError)\s*(?:\.new|,|\))|<\s*(?:NameError|NoMethodError)\b/n)

        use(n, :name) { "#{PREFIX}value_name(#{text(n.receiver)})" }
      when :%, :format, :sprintf then format_call(n, as)
      end
    end

    # 足りないキーの KeyError を自分で上げると、`e.key`・`e.receiver` を持たない
    def format_call(n, as)
      return if @named.include?(n.name) || @nodes.any? { |c| c.is_a?(Prism::CallNode) && %i[key receiver].include?(c.name) && c.receiver.is_a?(Prism::LocalVariableReadNode) && @rescued.include?(c.receiver.name) }

      # `%s` だけの書式は、オブジェクトを作らないファイルなら意味論がそのまま読む
      f = n.name == :% ? n.receiver : as[0]
      return if f.is_a?(Prism::StringNode) && !f.unescaped.b.match?(/%[-+ 0#\d.]*[pc<{]/n) && !@src.match?(/\b(?:class|Struct|Data|Class|Object|Time|Set|StringIO|Proc|proc|lambda|method|Range|Rational|Complex|rescue)\b|->|\.\.|\d[ri]\b/n) &&
                (n.name != :% || as[0].is_a?(Prism::ArrayNode))

      if n.name == :% then use(n, :format) { "#{PREFIX}value_format(#{text(n.receiver)}, #{text(as[0])})" }
      else
        known = self.class.string?(f)
        return if !known && core_open? && @src.match?(/\bto_str\b|\bmethod_missing\b/n)

        use(n, *(:sprintf unless known), :format) { "#{PREFIX}value_#{known ? "format" : "sprintf"}(#{text(f)}, [#{as.drop(1).map { |a| text(a) }.join(", ")}])" }
      end
    end

    # メソッドや定数の名前を値で受け取るメソッド。まだ Symbol になっていない名前の文字列を渡すと、NameError の name は String になる
    SENDS = %i[send __send__ public_send const_get const_set instance_variable_get instance_variable_set class_variable_get].freeze
    TAKES_NAMES = %i[inject reduce instance_method public_instance_method method public_method undef_method remove_method alias_method remove_const
                     public private protected module_function private_class_method public_class_method private_constant define_method attr attr_reader attr_writer attr_accessor].freeze

    def string_named?
      return @string_named if defined?(@string_named)

      @string_named = @nodes.any? do |c|
        next !(c.expression.nil? || c.expression.is_a?(Prism::SymbolNode) || c.expression.is_a?(Prism::LocalVariableReadNode)) if c.is_a?(Prism::BlockArgumentNode)
        next false unless c.is_a?(Prism::CallNode) && c.arguments

        as = c.arguments.arguments
        next !as[0].is_a?(Prism::SymbolNode) if SENDS.include?(c.name)

        TAKES_NAMES.include?(c.name) && as.any? { |a| !([Prism::SymbolNode, Prism::DefNode] + NUMERIC).any? { a.is_a?(_1) } && !(c.block.is_a?(Prism::BlockNode) && %i[inject reduce].include?(c.name)) }
      end
    end

    # ASCII の1文字の文字列 n の、エンコーディング（US-ASCII か UTF-8 か）が見えない使い方か
    BYTE_READS = %i[length size bytesize ord bytes b getbyte == != empty? unpack unpack1 each_byte].freeze

    def unseen_encoding?(n)
      up = @parent[n]
      case up
      when Prism::ParenthesesNode, Prism::StatementsNode then up.compact_child_nodes.last.equal?(n) && @parent[up] && unseen_encoding?(up)
      when Prism::EmbeddedStatementsNode then @parent[up].is_a?(Prism::InterpolatedStringNode) && @parent[up].parts.any? { |s| s.is_a?(Prism::StringNode) && !s.unescaped.empty? }
      when Prism::LocalVariableWriteNode
        @parent[up].is_a?(Prism::StatementsNode) && !@parent[up].body.last.equal?(up) && writes(up.name).all? { _1.equal?(up) } &&
          @nodes.all? { |r| !r.is_a?(Prism::LocalVariableReadNode) || r.name != up.name || unseen_encoding?(r) }
      when Prism::CallNode then up.receiver.equal?(n) && (BYTE_READS.include?(up.name) || (%i[* +].include?(up.name) && unseen_encoding?(up)))
      when Prism::ArgumentsNode
        c = @parent[up]
        c.is_a?(Prism::CallNode) && ((%i[<< +].include?(c.name) && utf8_string?(c.receiver)) || %i[== !=].include?(c.name) || (c.name == :print && c.receiver.nil?))
      else false
      end
    end

    def writes(name)
      @nodes.select do |w|
        case w
        when Prism::LocalVariableWriteNode, Prism::LocalVariableTargetNode, Prism::LocalVariableOperatorWriteNode, Prism::LocalVariableOrWriteNode, Prism::LocalVariableAndWriteNode,
             Prism::RequiredParameterNode, Prism::OptionalParameterNode, Prism::RestParameterNode, Prism::RequiredKeywordParameterNode, Prism::OptionalKeywordParameterNode, Prism::BlockParameterNode, Prism::BlockLocalVariableNode then w.name == name
        else false
        end
      end
    end

    # US-ASCII でない文字列だとわかる式（足してもエンコーディングが変わらない）
    def utf8_string?(r)
      case r
      when Prism::StringNode then true
      when Prism::ParenthesesNode then r.body.is_a?(Prism::StatementsNode) && r.body.body.size == 1 && utf8_string?(r.body.body[0])
      when Prism::LocalVariableReadNode
        # `s = s + "x"` の右辺の s は、ほかの代入がどれも UTF-8 なら UTF-8
        @utf8_names ||= {}
        @utf8_names.fetch(r.name) do
          @utf8_names[r.name] = true
          ws = writes(r.name)
          @utf8_names[r.name] = !ws.empty? && ws.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && utf8_string?(w.value) }
        end
      when Prism::CallNode
        if r.receiver.is_a?(Prism::ConstantReadNode) then r.receiver.name == :String && r.name == :new && (r.arguments.nil? || utf8_string?(r.arguments.arguments[0]))
        else %i[+@ dup b << +].include?(r.name) && utf8_string?(r.receiver)
        end
      else false
      end
    end

    def core_open? = @nodes.grep(Prism::ClassNode).any? { |c| CORE_NAMES.include?(c.constant_path.slice.to_sym) }

    # Integer・Float のほかの値を足すかもしれない sum だけを書き換える
    def exotic?(n, as)
      return true if @named.include?(:+)

      (as[0] && !as[0].is_a?(Prism::IntegerNode)) || @src.match?(/\bRational\b|\bComplex\b|\d[ri]\b|\.to_[rc]\b/n)
    end

    # 書いたブロックの文面（なければ空）。渡した値のブロックは読まない
    def block_text(n)
      case n.block
      when nil then ""
      when Prism::BlockNode then " #{text(n.block)}"
      when Prism::BlockArgumentNode
        m = n.block.expression
        " { |#{PREFIX}e| #{PREFIX}e.#{m.unescaped} }" if m.is_a?(Prism::SymbolNode) && m.unescaped.match?(/\A[a-z_]\w*[?!]?\z/)
      end
    end

    def use(n, *ks, &blk)
      return if ks.any? { |k| DEFS[k][2].intersect?(@named - %i[name to_s each]) } && core_open?

      @used.concat(ks)
      @edits[n] = blk
    end
  end
end
