# frozen_string_literal: true

module SourceRewrite
  # 名前を渡す `inject`・`reduce`（docs/decisions/2026-12-24-inject-names.md）。演算子を直接書いた `inject(:+)` は CallPass が読む。
  #
  #   xs.inject(:gcd)     xs.inject { |a, b| a.gcd(b) }
  #   xs.inject(i, op)    (r = xs; s = i; m = op; 名前でなければ TypeError; r.inject(s) { |a, b| a.public_send(m, b) })
  #   xs.inject(*as)      as の長さで上のどちらかを選ぶ（1つか2つでなければ ArgumentError）
  #
  # CRuby は名前の公開メソッドを呼ぶので、`public_send` と同じ。名前が実行時に決まる `public_send` は SendPass が読む。
  class InjectPass < Pass
    NAMES = %i[inject reduce].freeze
    NAME = /\A[a-z_]\w*[?!]?\z/

    private

    def plan
      defined = @nodes.grep(Prism::DefNode).map(&:name)
      # NoMethodError#args と backtrace は書き換えの前後で違う。protected なメソッドは、`a.f(b)` だと呼べることがある
      return if defined.intersect?(NAMES) || @src.match?(/\bBasicObject\b|\.args\b|\bprotected\b|\bcaller/n)

      # 名前でない値は to_str で直す。直す先のあるファイルと、下の文面が呼ぶメソッドを定義し直すファイルでは、文面に書いた名前だけ読む
      literal_only = @src.match?(/\bto_str\b|\bclass\s+Array\b/n) || defined.intersect?(%i[is_a? public_send])
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && NAMES.include?(n.name) && n.receiver && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n)

        as = n.arguments&.arguments || []
        next if class_body?(n) && !(as.size.between?(1, 2) && literal(as.last)&.match?(NAME) && written?(literal(as.last)))
        next if as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

        next if literal_only && !(as.size.between?(1, 2) && literal(as.last))

        if as.empty? || as.size > 2 || as.any?(Prism::SplatNode)
          @edits[n] = -> { splat_text(n, as) } if as.none? { |a| a.is_a?(Prism::SplatNode) && a.expression.nil? }
        elsif as.size.between?(1, 2) && (m = literal(as.last))
          @edits[n] = -> { literal_text(n, as, m) } if m.match?(NAME) && written?(m)
          @edits[n] ||= -> { dynamic_text(n, as) } if m.match?(NAME)
        elsif as.size.between?(1, 2)
          @edits[n] = -> { dynamic_text(n, as) }
        end
      end
    end

    # クラスの本体に直接書いた呼び出しか。値を取っておくローカル変数を足すと、本体が読めなくなる
    def class_body?(n)
      n = @parent[n] until n.nil? || [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode].any? { n.is_a?(_1) }
      [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].any? { n.is_a?(_1) }
    end

    def literal(a) = a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) ? a.unescaped : nil

    # `a.f(b)` と書いて読める名前か。どこにもない名前は、呼び出しの途中で対象外になるように、実行時に決まる名前と同じに書く
    def written?(name)
      @written ||= (CoreMethods::VALUE_CLASSES.values.flatten + CoreMethods::OBJECT).to_h { [_1, true] }
      @written[name] || @src.match?(/\bdef #{Regexp.escape(name)}(?![\w?!=])|\battr_\w+.*:#{Regexp.escape(name)}\b|\b(?:Struct|Data)\b/n)
    end

    def literal_text(n, as, name)
      a, b = temp, temp
      seed = as.size == 2 ? "(#{text(as[0])})" : ""
      "(#{text(n.receiver)}.#{n.name}#{seed} { |#{a}, #{b}| #{a}.#{name}(#{b}) })"
    end

    def dynamic_text(n, as)
      r, s, m = temp, temp, temp
      seed = "#{s} = (#{text(as[0])}); " if as.size == 2
      "(#{r} = (#{text(n.receiver)}); #{seed}#{m} = (#{text(as.last)}); #{call(n, r, seed && s, m)})"
    end

    def splat_text(n, as)
      r, all, s, m = temp, temp, temp, temp
      list = as.map { |a| a.is_a?(Prism::SplatNode) ? "*(#{text(a.expression)})" : text(a) }.join(", ")
      "(#{r} = (#{text(n.receiver)}); #{all} = [#{list}]; " \
        "if #{all}.size == 1; #{m} = #{all}[0]; #{call(n, r, nil, m)}; " \
        "elsif #{all}.size == 2; #{s} = #{all}[0]; #{m} = #{all}[1]; #{call(n, r, s, m)}; " \
        "else raise(ArgumentError, \"wrong number of arguments (given \#{#{all}.size}, expected 1..2)\") if #{r}.is_a?(Enumerable); #{r}.#{n.name}; end)"
    end

    # 受け手に inject がなければ、名前を調べる前に NoMethodError
    def call(n, r, seed, m)
      a, b = temp, temp
      "raise(TypeError, \"\#{#{m}.inspect} is not a symbol nor a string\") unless #{m}.is_a?(Symbol) || #{m}.is_a?(String) || !#{r}.is_a?(Enumerable); " \
        "#{r}.#{n.name}#{"(#{seed})" if seed} { |#{a}, #{b}| #{a}.public_send(#{m}, #{b}) }"
    end
  end
end
