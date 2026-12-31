# frozen_string_literal: true

# `Struct.new(…, keyword_init: true)` と、Struct のクラスの `new(a: 1)`（docs/decisions/2026-12-24-builtin-keywords.md）
module SourceRewrite
  # Struct の keyword_init: を外し、`K.new(a: 1, b: 2)` を `K.new(1, 2)` にする。
  #
  # メンバーの順に書いた組は、そのまま位置の引数にする。ほかの形（順番が違う、`**h`、知らないキーワード、`K.new(h)`）は、Hash を受け取って
  # CRuby と同じ検査をする関数 `__sr_new_K` を通す。keyword_init: のないクラスでも、キーワードだけを渡せばメンバーの値になる。
  #
  # クラスそのもの（`p K` は `K(keyword_init: true)`）が値として使われるとき、継承されるとき、initialize を定義するときは書き換えない。
  class StructKeywordPass < Pass
    include Prelude

    # members は名前、mode は keyword_init: の値（:true・:false・:unset）、making は Struct.new の呼び出し、body はクラスの本体
    Shape = Struct.new(:name, :members, :mode, :making, :body, :top)

    private

    def plan
      return unless @nodes.any?(Prism::KeywordHashNode) && !@src.match?(/keyword_init\?|\bconst_get\b|BasicObject|\.args\b/n)

      @helpers = []
      shapes = @nodes.filter_map { |n| shape(n) }
      shapes.each do |s|
        next if shapes.count { _1.name == s.name } > 1 || !settled?(s)

        news = uses(s).filter_map { |u| c = @parent[u]; c if c.is_a?(Prism::CallNode) && c.receiver.equal?(u) && c.name == :new }
        next unless (s.mode != :unset || news.any? { keywords(_1) }) && news.all? { convertible?(_1, s) }

        @edits[s.making] = -> { "Struct.new(#{s.members.map { ":#{_1}" }.join(", ")})#{" #{text(s.making.block)}" if s.making.block}" } if s.mode != :unset
        news.each { |c| rewrite_new(c, s) }
      end
      prepend_definitions { "#{@helpers.uniq.join("; ")};" } unless @helpers.empty?
    end

    # トップレベルの `K = Struct.new(…)`・`class K < Struct.new(…)`
    def shape(n)
      return unless @root.statements.body.include?(n)

      name, made, body = case n
                         when Prism::ConstantWriteNode then [n.name, n.value, nil]
                         when Prism::ClassNode then n.constant_path.is_a?(Prism::ConstantReadNode) ? [n.name, n.superclass, n.body] : return
                         else return
                         end
      return unless made.is_a?(Prism::CallNode) && made.name == :new && made.receiver.is_a?(Prism::ConstantReadNode) && made.receiver.name == :Struct

      as = made.arguments&.arguments.to_a.dup
      kh = as.pop if as.last.is_a?(Prism::KeywordHashNode)
      return unless as.any? && as.all? { |a| a.is_a?(Prism::SymbolNode) && a.unescaped.match?(/\A[a-z_]\w*\z/) } && !made.block.is_a?(Prism::BlockArgumentNode)

      Shape.new(name, as.map(&:unescaped), mode(kh) || return, made, body || made.block, n)
    end

    def mode(kh)
      return :unset if kh.nil?
      return unless kh.elements.size == 1 && kh.elements[0].is_a?(Prism::AssocNode) && kh.elements[0].key.slice == "keyword_init:"

      { Prism::TrueNode => :true, Prism::FalseNode => :false, Prism::NilNode => :unset_nil }[kh.elements[0].value.class]
    end

    def uses(s)
      @uses ||= @nodes.grep(Prism::ConstantReadNode).group_by(&:name)
      (@uses[s.name] || []).reject { |u| @parent[u].is_a?(Prism::ClassNode) && @parent[u].constant_path.equal?(u) }
    end

    # クラスの使い方が全部わかるか
    def settled?(s)
      return false if @nodes.of(Prism::ConstantPathNode, Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ConstantPathNode) || n.is_a?(Prism::ConstantWriteNode) || n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.name == s.name && !n.equal?(s.top) }

      inside = s.body ? descendants(s.body) : []
      return false if inside.any? { |x| (x.is_a?(Prism::DefNode) && (x.name == :initialize || x.receiver)) || x.is_a?(Prism::SingletonClassNode) || x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) || (x.is_a?(Prism::CallNode) && (x.name == :class || (x.name == :new && !x.receiver.is_a?(Prism::ConstantReadNode)))) }

      uses(s).all? do |u|
        c = @parent[u]
        next true if c.is_a?(Prism::WhenNode)
        next %i[new ===].include?(c.name) && !c.safe_navigation? if c.is_a?(Prism::CallNode) && c.receiver.equal?(u)

        c.is_a?(Prism::ArgumentsNode) && (k = @parent[c]).is_a?(Prism::CallNode) && %i[is_a? kind_of? instance_of?].include?(k.name)
      end && !class_shown?
    end

    # `x.class` の値を、`.name` と `==` のほかに使うか（`p x.class` は `K(keyword_init: true)` を出す）。rescue で受けた例外のクラスはよい
    def class_shown?
      @nodes.grep(Prism::CallNode).any? do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :class
        next if only_rescued?(n.receiver)

        up = @parent[n]
        !(up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && %i[name == !=].include?(up.name))
      end
    end

    def keywords(c)
      kh = c.arguments&.arguments&.last
      kh if kh.is_a?(Prism::KeywordHashNode)
    end

    def convertible?(c, s)
      as = c.arguments&.arguments || []
      return true if mixed?(c, s)
      return false if c.block || heredocs_in?(c) || as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) }
      return false if (kh = keywords(c)) && !splat_hash?(kh.elements)
      return !kh || as.size == 1 && s.mode != :false || (kh.elements.any?(Prism::AssocNode) && !c.opening_loc.nil?) if s.mode != :true

      as.size <= 1
    end

    # `K.new(*xs, **h)`・`K.new(1, **h)`。どちらに値があるかは、動かすまで決まらない
    def mixed?(c, s)
      *front, kh = c.arguments&.arguments || []
      kh.is_a?(Prism::KeywordHashNode) && front.any? && (s.mode == :true || front.any?(Prism::SplatNode) || kh.elements.none?(Prism::AssocNode)) && front.none?(Prism::ForwardingArgumentsNode) &&
        splat_hash?(kh.elements) && c.block.nil? && !heredocs_in?(c)
    end

    def rewrite_new(c, s)
      as = c.arguments&.arguments || []
      return if as.empty?

      if mixed?(c, s)
        @helpers.push(helper(s), mixed_helper(s))
        return @edits[c] = -> { "__sr_new_mixed_#{s.name}([#{as[0..-2].map { text(_1) }.join(", ")}], #{hash_text(as.last.elements)})" }
      end

      kh = keywords(c)
      if s.mode == :true ? true : (kh && as.size == 1 && s.mode != :false)
        list = kh && in_order(kh.elements, s.members)
        return @edits[c] = -> { "#{s.name}.new(#{list.map { _1 ? value_text(_1) : "nil" }.join(", ")})" } if list

        @helpers << helper(s)
        @edits[c] = -> { "__sr_new_#{s.name}(#{kh ? hash_text(kh.elements) : text(as[0])})" }
      elsif kh
        # 位置の引数の後ろのキーワードは、最後のメンバーに入る Hash（空の `**h` は何も渡さないので扱わない）
        @edits[kh] = -> { hash_text(kh.elements) }
      end
    end

    # メンバーの順に並べた組（なければ nil）。評価の順が変わるとき・知らないキーワードがあるときは nil
    def in_order(elements, members)
      return unless elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) }

      at = elements.map { |e| members.index(e.key.unescaped) }
      return if at.any?(&:nil?) || (at != at.sort && !elements.all? { |e| read_only?(e.value) })

      list = Array.new(at.max + 1)
      elements.zip(at) { |e, i| list[i] = e }
      list
    end

    def mixed_helper(s)
      most = s.members.size
      alone = { true: "return(__sr_new_#{s.name}(xs[0])) if xs.size == 1; raise(ArgumentError, \"wrong number of arguments (given \#{xs.size}, expected 0)\") if xs.size > 1; " }.fetch(s.mode, "")
      "def __sr_new_mixed_#{s.name}(xs, h); #{"return(__sr_new_#{s.name}(h)) if xs.empty?; " if s.mode != :false}xs = xs + [h] unless h.empty?; " \
        "#{alone}raise(ArgumentError, \"struct size differs\") if xs.size > #{most}; #{s.name}.new(#{Array.new(most) { "xs[#{_1}]" }.join(", ")}); end"
    end

    # CRuby はメッセージを C の文字列として作るので、名前に NUL があればその前で切れる
    def helper(s)
      "def __sr_new_#{s.name}(h); raise(ArgumentError, \"wrong number of arguments (given 1, expected 0)\") unless h.is_a?(Hash); " \
        "__sr_out_of_model(\"a Struct member given by a key that is not a Symbol or a String\") unless h.keys.all? { |k| k.is_a?(Symbol) || k.is_a?(String) }; " \
        "n = h.size; h = h.to_h { |k, v| [k.to_s.to_sym, v] } unless h.keys.all? { |k| k.is_a?(Symbol) }; " \
        "extra = h.keys - [#{s.members.map { ":#{_1}" }.join(", ")}]; __sr_out_of_model(\"an unknown member given twice\") if !extra.empty? && n > h.size; raise(ArgumentError, \"unknown keywords: \#{extra.join(\", \").split(\"\\0\")[0]}\") unless extra.empty?; " \
        "#{s.name}.new(#{s.members.map { "h.fetch(:#{_1}, nil)" }.join(", ")}); end"
    end
  end
end
