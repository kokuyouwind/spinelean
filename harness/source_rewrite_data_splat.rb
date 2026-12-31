# frozen_string_literal: true

require "prism"

# Data の `K.new(**h)`・`x.with(**h)` と、Symbol でないキー（docs/decisions/2026-12-24-keyword-box.md）
module SourceRewrite
  # キーワードを1つの Hash にまとめ、Hash から順にメンバーへ入れる関数 `__sr_data_K(h)` を通す。関数は、CRuby の rb_data_initialize_m と同じ順で、
  # 足りないメンバー、知らないキーワードを調べる。`x.with(**h)` は、x の中身に h を重ねて同じ関数に渡す。
  class DataSplatPass < Pass
    include Prelude

    private

    def plan
      makers = @nodes.grep(Prism::CallNode).select { |n| n.name == :define && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Data }
      return if makers.empty? || helpers_redefined? || code.match?(/\b(?:BasicObject|const_get|prepend|refine|undef|undef_method|remove_method)\b/n)

      @shapes = @root.statements.body.filter_map { |s| shape(s) }.to_h
      @makers = @root.statements.body.filter_map { |s| (k = shape(s)) && [k[0], s.location.start_offset] }.to_h
      return if @shapes.size != makers.size || @nodes.grep(Prism::DefNode).any? { |n| %i[initialize new with to_h members allocate].include?(n.name) && !plain_class?(n) }
      return if @nodes.grep(Prism::ClassNode).any? { |n| (n.is_a?(Prism::ClassNode) && ((n.superclass.is_a?(Prism::ConstantReadNode) && @shapes.key?(n.superclass.name)) || (@shapes.key?(n.name) && !@root.statements.body.include?(n)))) }

      @used = []
      @nodes.grep(Prism::CallNode).each { |n| call(n) }
      prepend_definitions { "#{@used.uniq.map { |k| helper(k) }.join}#{common}" } unless @used.empty?
    end

    # Data でないクラスの本体の def
    def plain_class?(d) = !(c = owner_class(d)).nil? && !@shapes.key?(c.name)

    # トップレベルの `K = Data.define(:a, :b)`・`class K < Data.define(:a, :b)` の [K, メンバー]
    def shape(s)
      name, made = case s
                   when Prism::ConstantWriteNode then [s.name, s.value]
                   when Prism::ClassNode then [s.name, s.superclass]
                   end
      return unless made.is_a?(Prism::CallNode) && made.name == :define && made.receiver.is_a?(Prism::ConstantReadNode) && made.receiver.name == :Data

      as = made.arguments&.arguments || []
      return unless as.any? && as.all? { |a| a.is_a?(Prism::SymbolNode) && a.unescaped.match?(/\A[a-z_]\w*\z/) } && !made.block.is_a?(Prism::BlockArgumentNode)

      [name, as.map(&:unescaped)]
    end

    def call(n)
      as = n.arguments&.arguments || []
      return mixed(n, as) if as.size > 1
      return unless as.size == 1 && as[0].is_a?(Prism::KeywordHashNode) && n.block.nil? && n.receiver && !n.safe_navigation? && !heredocs_in?(n)
      return if plain?(n, as[0].elements)

      if n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && @shapes.key?(n.receiver.name)
        @used << n.receiver.name
        @edits[n] = -> { "#{PREFIX}data_#{n.receiver.name}(#{hash_text(as[0].elements)})" }
      elsif n.name == :with
        # 後ろで作るクラスは、ここを通るときにまだないことがある。そのクラスの値が来たら対象外で止まる
        known = @shapes.keys.select { |k| @makers[k] < n.location.start_offset }
        return if known.empty?

        @used.concat(known)
        @edits[n] = lambda do
          x, h = temp, temp
          arms = known.map { |k| "#{x}.is_a?(#{k}) ? (#{h}.empty? ? #{x} : #{PREFIX}data_#{k}(#{x}.to_h.merge(#{h}))) : " }.join
          "(#{x} = #{text(n.receiver)}; #{h} = #{hash_text(as[0].elements)}; #{arms}#{PREFIX}out_of_model(\"keyword arguments to with of another class\"))"
        end
      end
    end

    # `K.new(*xs, **h)`。どちらか片方だけに値があるときは、その片方で作り、両方にあれば引数の数の例外になる
    def mixed(n, as)
      return unless n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && @shapes.key?(n.receiver.name) && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n)
      return unless as.last.is_a?(Prism::KeywordHashNode) && as[0..-2].none?(Prism::ForwardingArgumentsNode)

      (@mixed ||= []) << n.receiver.name
      @used << n.receiver.name
      @edits[n] = -> { "#{PREFIX}data_new_#{n.receiver.name}([#{as[0..-2].map { text(_1) }.join(", ")}], #{hash_text(as.last.elements)})" }
    end

    # そのまま読める `a: 1` の並びか。new にメンバーの順でなく並べた形は、値を順に読んで Hash にまとめる
    def plain?(n, elements)
      return false unless elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) }

      keys = elements.map { |e| e.key.unescaped }
      members = n.name == :new && n.receiver.is_a?(Prism::ConstantReadNode) && @shapes[n.receiver.name]
      !members || keys == members.first(keys.size)
    end

    def helper(name)
      members = @shapes[name]
      list = "[#{members.map { ":#{_1}" }.join(", ")}]"
      "def #{PREFIX}data_#{name}(h); v = #{PREFIX}data_values(h, #{list}); #{name}.new(#{members.each_index.map { "v[#{_1}]" }.join(", ")}); end; " \
        "#{mixed_helper(name, members) if @mixed&.include?(name)}"
    end

    def mixed_helper(name, members)
      many = members.size
      "def #{PREFIX}data_new_#{name}(xs, h); " \
        "return(xs.empty? ? #{PREFIX}data_#{name}(h) : raise(ArgumentError, \"wrong number of arguments (given \#{xs.size + 1}, expected 0)\")) unless h.empty?; " \
        "raise(ArgumentError, \"wrong number of arguments (given \#{xs.size}, expected #{many.zero? ? 0 : "0..#{many}"})\") if xs.size > #{many}; " \
        "k = {}; [#{members.map { ":#{_1}" }.join(", ")}].each_with_index { |m, i| k[m] = xs[i] if i < xs.size }; #{PREFIX}data_#{name}(k); end; "
    end

    def common
      "def #{PREFIX}data_values(h, names); values = names.map { |n| nil }; given = names.map { |n| false }; extra = []; " \
        "h.each { |k, v| #{PREFIX}data_key(k); i = names.index(k.to_sym); if i.nil?; extra << k; else; values[i] = v; given[i] = true; end }; " \
        "lost = []; names.each_with_index { |n, i| lost << n unless given[i] }; " \
        "raise(ArgumentError, \"missing keyword\#{lost.size > 1 ? \"s\" : \"\"}: \#{lost.map { |n| n.inspect }.join(\", \")}\") unless lost.empty?; " \
        "raise(ArgumentError, \"unknown keyword\#{extra.size > 1 ? \"s\" : \"\"}: \#{extra.map { |n| n.inspect }.join(\", \")}\") unless extra.empty?; values; end; " \
        "def #{PREFIX}data_key(k); return(nil) if k.is_a?(Symbol) || k.is_a?(String); " \
        "raise(TypeError, \"\#{k.inspect} is not a symbol nor a string\") if k.nil? || true == k || false == k || k.is_a?(Numeric); " \
        "#{PREFIX}out_of_model(\"a keyword of a Data that is not a Symbol or a String\"); end; "
    end
  end
end
