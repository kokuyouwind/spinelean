# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # String のメソッドの、同じ値を返す別の書き方があるもの（docs/decisions/2026-12-25-string-forms.md）
  #
  #   s.split(nil)                    s.split(" ")
  #   s.split(nil, 2)、s.split(" ", 2)
  #                                   __sr_split_limit(s, 2)（空白で分ける split の、個数の上限）
  #   s.each_byte.sum                 __sr_each_byte(s).sum（String なら s.bytes）
  #   s.lines("")、s.each_line("") { … }
  #                                   __sr_paragraphs(s, false)（空の行で区切った並び）
  #   s.gsub("a", "[\\&]")            s.gsub(/a/, "[\\&]")
  #   s.gsub!("a") { … }              s.gsub!(/a/) { … }
  class StringFormPass < Pass
    include Prelude

    NAMES = %i[split each_byte each_codepoint each_grapheme_cluster lines each_line sub gsub sub! gsub!].freeze
    # ブロックのない each_byte などの代わりに使う、並びを返すメソッド
    LISTS = { each_byte: :bytes, each_codepoint: :codepoints, each_grapheme_cluster: :grapheme_clusters }.freeze
    # Enumerator に呼んでも、同じ要素の配列に呼んでも、値が同じメソッド
    READERS = %i[to_a entries sum map collect flat_map filter_map select filter reject reduce inject first count include? member? min max minmax min_by max_by
                 sort sort_by to_set tally group_by partition find detect find_index any? all? none? one? take drop take_while drop_while each_with_object uniq zip].freeze

    INDEXERS = %i[with_index each_with_index].freeze
    COMPARE = %i[== != === <= >=].freeze

    # 書き換える形の種類（なければ nil）。harness/ast.rb は、ここで値の返るものがあるファイルを、書き換えて読む
    def self.kind(n)
      return if !NAMES.include?(n.name) || n.receiver.nil? || n.safe_navigation?

      as = n.arguments&.arguments || []
      p = as[0]
      case n.name
      when :split then :split if (p.is_a?(Prism::NilNode) && as.size <= 2) || (as.size == 2 && p.is_a?(Prism::StringNode) && p.unescaped == " " && !as[1].is_a?(Prism::SplatNode))
      when *LISTS.keys then :list if as.empty? && n.block.nil?
      when :lines, :each_line then :paragraphs if p.is_a?(Prism::StringNode) && p.unescaped.empty?
      else
        return unless p.is_a?(Prism::StringNode) && p.unescaped.ascii_only? && !p.unescaped.empty?

        # 文字列のパターンのうち、意味論が読まない形
        :pattern if as.size == 1 ? %i[sub! gsub!].include?(n.name) && n.block : n.block.nil? && as.size == 2 && backslash?(as[1])
      end
    end

    # 置き換えの文字列の `\\`。`\k<…>` は、名前のある組がないときの例外が違いうる。固定した Spinel は、
    # 文字列のパターンの置き換えの前後の文字列（逆引用符と引用符）をそのまま出す
    def self.backslash?(r)
      parts = r.is_a?(Prism::InterpolatedStringNode) ? r.parts.grep(Prism::StringNode) : [r].grep(Prism::StringNode)
      parts.any? { _1.unescaped.b.include?("\\") } && parts.none? { _1.unescaped.b.gsub("\\\\", "").match?(/\\[k`']/n) }
    end

    def self.changes?(source) = SourceRewrite.apply(source, [self]) != source

    private

    def plan
      forms = @nodes.grep(Prism::CallNode).select { self.class.kind(_1) }
      return if forms.empty? || helpers_redefined?

      @own = method_names
      return if @own.include?(:to_str)

      @asked = {}
      # 文字列のパターンが残す `$~` は、`inspect` の結果が正規表現のものと違う
      @whole_match = code.match?(/\$~|LAST_MATCH_INFO|last_match/n)
      forms.each do |n|
        next if @own.include?(n.name) || heredocs_in?(n)

        first = n.arguments&.arguments&.first
        case self.class.kind(n)
        when :split then split(n, first)
        when :list then listed(n)
        when :paragraphs then paragraphs(n, n.arguments.arguments)
        when :pattern then @whole_match || @edits[first] = -> { "/#{Regexp.escape(first.unescaped).gsub("/", "\\/")}/" }
        end
      end
      prepend_definitions { @asked.keys.map { |k| definition(k) }.join(" ") } if @asked.any?
    end

    def split(n, nil_or_space)
      as = n.arguments.arguments
      return @edits[nil_or_space] = -> { '" "' } if as.size == 1
      return if n.block || as[1].is_a?(Prism::SplatNode) || as[1].is_a?(Prism::KeywordHashNode)

      @asked[:split_limit] = true
      @edits[n] = -> { "#{PREFIX}split_limit(#{text(n.receiver)}, #{text(as[1])})" }
    end

    # `s.each_byte.sum`・`s.each_byte.with_index.map { … }`。Enumerator を値として使う形（`next` や `inspect`）は、そのまま
    def listed(n)
      return if @own.include?(LISTS[n.name]) || !read_as_array?(n)

      @asked[n.name] = true
      # 配列に with_index はないので、配列の Enumerator にする
      @edits[n] = -> { "#{PREFIX}#{n.name}(#{text(n.receiver)})#{".each" if @parent[n].name == :with_index}" }
    end

    def read_as_array?(n)
      up = @parent[n]
      return false unless up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !up.safe_navigation? && !@own.include?(up.name)
      # `with_index { … }` の値は受け手の String なので、値を使わないときだけ
      return up.block.nil? ? read_as_array?(up) : discarded?(up) && calm?(up.block) if INDEXERS.include?(up.name)

      # `each_line("").size` は nil
      (READERS.include?(up.name) || (up.name == :size && LISTS.key?(n.name))) && calm?(up.block)
    end

    def discarded?(n)
      up = @parent[n]
      up.is_a?(Prism::StatementsNode) && (@parent[up].is_a?(Prism::ProgramNode) || !up.body.last.equal?(n))
    end

    # ブロックが、読んでいる途中の String を書き換えないか。`each_with_object([]) { |b, a| a << b }` の a は配列
    def calm?(b)
      return true if b.nil?

      memo = array_memo(b)
      descendants(b).grep(Prism::CallNode).none? do |c|
        next false if memo && c.receiver.is_a?(Prism::LocalVariableReadNode) && c.receiver.name == memo

        c.name == :<< || c.name.end_with?("!") || (c.name.end_with?("=") && !COMPARE.include?(c.name)) || FreshStrings::MUTATORS.include?(c.name.name) || @own.include?(c.name)
      end
    end

    # `each_with_object([]) { |b, a| … }` の a の名前。ブロックの中で a に別の値を入れていれば nil
    def array_memo(b)
      up = @parent[b]
      return unless b.is_a?(Prism::BlockNode) && up.name == :each_with_object && up.arguments&.arguments&.first.is_a?(Prism::ArrayNode)

      m = b.parameters.is_a?(Prism::BlockParametersNode) && b.parameters.parameters&.requireds&.[](1)
      m.name if b.body && m.is_a?(Prism::RequiredParameterNode) && bindings_in(b, m.name).none?
    end

    def bindings_in(b, name) = descendants(b.body).select { |n| n.class.name.match?(/::LocalVariable\w*(?:Write|Target)Node\z/) && n.name == name }

    # 引数が "" のときだけ。ほかの区切りは意味論が読む
    def paragraphs(n, as)
      chomp = as[1] ? chomp_value(as[1]) : "false"
      return if chomp.nil? || as.size > 2

      b = n.block
      return if n.name == :lines ? !b.nil? : !(b.is_a?(Prism::BlockNode) ? calm?(b) : b.nil? && read_as_array?(n))

      @asked[:paragraphs] = true
      if b.nil?
        @edits[n] = -> { "#{PREFIX}paragraphs(#{text(n.receiver)}, #{chomp})" }
      elsif discarded?(n)
        @edits[n] = -> { "#{PREFIX}paragraphs(#{text(n.receiver)}, #{chomp}).each #{text(b)}" }
      else
        t = temp
        @edits[n] = -> { "(#{t} = (#{text(n.receiver)}); #{PREFIX}paragraphs(#{t}, #{chomp}).each #{text(b)}; #{t})" }
      end
    end

    def chomp_value(k)
      return unless k.is_a?(Prism::KeywordHashNode) && k.elements.size == 1 && (e = k.elements[0]).is_a?(Prism::AssocNode)
      return unless e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "chomp"

      { Prism::TrueNode => "true", Prism::FalseNode => "false" }[e.value.class]
    end

    def definition(k)
      return PARAGRAPHS if k == :paragraphs
      return SPLIT_LIMIT if k == :split_limit

      # StringIO などは、もとの Enumerator のまま。正しくない文字の手前で止まる `first` などは、`codepoints` のように例外にならない
      "def #{PREFIX}#{k}(x); x.is_a?(String)#{" && x.valid_encoding?" if k == :each_codepoint} ? x.#{LISTS[k]} : #{k == :each_grapheme_cluster ? "#{PREFIX}out_of_model(\"#{k} of this value\")" : "x.#{k}"}; end;"
    end

    # 上限が1なら前の空白も残し、それ以外は先に落とす。NUL は空白に数えない
    SPLIT_LIMIT = "def #{PREFIX}split_limit(x, n); x.is_a?(String) && n.is_a?(Integer) || #{PREFIX}out_of_model(\"split with a limit\"); " \
                  "n == 1 && !x.empty? ? [x.dup] : (y = x.sub(/\\A[\\t\\n\\v\\f\\r ]+/, \"\"); " \
                  "y.empty? ? (x.empty? || n == 0 ? [] : [\"\"]) : y.split(/[\\t\\n\\v\\f\\r ]+/, n)); end;".freeze

    # 段落の後に続く改行は、どの段落にも入らない。最後の段落は chomp でも改行を落とさない。
    # chomp が落とす "\r" は、改行の前に奇数個並ぶときの1つだけ（CRuby の動き）
    PARAGRAPHS = <<~'RUBY'.lines.map(&:strip).join(" ").gsub("PREFIX__", PREFIX).freeze
      def PREFIX__paragraphs(x, chomp);
      return (chomp ? x.each_line("", chomp: true).to_a : x.each_line("").to_a) if !x.is_a?(String);
      out = [];
      i = 0;
      a = b = -1;
      while i < x.size;
      a = x.index("\n\n", i) if a && a < i;
      b = x.index("\n\r\n", i) if b && b < i;
      if a.nil? && b.nil?;
      out.push(x[i, x.size]);
      i = x.size;
      else;
      wide = a.nil? || (!b.nil? && b < a);
      j = wide ? b : a;
      k = j + (wide ? 3 : 2);
      n = 0;
      n += 1 while chomp && n < j - i && x[j - 1 - n] == "\r";
      out.push(chomp ? x[i, j - i - n % 2] : x[i, k - i]);
      i = k;
      i += (x[i] == "\n" ? 1 : 2) while x[i] == "\n" || x[i, 2] == "\r\n";
      end;
      end;
      out;
      end;
    RUBY
  end
end
