# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_lazy"

module SourceRewrite
  # 意味論が持たない、組み込みの小さなメソッドの呼び出しを、spinelean の Ruby で書いた関数の呼び出しにする
  # （docs/decisions/2026-12-25-small-forms.md。関数は library_sources/small_calls.rb）。
  #
  #   s.bytesplice(0, 1, "x")   __sr_bytesplice(s, [0, 1, "x"])
  #   Range.new(a, b)           __sr_range(a, b, false)
  #   Hash(x)                   __sr_hash(x)
  #   xs.map(&:itself)          xs.map { |x| x }
  class SmallCallPass < Pass
    include Prelude
    include SymbolBlocks
    include DefinedNames

    # 要素を順に取り出すだけで、Enumerator そのものを見せないメソッド
    WALKS = %i[to_a map collect flat_map select filter reject filter_map each_with_object sum count first include? to_h sort sort_by min_by max_by
               group_by partition reduce inject any? all? none? find zip with_index each_with_index each_slice each_cons tally join].freeze
    # 名前 => 関数。受け手のあるもの
    CALLS = { bytesplice: :bytesplice, undump: :undump }.freeze

    def self.pieces = @pieces ||= Pieces.new("small_calls.rb")

    private

    def plan
      return if helpers_redefined? || code.match?(/\bBasicObject\b|\bmethod_missing\b/n) || @root.statements.body.empty?

      # @named: このファイルが定義し直していて、組み込みのものとは限らない名前
      @named = Names.new(defined_names)
      @used = []
      @nodes.grep(Prism::CallNode).each { |n| call(n) unless @named.include?(n.name) || heredocs_in?(n) }
      return if @used.empty?

      prepend_definitions do
        defs = SmallCallPass.pieces.functions
        Pieces.closure(defs, @used.map { :"#{PREFIX}#{_1}" }).map { Pieces.line(defs[_1]) }.join.b
      end
    end

    def use(n, name, &blk)
      @used |= [name]
      @edits[n] = blk
    end

    def call(n)
      as = n.arguments&.arguments || []
      return if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || n.safe_navigation?

      plain_block(n) if symbol_block(n) == "itself" && !@named.include?(:itself)
      return kernel(n, as) if n.receiver.nil?
      return constant(n, as) if n.receiver.is_a?(Prism::ConstantReadNode)

      case n.name
      when *CALLS.keys then use(n, CALLS[n.name]) { "#{PREFIX}#{CALLS[n.name]}(#{[text(n.receiver), *("[#{as.map { text(_1) }.join(", ")}]" if n.name == :bytesplice)].join(", ")})" } if n.block.nil? && (n.name == :bytesplice || as.empty?)
      when :each_grapheme_cluster then use(n, :clusters) { "#{PREFIX}clusters(#{text(n.receiver)})" } if as.empty? && n.block.nil? && walked?(n)
      when :each_pair then pairs(n) if as.empty?
      end
    end

    def kernel(n, as)
      return unless n.name == :Hash && as.size == 1 && n.block.nil?

      use(n, :hash) { "#{PREFIX}hash(#{text(as[0])})" }
    end

    def constant(n, as)
      return range(n, as) unless n.name == :===
      return unless %i[Comparable Kernel Enumerable].include?(n.receiver.name) && as.size == 1

      @edits[n] = -> { "((#{text(as[0])}).is_a?(#{n.receiver.name}))" }
    end

    def range(n, as)
      return unless n.receiver.name == :Range && n.name == :new && n.block.nil? && [2, 3].include?(as.size)
      return if @nodes.grep(Prism::ClassNode).any? { |c| (c.name == :Range || c.superclass&.slice == "Range") }

      use(n, :range) { "#{PREFIX}range(#{as.map { text(_1) }.join(", ")}#{", false" if as.size == 2})" }
    end

    # `h.each_pair.map { … }`。Struct にもあるので、受け手のクラスは動かしてから見る
    def pairs(n)
      if n.block.nil?
        use(n, :pairs) { "#{PREFIX}pairs(#{text(n.receiver)})" } if walked?(n)
      elsif n.block.is_a?(Prism::BlockNode) && code.match?(/\bStruct\b/n)
        t = temp
        use(n, :pairs) { "(#{t} = (#{text(n.receiver)}); #{PREFIX}pairs(#{t}).each #{text(n.block)}; #{t})" } unless descendants(n.block).any?(Prism::BreakNode)
      end
    end

    # すぐ次に呼ぶメソッド
    def walker(n)
      up = @parent[n]
      up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && !up.safe_navigation? ? up : nil
    end

    def walked?(n) = (up = walker(n)) && WALKS.include?(up.name) && (!%i[with_index each_with_index each_slice each_cons map collect select filter reject filter_map flat_map sort_by min_by max_by group_by partition find].include?(up.name) || up.block)
  end

  # `x&.f(…)` を `((t = x).nil? ? nil : t.f(…))` にする。harness/ast.rb も `&.` を読むが、受け手の書き方を見て読むメソッドと、
  # ほかの書き換えは、ふつうの呼び出しだけを見る
  class SafeCallPass < Pass
    WRITES = [Prism::CallOperatorWriteNode, Prism::CallOrWriteNode, Prism::CallAndWriteNode].freeze

    private

    def plan
      return if code.match?(/\bdef nil\?|\bBasicObject\b/n)

      @nodes.each do |n|
        next unless (n.is_a?(Prism::CallNode) || WRITES.any? { n.is_a?(_1) }) && n.safe_navigation? && n.message_loc && !heredocs_in?(n)

        # `self&.f` は、private の f も呼べる
        me = n.receiver.is_a?(Prism::SelfNode)
        @edits[n] = lambda do
          t = me ? "self" : temp
          "(#{me ? t : "(#{t} = (#{text(n.receiver)}))"}.nil? ? nil : #{t}.#{render(n.message_loc.start_offset, n.location.end_offset, n.compact_child_nodes - [n.receiver])})"
        end
      end
    end
  end

  # ブロックのない `loop` を、nil を渡し続ける `Enumerator.new { |y| … }` にする（GeneratorPass が読める形にする）
  class LoopPass < Pass
    include DefinedNames

    private

    def plan
      loops = @nodes.grep(Prism::CallNode).select { |n| n.name == :loop && n.receiver.nil? && n.arguments.nil? && n.block.nil? }
      return if loops.empty? || defined_names.include?(:loop) || @nodes.any? { |n| n.class.name.match?(/LocalVariable/) && n.respond_to?(:name) && n.name == :loop }

      sizes, loops = loops.partition { |n| (up = @parent[n]).is_a?(Prism::CallNode) && up.receiver.equal?(n) && up.name == :size && up.arguments.nil? }
      sizes.each { |n| @edits[@parent[n]] = -> { "Float::INFINITY" } }
      # Enumerator.new の size は nil なので、変数に入れたものの size を聞きうるなら書き換えない
      return if @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::CallNode) && n.name == :size && sizes.none? { |l| n.receiver.equal?(l) } && !SIZED.any? { n.receiver.is_a?(_1) }) || (n.is_a?(Prism::SymbolNode) && n.unescaped == "size") }

      loops.each { |n| @edits[n] = -> { (y = temp) && "Enumerator.new { |#{y}| while true; #{y} << nil; end }" } }
    end

    SIZED = [Prism::ArrayNode, Prism::StringNode, Prism::HashNode, Prism::CallNode, Prism::RangeNode, Prism::ParenthesesNode].freeze
    private_constant :SIZED
  end

  # String の `clamp`。CRuby は受け手か端のオブジェクトそのものを返すが、意味論は同じ中身の新しい値を返す。同じオブジェクトかが見えるファイル
  # （SEEN）では、比べて選ぶ関数にする。そのままで読めるファイルにも使う（`SourceRewrite.fill`）
  class ClampPass < Pass
    include Prelude
    include DefinedNames

    SEEN = /\bequal\?|\bobject_id\b|__id__|<<|\w!(?!=)|\b(?:replace|insert|concat|prepend|clear|setbyte|force_encoding|append_as_bytes|bytesplice|compare_by_identity)\b|\]\s*=(?![=~])/n

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| n.name == :clamp && n.receiver && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n) && clamp?(n.arguments&.arguments || []) }
      return if calls.empty? || !code.match?(SEEN) || helpers_redefined? || defined_names.include?(:clamp) || text_order_redefined?

      calls.each { |n| @edits[n] = -> { "#{PREFIX}clamp(#{[n.receiver, *n.arguments.arguments].map { text(_1) }.join(", ")})" } }
      sizes = calls.map { _1.arguments.arguments.size }
      prepend_definitions do
        "def #{PREFIX}clamp(x, a#{", b = :#{PREFIX}none" if sizes.include?(1)}#{", b" unless sizes.include?(1)}); " \
          "#{"return #{PREFIX}clamp_in(x, a) if :#{PREFIX}none == b; " if sizes.include?(1)}return x.clamp(a, b) unless x.is_a?(String) && (a.nil? || a.is_a?(String)) && (b.nil? || b.is_a?(String)); #{PREFIX}clamp_text(x, a, b); end; " \
          "def #{PREFIX}clamp_text(x, a, b); raise(ArgumentError, \"min argument must be less than or equal to max argument\") if !a.nil? && !b.nil? && a > b; return a if !a.nil? && x < a; return b if !b.nil? && x > b; x; end; " \
          "#{"def #{PREFIX}clamp_in(x, r); return x.clamp(r) unless x.is_a?(String) && r.is_a?(Range) && (r.begin.nil? || r.begin.is_a?(String)) && (r.end.nil? || r.end.is_a?(String)); raise(ArgumentError, \"cannot clamp with an exclusive range\") if r.exclude_end? && !r.end.nil?; #{PREFIX}clamp_text(x, r.begin, r.end); end; " if sizes.include?(1)}"
      end
    end

    # String どうしの `<=>` を、このファイルが変えうるか。ほかのクラスの `<=>` は、足す関数の `x.clamp(a, b)` がそのまま呼ぶ
    def text_order_redefined?
      return false unless defined_names.include?(:<=>)

      defs = @nodes.grep(Prism::DefNode).select { |d| d.name == :<=> }
      defs.empty? || defs.any? { |d| !(c = @parent[@parent[d]]).is_a?(Prism::ClassNode) || CORE_NAMES.include?(c.name) }
    end

    # 数のリテラルを端に書いたものは、String の clamp ではない
    def clamp?(as)
      [1, 2].include?(as.size) && as.none? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode, Prism::IntegerNode, Prism::FloatNode].any? { |k| a.is_a?(k) } || (a.is_a?(Prism::RangeNode) && [a.left, a.right].any? { |e| e.is_a?(Prism::IntegerNode) || e.is_a?(Prism::FloatNode) }) }
    end
  end

  # 意味論が持たない組み込みの例外クラスを、例外クラスの定義にする。どれもメッセージだけを持つ。意味論が自分で起こすのは RegexpError だけ
  class CoreErrorPass < Pass
    include Prelude

    # 名前 => すぐ上のクラス
    CLASSES = { ScriptError: :Exception, NotImplementedError: :ScriptError, LoadError: :ScriptError, SecurityError: :Exception,
                RegexpError: :StandardError }.freeze

    private

    def plan
      used = @nodes.grep(Prism::ConstantReadNode).map(&:name) & CLASSES.keys
      used |= [:RegexpError] if regexp_error_rescued?
      return if used.empty? || @nodes.any? { |n| [Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode].any? { |k| n.is_a?(k) } && used.include?(n.name) }

      used |= used.filter_map { |c| CLASSES[c] if CLASSES.key?(CLASSES[c]) }
      prepend_definitions { CLASSES.keys.select { used.include?(_1) }.map { |c| "class #{c} < #{CLASSES[c]}; end; " }.join }
    end

    # 動かすときに作る正規表現が正しくなければ RegexpError になり、`rescue => e` でも受け止められる
    def regexp_error_rescued?
      [Prism::RescueNode, Prism::RescueModifierNode].any? { |k| @nodes.any?(k) } &&
        (@nodes.any?(Prism::InterpolatedRegularExpressionNode) || @nodes.grep(Prism::ConstantReadNode).any? { |c| c.name == :Regexp })
    end
  end
end
