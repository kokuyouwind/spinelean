# frozen_string_literal: true

require "prism"

# 意味論が持たない `Array#pack` と、数の書式の `String#unpack` を、spinelean の Ruby で書いた関数の呼び出しにする（docs/decisions/2026-12-24-array-pack.md）。
module SourceRewrite
  class PackPass < Pass
    include Prelude

    SOURCE = File.join(__dir__, "library_sources", "pack.rb")
    # どの値にも呼ぶメソッド。どこで定義し直しても、足した定義の動きが変わりうる
    EVERYWHERE = %i[is_a? nil? raise class].freeze

    # 意味論の unpack が持たない、8バイトの整数（`Q` は 2**63 以上がありうる）と Float だけの書式
    NUMBERS = /\A(?:(?:[qQjJ][<>]?|[dDeEfFgG])(?:\*|\d+)?)+\z/

    # 定義の名前 => [1行にした定義, その中で呼ぶメソッドの名前]
    def self.library
      @library ||= Prism.parse(File.read(SOURCE, encoding: "UTF-8")).value.statements.body.to_h do |d|
        names = []
        stack = [d]
        while (n = stack.pop)
          names << n.name if n.is_a?(Prism::CallNode)
          stack.concat(n.compact_child_nodes)
        end
        [d.name, [LibraryPass.one_line(d.slice), names.uniq]]
      end
    end

    private

    def plan
      packs = @nodes.select { |n| pack?(n) }
      unpacks = @nodes.select { |n| unpack?(n) }
      roots = [(:"#{PREFIX}pack" unless packs.empty?), (:"#{PREFIX}pack_buffer" if packs.any? { buffer(_1) }), (:"#{PREFIX}unpack" unless unpacks.empty?)].compact
      return if roots.empty?

      used = closure(roots)
      return if redefined?(used.flat_map { |k| PackPass.library[k][1] })

      own = @nodes.any? { |n| n.is_a?(Prism::DefNode) && n.name == :pack && n.receiver.nil? }
      packs.each { |n| pack(n, own) }
      unpacks.each { |n| @edits[n] = -> { "#{PREFIX}unpack(#{text(n.receiver)}, #{text(n.arguments.arguments[0])}, #{n.name == :unpack1})" } }
      prepend_definitions { used.map { |k| "#{PackPass.library[k][0]};" }.join(" ") }
    end

    # names と、そこから呼ぶ定義
    def closure(names)
      seen = []
      queue = names.dup
      while (k = queue.shift)
        next if seen.include?(k)

        seen << k
        queue.concat(PackPass.library[k][1] & PackPass.library.keys)
      end
      seen
    end

    # own: pack を定義したクラスがこのファイルにある（受け手が配列かは、動かすまで決まらない）
    def pack(n, own)
      list, format = own ? [temp, temp] : nil
      @edits[n] = lambda do
        x, f = text(n.receiver), text(n.arguments.arguments[0])
        next "#{PREFIX}pack_buffer(#{x}, #{f}, #{value_text(buffer(n))})" if buffer(n)

        own ? "(#{list} = #{x}; #{format} = #{f}; #{list}.is_a?(Array) ? #{PREFIX}pack(#{list}, #{format}) : #{list}.pack(#{format}))" : "#{PREFIX}pack(#{x}, #{f})"
      end
    end

    # `xs.pack(f)`。定数が受け手のもの（`Codec.pack(1)`）は、クラスの関数の呼び出し
    def pack?(n)
      return false unless n.is_a?(Prism::CallNode) && n.name == :pack && n.receiver && !n.safe_navigation? && n.block.nil? && !heredocs_in?(n)
      return false if [Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::SelfNode].any? { n.receiver.is_a?(_1) }

      as = n.arguments&.arguments || []
      return @nodes.none? { |d| d.is_a?(Prism::DefNode) && d.name == :pack } if buffer(n)

      as.size == 1 && [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].none? { as[0].is_a?(_1) }
    end

    # `xs.pack(f, buffer: b)` の `buffer: b`
    def buffer(n)
      as = n.arguments&.arguments || []
      return nil unless as.size == 2 && as[1].is_a?(Prism::KeywordHashNode) && as[1].elements.size == 1 && !as[0].is_a?(Prism::SplatNode)

      e = as[1].elements[0]
      e if e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "buffer"
    end

    # 書式が文字列リテラルで、数だけのもの
    def unpack?(n)
      return false unless n.is_a?(Prism::CallNode) && %i[unpack unpack1].include?(n.name) && n.receiver && !n.safe_navigation? && n.block.nil? && !heredocs_in?(n)
      return false if @src.match?(/\bdef\s+(?:\w+\.)?unpack1?\b/n)

      as = n.arguments&.arguments || []
      as.size == 1 && as[0].is_a?(Prism::StringNode) && as[0].unescaped.b.match?(NUMBERS) && as[0].unescaped.match?(/[^qj<>\d*]/)
    end

    def redefined?(names)
      @nodes.any? do |n|
        next n.superclass.respond_to?(:name) && n.superclass.name == :BasicObject if n.is_a?(Prism::ClassNode)
        next false unless n.is_a?(Prism::DefNode)
        next true if EVERYWHERE.include?(n.name) || (n.name == :pack && core?(owner_class(n)))

        names.include?(n.name) && core?(owner_class(n))
      end
    end

    # 足した定義が触る値になりうる組み込みのクラスか。ファイルの代わりのクラス（FilePass）の値は、pack の中に出てこない
    def core?(c) = !c.nil? && !%i[IO File Dir].include?(c.name) && (CORE_NAMES.include?(c.name) || (c.superclass.respond_to?(:name) && CORE_NAMES.include?(c.superclass.name)))
  end
end
