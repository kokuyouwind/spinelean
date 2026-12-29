# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_functions"

# 意味論が持たない `Array#pack` と、意味論の `String#unpack` が持たない値や書式のある unpack を、spinelean の Ruby で書いた関数の
# 呼び出しにする（docs/decisions/2026-12-24-array-pack.md・2026-12-25-unpack-directives.md）。
module SourceRewrite
  class PackPass < Pass
    include LibraryFunctions

    SOURCE = File.join(__dir__, "library_sources", "pack.rb")
    # 意味論の unpack で足りる書式（int64 に収まる整数と、`0`・`1`・16進の数字だけの文字列）
    NATIVE = /\A(?:[cCsSiIlLnNvVbBhH][<>]?(?:\*|\d+)?|\s)*\z/
    # ASCII だけの文字列なら、意味論の unpack で足りる書式
    PLAIN = /\A(?:[aAcCsSiIlLnNvVbBhH][<>]?(?:\*|\d+)?|\s)*\z/
    # 変換を自分で定義した値がありうるか
    CONVERTING = /\b(?:to_str|to_int|to_f|method_missing|respond_to_missing\?|instance_eval|class_eval|define_method|BasicObject)\b/n

    private

    def plan
      packs = @nodes.grep(Prism::CallNode).select { |n| pack?(n) }
      unpacks = @nodes.grep(Prism::CallNode).select { |n| unpack?(n) }
      own = @nodes.grep(Prism::DefNode).any? { |n| n.name == :pack && n.receiver.nil? }
      roots = [(:"#{PREFIX}pack" unless packs.empty?), (:"#{PREFIX}pack_buffer" if packs.any? { buffer(_1) || options(_1) || (own && keywords(_1)) }), (:"#{PREFIX}unpack_all" unless unpacks.empty?)].compact
      # 足した関数は、配列や文字列をよけいに作る
      return if roots.empty? || code.match?(/\bGC\s*\.\s*(?:count|stat)\b/n)

      used = closure(roots)
      return if library_redefined?(used) || @nodes.grep(Prism::DefNode).any? { |n| %i[pack unpack unpack1].include?(n.name) && core?(owner_class(n)) }

      packs.each { |n| pack(n, own) }
      unpacks.each { |n| unpack(n) }
      prepend_definitions { "def #{PREFIX}pack_plain() = #{!code.match?(CONVERTING)}; #{used.map { |k| "#{library[k][0]};" }.join(" ")} #{OPTIONS if packs.any? { options(_1) || (own && keywords(_1)) }}" }
    end

    # `xs.pack(f, **h)`。`buffer:` のほかの名前は ArgumentError、`buffer: nil` は渡さないのと同じ
    OPTIONS = "def #{PREFIX}pack_options(xs, f, h); extra = h.keys - [:buffer]; raise(ArgumentError, \"unknown keyword\#{\"s\" if extra.size > 1}: \#{extra.map { |k| k.inspect }.join(\", \")}\") unless extra.empty?; " \
              "h[:buffer].nil? ? #{PREFIX}pack(xs, f) : #{PREFIX}pack_buffer(xs, f, h[:buffer]); end; ".freeze

    # own: pack を定義したクラスがこのファイルにある（受け手が配列かは、動かすまで決まらない）
    def pack(n, own)
      list, format = own ? [temp, temp] : nil
      @edits[n] = lambda do
        x, f = text(n.receiver), text(n.arguments.arguments[0])
        if own && keywords(n)
          h = temp
          next "(#{list} = #{x}; #{format} = #{f}; #{h} = #{hash_text(keywords(n).elements)}; #{list}.is_a?(Array) ? #{PREFIX}pack_options(#{list}, #{format}, #{h}) : #{list}.pack(#{format}, **#{h}))"
        end
        next "#{PREFIX}pack_buffer(#{x}, #{f}, #{value_text(buffer(n))})" if buffer(n)

        next "#{PREFIX}pack_options(#{x}, #{f}, #{hash_text(options(n).elements)})" if options(n)

        own ? "(#{list} = #{x}; #{format} = #{f}; #{list}.is_a?(Array) ? #{PREFIX}pack(#{list}, #{format}) : #{list}.pack(#{format}))" : "#{PREFIX}pack(#{x}, #{f})"
      end
    end

    # `xs.pack(f)`。定数が受け手のもの（`Codec.pack(1)`）は、クラスの関数の呼び出し
    def pack?(n)
      return false unless n.is_a?(Prism::CallNode) && n.name == :pack && n.receiver && !n.safe_navigation? && unused_block?(n) && !heredocs_in?(n)
      return false if [Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::SelfNode].any? { n.receiver.is_a?(_1) }

      as = n.arguments&.arguments || []
      return true if buffer(n) || options(n) || (keywords(n) && @nodes.grep(Prism::DefNode).any? { |d| d.name == :pack })

      as.size == 1 && [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].none? { as[0].is_a?(_1) }
    end

    # pack は、`&k` で渡されたブロックを使わない
    def unused_block?(n) = n.block.nil? || (n.block.is_a?(Prism::BlockArgumentNode) && quiet_block?(n.block))

    # `xs.pack(f, buffer: b)` の `buffer: b`
    def buffer(n)
      as = n.arguments&.arguments || []
      return nil unless as.size == 2 && as[1].is_a?(Prism::KeywordHashNode) && as[1].elements.size == 1 && !as[0].is_a?(Prism::SplatNode)

      e = as[1].elements[0]
      e if e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "buffer"
    end

    # `xs.pack(f, …)` のキーワード
    def keywords(n)
      as = n.arguments&.arguments || []
      as[1] if as.size == 2 && as[1].is_a?(Prism::KeywordHashNode) && !as[0].is_a?(Prism::SplatNode)
    end

    # buffer のほかの形の、`xs.pack(f, **h)` のキーワード
    def options(n)
      as = n.arguments&.arguments || []
      as[1] if as.size == 2 && as[1].is_a?(Prism::KeywordHashNode) && !as[0].is_a?(Prism::SplatNode) && buffer(n).nil? && splat_hash?(as[1].elements)
    end

    # 意味論が持たない書式の `s.unpack(f)`・`s.unpack1(f, offset: i)`
    def unpack?(n)
      return false unless n.is_a?(Prism::CallNode) && %i[unpack unpack1].include?(n.name) && n.receiver && !n.safe_navigation? && n.block.nil? && !heredocs_in?(n)
      return false if [Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::SelfNode].any? { n.receiver.is_a?(_1) } || (offset(n) && code.match?(/\bdef\s+unpack1?\b/n))

      as = n.arguments&.arguments || []
      return false unless as.size == 1 || offset(n)
      return false if [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { as[0].is_a?(_1) }

      !as[0].is_a?(Prism::StringNode) || !as[0].unescaped.b.match?(NATIVE) || !offset(n).nil?
    end

    # `s.unpack(f, offset: i)` の `offset: i`
    def offset(n)
      as = n.arguments&.arguments || []
      return nil unless as.size == 2 && as[1].is_a?(Prism::KeywordHashNode) && as[1].elements.size == 1

      e = as[1].elements[0]
      e if e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && e.key.unescaped == "offset"
    end

    # 受け手が String とわからなければ、動かすときに確かめる（ほかの値なら、意味論の NoMethodError になる）
    def unpack(n)
      a = n.arguments.arguments[0]
      plain = offset(n).nil? && a.is_a?(Prism::StringNode) && a.unescaped.b.match?(PLAIN)
      known = !plain && [Prism::StringNode, Prism::InterpolatedStringNode].any? { n.receiver.is_a?(_1) } || (!plain && n.receiver.is_a?(Prism::CallNode) && (n.receiver.name == :b || pack?(n.receiver)))
      # 自作の unpack がなければ、String でない受け手は NoMethodError になるだけで、offset: を見ない
      kept = offset(n) && code.match?(/\bdef\s+[\w.]*\bunpack1?\b|\bmethod_missing\b|:unpack1?\b/n)
      s, format, from = known ? nil : [temp, temp, temp]
      @edits[n] = lambda do
        x, f, i = text(n.receiver), text(n.arguments.arguments[0]), offset(n) ? value_text(offset(n)) : "0"
        next "#{PREFIX}unpack_all(#{x}, #{f}, #{n.name == :unpack1}, #{i})" if known

        "(#{s} = #{x}; #{format} = #{f}; #{"#{from} = #{i}; " if offset(n)}#{s}.is_a?(String)#{" && !#{s}.ascii_only?" if plain} ? #{PREFIX}unpack_all(#{s}, #{format}, #{n.name == :unpack1}, #{offset(n) ? from : "0"}) : #{s}.#{n.name}(#{format}#{", offset: #{from}" if kept}))"
      end
    end
  end
end
