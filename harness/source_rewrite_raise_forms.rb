# frozen_string_literal: true

require_relative "source_rewrite_self_calls"

module SourceRewrite
  # `raise` の、例外を渡さない書き方と、使われないブロック（docs/decisions/2026-12-29-block-shapes.md）
  #
  #   raise(cause: c)       (c; raise(ArgumentError, "only cause is given with no arguments"))
  #   raise(x: 1)           raise(TypeError, "exception class/object expected")
  #   raise(**h)            h の中身を見て、上の2つか `raise`
  #   raise(*a, &b)         raise(*a)
  #   NoMethodError.new("m", :f, [1]).args    [1]
  class RaiseFormPass < Pass
    include DefinedNames

    NAMES = %i[raise fail].freeze
    ONLY_CAUSE = "raise(ArgumentError, \"only cause is given with no arguments\")"
    NOT_ERROR = "raise(TypeError, \"exception class/object expected\")"

    private

    def plan
      # 足した raise と、下の3つのメソッドが、このファイルのものになりうるか
      named = defined_names
      return if NAMES.intersect?(named) || code.match?(/\bBasicObject\b|\bmethod_missing\b/n)

      @hash_methods = %i[empty? size key? is_a? <= exception].none? { |m| named.include?(m) }
      @nodes.grep(Prism::CallNode).each do |n|
        next if heredocs_in?(n)

        n.receiver.nil? && NAMES.include?(n.name) ? raising(n) : parts(n)
      end
    end

    def raising(n)
      as = n.arguments&.arguments || []
      return keywords(n, as[0]) if as.size == 1 && as[0].is_a?(Prism::KeywordHashNode) && n.block.nil?
      return if n.block && !(n.block.is_a?(Prism::BlockArgumentNode) && (n.block.expression.nil? || own_block?(n.block)))
      return spread(n, as[0]) if as.size == 1 && as[0].is_a?(Prism::SplatNode) && @hash_methods

      @edits[n] = -> { "raise(#{as.map { text(_1) }.join(", ".b)})" } if n.block
    end

    # 引数のないもの（いまの例外を起こし直す）、例外のオブジェクトにメッセージを付けるもの、3つ目（バックトレース）のあるものは、対象外で止める
    def spread(n, a)
      xs, k, m = temp, temp, temp
      @edits[n] = lambda do
        "(#{xs} = [#{a.expression ? inner(a) : "*"}]; #{k} = #{xs}[0]; #{m} = #{xs}[1]; #{xs}.size == 1 ? raise(#{k}) : #{xs}.size == 2 && #{k}.is_a?(Class) && #{k} <= Exception ? raise(#{k}.new(#{m})) : " \
          "#{PREFIX}out_of_model(\"raise with a list of values that is not one value, or an exception class and a message\"))"
      end
    end

    def keywords(n, kh)
      es = kh.elements.reject { |e| e.is_a?(Prism::AssocSplatNode) && (e.value.is_a?(Prism::NilNode) || e.value.is_a?(Prism::HashNode) && e.value.elements.empty?) }
      return @edits[n] = -> { "raise()" } if es.empty?

      if es.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) }
        stop = es.all? { |e| e.key.unescaped == "cause" } ? ONLY_CAUSE : NOT_ERROR
        return @edits[n] = -> { "(#{[*es.map { |e| "(#{value_text(e)})" }, stop].join("; ")})" }
      end
      return if !@hash_methods || kh.elements.any? { |e| e.is_a?(Prism::AssocSplatNode) && e.value.nil? }

      h = temp
      @edits[n] = -> { "(#{h} = {#{inner(kh)}}; #{h}.empty? ? raise() : #{h}.size == 1 && #{h}.key?(:cause) ? #{ONLY_CAUSE} : #{NOT_ERROR})" }
    end

    # 作ったばかりの例外の、渡した値を読むもの
    def parts(n)
      at = { name: 1, args: 2, private_call?: 3 }[n.name] or return
      r = n.receiver
      return unless r.is_a?(Prism::CallNode) && r.name == :new && r.receiver.is_a?(Prism::ConstantReadNode) && r.block.nil? && n.arguments.nil? && n.block.nil?

      as = r.arguments&.arguments || []
      return unless as.size.between?(2, r.receiver.name == :NoMethodError ? 4 : r.receiver.name == :NameError && at == 1 ? 2 : 0) && as.all? { |a| constant?(a) }

      v = as[at]
      @edits[n] = at == 3 ? -> { (!v.nil? && !v.is_a?(Prism::FalseNode) && !v.is_a?(Prism::NilNode)).to_s } : -> { v ? text(v) : "nil" }
    end
  end
end
