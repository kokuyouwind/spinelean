# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # 正規表現まわりの、同じ値を返す別の書き方があるもの（docs/decisions/2026-12-25-regexp-forms.md）
  #
  #   $+                          ($~ && $~.captures.compact.last)
  #   $~ = v                      $~ = (t = (v); t.nil? || MatchData === t ? t : raise(TypeError, …))
  #   Regexp.last_match(k)        (t = (k); $~ && $~[t])
  #   Regexp.try_convert(x)       (t = (x); Regexp === t ? t : nil)
  #   /#{x}/o                     ($__sr_once_1 ||= /#{x}/)
  #   x.is_a?(Regexp)             (Regexp === (x))
  class RegexpFormPass < Pass
    VALUES = %i[Regexp MatchData].freeze

    private

    def plan
      return unless code.match?(/\$[+~]|\bRegexp|\bMatchData\b|\/[a-z]*o/n)
      return if code.include?("to_regexp") || reopened?

      @nodes.of(Prism::EmbeddedVariableNode, Prism::BackReferenceReadNode, Prism::GlobalVariableWriteNode, Prism::InterpolatedRegularExpressionNode, Prism::CallNode).each do |n|
        case n
        when Prism::EmbeddedVariableNode then @edits[n] = -> { "\#{#{LAST_GROUP}}" } if last_group?(n.variable)
        when Prism::BackReferenceReadNode then @edits[n] ||= -> { LAST_GROUP } if last_group?(n) && !@parent[n].is_a?(Prism::EmbeddedVariableNode)
        when Prism::GlobalVariableWriteNode then match_write(n) if n.name == :$~
        when Prism::InterpolatedRegularExpressionNode then once(n) if n.once?
        when Prism::CallNode then call(n)
        end
      end
    end

    LAST_GROUP = "($~ && $~.captures.compact.last)"

    def last_group?(n) = n.is_a?(Prism::BackReferenceReadNode) && n.name == :$+

    # Regexp・MatchData を開き直すか、ここで使うメソッドを組み込みのクラスに定義し直すファイル
    def reopened?
      @nodes.of(Prism::ClassNode, Prism::DefNode).any? do |n|
        (n.is_a?(Prism::ClassNode) && VALUES.include?(n.name)) ||
          (n.is_a?(Prism::DefNode) && %i[captures compact last is_a? kind_of?].include?(n.name) && ((c = owner_class(n)).nil? || CORE_NAMES.include?(c.name)))
      end
    end

    def match_write(n)
      return if n.value.is_a?(Prism::NilNode) || heredocs_in?(n)

      t = temp
      @edits[n] = -> { "$~ = (#{t} = (#{text(n.value)}); #{t}.nil? || MatchData === #{t} ? #{t} : raise(TypeError, \"wrong argument type \#{#{t}.class} (expected MatchData)\"))" }
    end

    # 書いた場所ごとに、初めの1回だけ作る
    def once(n)
      return if heredocs_in?(n)

      name = "$#{temp}_once"
      close = n.closing_loc
      @edits[n] = -> { "(#{name} ||= #{render(n.location.start_offset, close.start_offset, n.parts)}#{close.slice.delete("o")})" }
    end

    def call(n)
      as = n.arguments&.arguments || []
      return if n.block || n.safe_navigation? || n.receiver.nil? || as.size != 1 || heredocs_in?(n)

      a = as[0]
      if n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Regexp
        return if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode)

        case n.name
        when :last_match then last_match(n, a)
        when :try_convert
          t = temp
          @edits[n] = -> { "(#{t} = (#{text(a)}); Regexp === #{t} ? #{t} : nil)" }
        end
      elsif %i[is_a? kind_of? instance_of?].include?(n.name) && a.is_a?(Prism::ConstantReadNode) && VALUES.include?(a.name) && !method_names.include?(n.name) && !undone?([n.name])
        @edits[n] = -> { "(#{a.name} === (#{text(n.receiver)}))" }
      end
    end

    # 数と名前のリテラルは RegexpPass が読む。Range を渡すと、`$~[r]` と違って TypeError
    def last_match(n, a)
      return if (a.is_a?(Prism::IntegerNode) && a.value >= 0) || a.is_a?(Prism::RangeNode)

      t = temp
      @edits[n] = -> { "(#{t} = (#{text(a)}); $~ && (#{t}.is_a?(Range) ? raise(TypeError, \"no implicit conversion of Range into Integer\") : $~[#{t}]))" }
    end
  end
end
