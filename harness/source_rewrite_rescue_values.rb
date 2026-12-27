# frozen_string_literal: true

require_relative "source_rewrite_missing_constants"

module SourceRewrite
  # rescue に書いた、例外クラスの名前でない式（docs/decisions/2026-12-27-core-inheritance.md）。
  #
  #   rescue A => e       rescue A => e
  #     f                   f
  #   rescue k => e       rescue Exception => t; if __sr_rescued(k, t); e = t
  #     g                   g
  #   rescue B            elsif __sr_rescued(B, t)
  #     h                   h
  #   end                 ; else; raise(t); end; end
  #
  # 式は、先に書いた節がどれも合わなかったときに、書いた順に1度ずつ動く。どこにも定義のない定数は、読んだときに NameError を起こす
  # （MissingConstantPass）。どの節も合わなければ、同じ例外をそのまま起こす。
  class RescueValuePass < MissingConstantPass
    include Prelude

    private

    def plan
      clauses = @nodes.grep(Prism::RescueNode)
      @dead = {}.compare_by_identity
      @defined = definitions unless clauses.empty?
      return if clauses.empty? || clauses.none? { |r| r.exceptions.any? { value?(_1) } }
      raise GiveUp if helpers_redefined? || @nodes.grep(Prism::DefNode).any? { |d| %i[=== raise class].include?(d.name) }

      firsts = clauses.reject { |r| @parent[r].is_a?(Prism::RescueNode) }
      firsts.each do |r|
        r = r.subsequent until r.nil? || r.exceptions.any? { value?(_1) }
        chain(r) if r
      end
      return if @edits.empty?

      prepend_definitions { "def #{PREFIX}rescued(k, e); raise(TypeError, \"class or module required for rescue clause\") unless %w[Class Module].include?(k.class.to_s); k === e; end;" }
    end

    # 例外クラスの名前でないか
    def value?(x)
      case x
      when Prism::SplatNode then true
      when Prism::ConstantReadNode, Prism::ConstantPathNode
        return false if code.match?(LOADS)

        !lacking(x).nil? || x.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ConstantWriteNode).any? { |w| w.name == x.name && start(w) > start(x) }
      else true
      end
    end

    # 節 r から後ろを、1つの `rescue Exception` にまとめる
    def chain(r)
      rs = []
      n = r
      (rs << n; n = n.subsequent) while n
      raise GiveUp if rs.any? { |c| c.reference && !c.reference.is_a?(Prism::LocalVariableTargetNode) || (c.exceptions + [c.reference]).compact.any? { |x| heredocs_in?(x) || !joinable?(x) } }

      t = temp
      heads = rs.map { |c| [c.keyword_loc.start_offset, [c.then_keyword_loc, c.reference&.location, c.exceptions.last&.location, c.keyword_loc].compact.map(&:end_offset).max] }
      ends = heads.drop(1).map(&:first) << r.location.end_offset
      @edits[r] = lambda do
        out = "rescue Exception => #{t}; ".b
        rs.each_with_index do |c, i|
          head = @src.byteslice(heads[i][0]...heads[i][1])
          out << "#{"els" if i.positive?}if #{asked(c, t)};#{" #{c.reference.name} = #{t};" if c.reference}#{"\n" * head.count("\n")}".b
          out << render(heads[i][1], ends[i], [c.statements].compact)
        end
        out << "; else; raise(#{t}); end".b
      end
    end

    def asked(c, t)
      return "#{PREFIX}rescued(StandardError, #{t})" if c.exceptions.empty?

      c.exceptions.map { |x| x.is_a?(Prism::SplatNode) ? "[#{one(x)}].any? { |k| #{PREFIX}rescued(k, #{t}) }" : "#{PREFIX}rescued(#{one(x)}, #{t})" }.join(" || ")
    end

    # 節の見出しの改行は、数だけを残す
    def one(x)
      raise GiveUp unless joinable?(x)

      text(x).delete("\n")
    end

    # 改行を消しても同じ式か。文字列の中・文の区切り・コメントの終わりの改行は、消すと違う式になる
    def joinable?(x)
      return true unless x.slice.include?("\n")

      !x.slice.include?("#") && [x, *descendants(x)].none? { |n| n.is_a?(Prism::StatementsNode) || n.class.name.match?(/String|Symbol|RegularExpression/) && n.slice.match?(/\s/) || n.is_a?(Prism::ArrayNode) && n.opening&.start_with?("%") }
    end
  end
end
