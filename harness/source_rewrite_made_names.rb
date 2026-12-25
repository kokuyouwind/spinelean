# frozen_string_literal: true

require "prism"

module SourceRewrite
  # 文面の文字列をつないだり逆さにしたりして作る名前（docs/decisions/2026-12-25-block-passing.md）。
  #
  #   m = ("max" + by).to_sym        by = "_by" が文面にあれば、max_by を候補に足す
  #
  # 候補は、名前が決まらない呼び出しの枝を増やすだけで、実行時の名前と比べてから使う。外れても結果は変わらず、足りなければ対象外で止まる。
  module MadeNames
    MAKERS = %i[to_sym intern send __send__ public_send method instance_method].freeze
    JOINERS = %i[+ << concat join reverse format % sub gsub delete_suffix delete_prefix chomp].freeze
    MAX = 12

    module_function

    # nodes: 文面の全部のノード。known: 組み込みのクラスとこのファイルが持つメソッドの名前
    def of(nodes, known)
      calls = nodes.grep(Prism::CallNode).map(&:name)
      return [] unless calls.intersect?(MAKERS) || nodes.any?(Prism::InterpolatedSymbolNode)

      pieces = nodes.grep(Prism::StringNode).map(&:unescaped).select { |s| s.valid_encoding? && s.match?(/\A\w{2,}[?!=]?\z/) }.uniq
      joined = calls.intersect?(JOINERS) || nodes.any?(Prism::InterpolatedStringNode) || nodes.any?(Prism::InterpolatedSymbolNode)
      names = joined ? known.select { |k| (!pieces.include?(k) && made?(k, pieces)) || (calls.include?(:reverse) && pieces.include?(k.reverse)) } : []
      names.size > MAX ? [] : names
    end

    # k が、pieces を2つ以上つないだものか
    def made?(k, pieces)
      # reached[i]: k の始めの i 文字が、pieces をつないだものになる
      reached = [true] + [false] * k.size
      k.size.times { |i| pieces.each { |s| reached[i + s.size] = true if k[i, s.size] == s && s != k } if reached[i] }
      reached[k.size]
    end
  end
end
