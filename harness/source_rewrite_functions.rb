# frozen_string_literal: true

module SourceRewrite
  # harness/library_sources/ に spinelean の Ruby で書いた関数のうち、使うものだけをファイルの先頭に置く手続き。
  # include するクラスは、関数を書いたファイルを定数 SOURCE に持つ
  module LibraryFunctions
    include Prelude

    # どの値にも呼ぶメソッド。どこで定義し直しても、足した定義の動きが変わりうる
    EVERYWHERE = %i[is_a? nil? raise class].freeze
    # ファイルとソケットの代わりのクラス（FilePass）
    FILES = %i[IO File Dir BasicSocket Socket].freeze

    # source の定義の名前 => [1行にした定義, その中で呼ぶメソッドの名前]
    def self.read(source)
      (@read ||= {})[source] ||= Prism.parse(File.read(source, encoding: "UTF-8")).value.statements.body.to_h do |d|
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

    def library = LibraryFunctions.read(self.class::SOURCE)

    # names と、そこから呼ぶ定義
    def closure(names)
      seen = []
      queue = names.dup
      while (k = queue.shift)
        next if seen.include?(k)

        seen << k
        queue.concat(library[k][1] & library.keys)
      end
      seen
    end

    # 定義 used の中で呼ぶ組み込みのメソッドを、このファイルが定義し直しているか
    def library_redefined?(used)
      names = used.flat_map { |k| library[k][1] }
      @nodes.any? do |n|
        next n.superclass.respond_to?(:name) && n.superclass.name == :BasicObject if n.is_a?(Prism::ClassNode)
        next false unless n.is_a?(Prism::DefNode)

        EVERYWHERE.include?(n.name) || (names.include?(n.name) && core?(owner_class(n)))
      end
    end

    def prepend_library(used) = prepend_definitions { used.map { |k| "#{library[k][0]};" }.join(" ") }

    # 定義が触る値になりうる組み込みのクラスか。FILES の値は、この定義の中に出てこない
    def core?(c) = !c.nil? && !FILES.include?(c.name) && (CORE_NAMES.include?(c.name) || (c.superclass.respond_to?(:name) && CORE_NAMES.include?(c.superclass.name)))
  end
end
