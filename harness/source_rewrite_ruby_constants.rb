# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # `RUBY_ENGINE`・`RUBY_VERSION` など、動かす処理系を知らせる定数（docs/decisions/2026-12-27-core-calls.md）。値は処理系ごとに違うので、
  # 外から渡す文字列の配列 `__sr_ruby`（harness/ast.rb が定数 `$%ruby` に読む。並びは ProgramInput::RUBY）から、最初の文の前で作る
  class RubyConstantPass < Pass
    include Prelude

    NAMES = %i[RUBY_ENGINE RUBY_VERSION RUBY_PLATFORM RUBY_DESCRIPTION RUBY_ENGINE_VERSION RUBY_PATCHLEVEL RUBY_RELEASE_DATE RUBY_COPYRIGHT RUBY_REVISION].freeze
    # CRuby の値は US-ASCII、Spinel の値は UTF-8 なので、エンコーディングが見えるもの
    ENCODED = /encod|\bEncoding\b|\bMarshal\b|\bpack\b|\bset_trace_func\b/n

    # 自分を別のプロセスで動かしうるもの。子のプロセスの処理系は、ここからはわからない
    CHILD = %i[spawn popen popen2 popen2e popen3 capture2 capture2e capture3 system exec fork].freeze

    private

    def plan
      return unless @src.include?("RUBY_")

      reads = @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| NAMES.include?(n.name) }
      names = NAMES & (reads.map(&:name) + named)
      return if names.empty? || code.match?(ENCODED) || runs_child? || assigned?(names)

      written = @nodes.of(Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode).map(&:name)
      # クラスやモジュールの中に同じ名前の定数があれば、参照はそのままにする
      reads.reject { written.include?(_1.name) }.each { |n| read(n) }
      # 凍結や同一性を調べるファイルでは、ヒープに作った String にする
      copy = code.match?(/\bfrozen\?|\bFrozenError\b|\bequal\?|\bobject_id\b/n)
      prepend_definitions do
        names.map { |n|
          value = "(#{PREFIX}ruby[#{NAMES.index(n)}] || #{PREFIX}out_of_model(\"#{n} without the name of the Ruby\"))"
          "#{n} = #{n == :RUBY_PATCHLEVEL ? "#{value}.to_i" : copy ? "(+\"\#{#{value}}\").freeze" : "#{value}.freeze"};"
        }.join(" ")
      end
    end

    # `::RUBY_VERSION`・`Object::RUBY_VERSION` は、ただの名前にする。`defined?` の中なら、答えにする
    def read(n)
      return if n.is_a?(Prism::ConstantPathNode) && !(n.parent.nil? || n.parent.slice.match?(/\A(?:::)?Object\z/))

      up = @parent[n]
      up = @parent[up] while up.is_a?(Prism::ParenthesesNode) || up.is_a?(Prism::StatementsNode)
      if up.is_a?(Prism::DefinedNode) then @edits[up] = -> { '"constant"' }
      elsif n.is_a?(Prism::ConstantPathNode) then @edits[n] = -> { n.name.to_s }
      end
    end

    # `Object.const_get(:RUBY_VERSION)` のように、文字列か Symbol に書いた名前
    def named = @nodes.of(Prism::SymbolNode, Prism::StringNode).filter_map { |n| NAMES.find { _1.to_s == n.unescaped } }

    # 子のプロセスを動かす呼び出し。`send(:system, …)` のように、名前を Symbol で書いたものも数える
    def runs_child?
      @nodes.of(Prism::XStringNode, Prism::InterpolatedXStringNode).any? ||
        @nodes.grep(Prism::CallNode).any? { |n| CHILD.include?(n.name) } ||
        @nodes.grep(Prism::SymbolNode).any? { |n| CHILD.any? { _1.to_s == n.unescaped } }
    end

    # トップレベルで代入し直しているか。クラスやモジュールの中の同じ名前の定数は、別のもの
    def assigned?(names)
      @nodes.any? do |n|
        case n
        when Prism::ConstantWriteNode, Prism::ConstantTargetNode, Prism::ConstantOrWriteNode, Prism::ConstantAndWriteNode, Prism::ConstantOperatorWriteNode
          names.include?(n.name) && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil?
        when Prism::ConstantPathWriteNode, Prism::ConstantPathOrWriteNode, Prism::ConstantPathAndWriteNode, Prism::ConstantPathOperatorWriteNode then names.include?(n.target.name)
        when Prism::ConstantPathTargetNode then names.include?(n.name)
        when Prism::CallNode then %i[remove_const const_set].include?(n.name)
        end
      end
    end
  end
end
