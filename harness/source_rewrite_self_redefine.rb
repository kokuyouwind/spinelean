# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # 自分と同じ名前を `define_singleton_method` で定義し直して、答えを覚えておくクラスの関数
  # （docs/decisions/2026-12-25-self-redefine.md）。
  #
  #   def self.table                                def self.table; k = self; （下のとおり、上のクラスへたどって探す）
  #     map = {}                                      map = {}
  #     define_singleton_method(:table) { map }       ($__sr_again_0[self] = proc { map }; :table)
  #     map                                           map
  #   end                                           end
  #
  # 定義し直した関数は、そのクラスと下のクラスから呼べる。そこで、自分から上のクラスへたどり、はじめに見つけたブロックを呼ぶ。
  # `define_singleton_method` のブロックの self は呼ばれたクラスなので、self を使うブロックは書き換えない。
  class SelfRedefinePass < Pass
    include Prelude

    # 定義し直したことが見えるもの、名前で呼ぶもの
    SEEN = /\b(?:singleton_methods?|singleton_class|methods|public_methods|private_methods|method|public_method|send|__send__|public_send|eval|class_eval|module_eval|instance_eval|class_exec|module_exec|instance_exec|binding|undef|alias|remove_method|undef_method|method_missing|singleton_method_added|method_added|refine|prepend|dup|clone|allocate|ObjectSpace|Ractor|Thread|Fiber|inherited|superclass|compare_by_identity|__method__|caller|TracePoint)(?!\w)|class\s*<</n
    # ブロックの中で、self を使うか、メソッドの外へ出るもの
    SELFISH = [Prism::SelfNode, Prism::ReturnNode, Prism::YieldNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::RedoNode, Prism::BreakNode].freeze
    KEY_METHODS = %i[hash eql? == equal? superclass define_singleton_method proc extend].freeze

    private

    def plan
      return unless @src.include?("define_singleton_method") && !code.match?(SEEN)
      return if @nodes.grep(Prism::DefNode).any? { |n| KEY_METHODS.include?(n.name) }

      found = @nodes.grep(Prism::DefNode).filter_map { |d| d.is_a?(Prism::DefNode) && (m = again(d)) && [d, m] }
      return if found.empty?

      found.each_with_index do |(d, m), i|
        box = "$#{PREFIX}again_#{i}"
        k = "#{PREFIX}again_k"
        stop = d.receiver ? "break if #{k} == #{enclosing(d, Prism::ClassNode).constant_path.slice}; " : ""
        first = d.body.body.first
        walk = "#{k} = self; while #{k}; return #{box}[#{k}].call if #{box}.key?(#{k}); #{stop}#{k} = #{k}.superclass; end; "
        @edits[m] = -> { "(#{box}[self] = proc #{render(m.block.location.start_offset, m.block.location.end_offset, [m.block])}; :#{d.name})" }
        was = @edits[first]
        @edits[first] = -> { walk.b + (was ? instance_exec(&was) : inner(first)) }
      end
      prepend_definitions { found.each_index.map { "$#{PREFIX}again_#{_1} = {};" }.join(" ") }
    end

    # d の本体に直接書いた、自分を定義し直す呼び出し
    def again(d)
      return nil unless d.parameters.nil? && d.body.is_a?(Prism::StatementsNode) && d.name.match?(/\A[a-z_]\w*[?!]?\z/) && place?(d)

      ms = d.body.body.select { |s| s.is_a?(Prism::CallNode) && s.name == :define_singleton_method }
      return nil unless ms.size == 1 && !ms[0].equal?(d.body.body.first)

      m = ms[0]
      as = m.arguments&.arguments || []
      return nil unless (m.receiver.nil? || m.receiver.is_a?(Prism::SelfNode)) && m.block.is_a?(Prism::BlockNode) && m.block.parameters.nil?
      return nil unless as.size == 1 && (as[0].is_a?(Prism::SymbolNode) || as[0].is_a?(Prism::StringNode)) && as[0].unescaped == d.name.to_s
      return nil if mentions(d.name) != 2 || selfish?(m.block) || descendants(d.body).any? { |n| n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) || n.is_a?(Prism::YieldNode) }

      m
    end

    # 名前を付けている所の数。def と define_singleton_method の2つだけなら、ほかの所で定義していない
    def mentions(name)
      @nodes.of(Prism::DefNode, Prism::SymbolNode, Prism::StringNode).count do |n|
        (n.is_a?(Prism::DefNode) && n.name == name) || ((n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped.delete_suffix("=") == name.to_s)
      end
    end

    # 受け手のない呼び出しも self を使う
    def selfish?(block)
      descendants(block).any? do |n|
        SELFISH.any? { |k| n.is_a?(k) } || n.class.name.match?(/InstanceVariable|ClassVariable/) || (n.is_a?(Prism::CallNode) && n.receiver.nil?)
      end
    end

    # ファイルの先頭から、クラスとモジュールの本体だけをたどって着く所か
    def once?(n)
      n = @parent[n] while [Prism::DefNode, Prism::StatementsNode, Prism::ClassNode, Prism::ModuleNode].any? { |k| n.is_a?(k) }
      n.is_a?(Prism::ProgramNode)
    end

    # クラスの本体に直接書いた `def self.f` か、1つのクラスだけが extend するモジュールの `def f`。
    # くり返しの中のクラスの `def` は、動くたびに元のメソッドに戻す
    def place?(d)
      home = @parent[@parent[d]]
      return false unless once?(d)
      return home.is_a?(Prism::ClassNode) && home.constant_path.is_a?(Prism::ConstantReadNode) if d.receiver.is_a?(Prism::SelfNode)
      return false unless d.receiver.nil? && home.is_a?(Prism::ModuleNode) && home.constant_path.is_a?(Prism::ConstantReadNode)

      uses = @nodes.grep(Prism::ConstantReadNode).select { |n| n.name == home.constant_path.name && !n.equal?(home.constant_path) }
      uses.size == 1 && (c = @parent[@parent[uses[0]]]).is_a?(Prism::CallNode) && c.name == :extend && c.receiver.nil? && @parent[@parent[c]].is_a?(Prism::ClassNode)
    end
  end
end
