# frozen_string_literal: true

module SourceRewrite
  # 値の表示とクラスの名前を、後の段がそのまま置き換えられる形にする（docs/decisions/2026-12-25-constant-blocks.md）。
  #
  #   puts k, k.up          (t = k; u = k.up; puts(t, u))        （後の引数が、前の引数の表示を変えうるとき）
  #   xs.map(&:class)       xs.map { |x| x.class }
  #
  # `puts a, b` は、引数を全部評価してから文字列にする。後の段は引数を1つずつ文字列に置き換えるので、ここで先に変数へ入れる。
  # 書き換えが足したクラスの名前は、後の段が `x.class` と書いたところで戻す。
  # 後の段がどの引数も置き換えなかったものは、最後に ShownBackPass が元の1行に戻す。
  class ShownFormPass < Pass
    SHOWN = "#{PREFIX}shown_"
    # ブロックに値を1つずつ渡すもの
    ONE_BY_ONE = %i[map collect group_by each sort_by min_by max_by uniq filter_map flat_map to_h sum count tally_by partition all? any? none? select filter reject find then yield_self].freeze
    PAIRS = /with_index|with_object|each_pair|\Achunk_while\z|\Aslice_when\z|\Aeach_entry\z|\A(?:to_enum|enum_for|each_cons|each_slice)\z/
    NAMES = %i[puts print p pp printf format sprintf].freeze
    # 受け手や、どこかの値を変える組み込みのメソッド。ほかに、`!` と `=` で終わるもの
    CHANGES = %i[<< push append unshift prepend insert pop shift delete delete_at delete_if keep_if reject! concat replace clear fill store update rehash compare_by_identity
                 next rewind gets read readline getc call yield resume extend instance_variable_set instance_eval instance_exec class_eval module_eval class_exec
                 define_singleton_method define_method remove_method undef_method alias_method send __send__ public_send eval localtime gmtime utc force_encoding setbyte
                 add subtract merge add? delete? synchronize seek include remove_instance_variable].freeze
    # ローカル変数に入れ直しても、前に評価した値は変わらない
    WRITES = /(?:InstanceVariable|ClassVariable|GlobalVariable|Constant|Index|Call|ConstantPath)\w*(?:Write|Target)|Yield|Super/
    # 新しい値か、変わらない値を返すもの
    FRESH = %i[class name superclass size length count == != is_a? kind_of? instance_of? respond_to? nil? empty? include? to_i to_f to_s inspect hash object_id + - * / %].freeze
    LITERALS = [Prism::IntegerNode, Prism::FloatNode, Prism::StringNode, Prism::SymbolNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::InterpolatedStringNode].freeze

    private

    def plan
      @nodes.grep(Prism::CallNode).each do |n|
        if NAMES.include?(n.name) then order(n)
        elsif ONE_BY_ONE.include?(n.name) then class_block(n)
        end
      end
    end

    # `xs.map(&:class)`
    def class_block(n)
      b = n.block
      return unless b.is_a?(Prism::BlockArgumentNode) && b.expression.is_a?(Prism::SymbolNode) && b.expression.unescaped == "class" && n.receiver && n.arguments.nil?
      return if defs.key?(n.name) || (n.receiver.is_a?(Prism::CallNode) && n.receiver.name.match?(PAIRS)) || heredocs_in?(n)

      v = temp
      @edits[n] = -> { "#{text(n.receiver)}#{n.call_operator}#{n.name} { |#{v}| #{v}.class }" }
    end

    def order(n)
      as = n.arguments&.arguments || []
      return if as.size < 2 || n.block || n.safe_navigation? || as.none? { |a| changes?(a) } || defs.key?(n.name)
      return unless n.receiver.nil? || n.receiver.is_a?(Prism::GlobalVariableReadNode) || n.receiver.is_a?(Prism::ConstantReadNode)
      return if as.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } } || heredocs_in?(n)
      return if as.each_index.none? { |i| changes?(as[i]) && as[0...i].any? { |a| !fixed?(a) } }
      # クラスの本体の変数は読めない
      return if [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode].any? { |k| enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).is_a?(k) }

      @edits[n] = lambda do
        ts = as.map { |a| a if LITERALS.include?(a.class) && !a.is_a?(Prism::InterpolatedStringNode) }.map { |a| a ? nil : "#{SHOWN}#{@shown = @shown.to_i + 1}" }
        "(#{ts.zip(as).filter_map { |t, a| "#{t} = (#{text(a)})" if t }.join("; ")}; #{"#{text(n.receiver)}." if n.receiver}#{n.name}(#{ts.zip(as).map { |t, a| t || text(a) }.join(", ")}))"
      end
    end

    def defs = @defs ||= @nodes.grep(Prism::DefNode).group_by(&:name)

    def fixed?(a)
      return true if LITERALS.include?(a.class)
      return a.receiver && FRESH.include?(a.name) && !defs.key?(a.name) if a.is_a?(Prism::CallNode)

      a.is_a?(Prism::ConstantReadNode) && @nodes.none? { |x| x.respond_to?(:name) && x.name == a.name && x.class.name.match?(/Constant\w*(?:Write|Target)/) }
    end

    def changes?(n) = [n, *descendants(n)].any? { |x| change?(x, louds) }

    # x が、値を変えうるか。louds は、値を変えうるこのファイルのメソッドの名前
    def change?(x, louds)
      return true if x.class.name.match?(WRITES)
      return x.expression.is_a?(Prism::SymbolNode) && named_change?(x.expression.unescaped.to_sym, louds) if x.is_a?(Prism::BlockArgumentNode)

      x.is_a?(Prism::CallNode) && named_change?(x.name, louds)
    end

    def named_change?(name, louds)
      return louds.include?(name == :new ? :initialize : name) if defs.key?(name == :new ? :initialize : name)

      CHANGES.include?(name) || name.match?(/\w[!=]\z/) || (name == :[] && hash_blocks?) || (defs.key?(:method_missing) && !Object.method_defined?(name))
    end

    # 既定のブロックを持つ Hash があるか。`h[k]` が h を書き換えうる
    def hash_blocks? = @hash_blocks.nil? ? @hash_blocks = code.match?(/\bHash\.new\b|\bdefault_proc\s*=/n) : @hash_blocks

    # 何かを変えうるメソッドの名前。呼び合うものがあるので、増えなくなるまでくり返す
    def louds
      return @louds if @louds

      found = []
      loop do
        more = defs.keys.reject { |name| found.include?(name) || defs[name].none? { |d| changed_in?(d, name, found) } }
        return @louds = found if more.empty?

        found += more
      end
    end

    # initialize が自分の `@x` に入れるのは、新しいオブジェクトを変えるだけ
    def changed_in?(d, name, found)
      descendants(d).any? { |x| !(name == :initialize && x.is_a?(Prism::InstanceVariableWriteNode)) && change?(x, found) }
    end
  end

  # `(t = a; u = b; puts(t, u))` のまま残ったものを `puts(a, b)` に戻す。引数は、どちらでも同じ順に評価する
  class ShownBackPass < Pass
    private

    def plan
      return unless @src.include?(ShownFormPass::SHOWN)

      @nodes.grep(Prism::ParenthesesNode).each do |n|
        *writes, call = n.body.is_a?(Prism::StatementsNode) ? n.body.body : []
        next unless writes.any? && writes.all? { |w| w.is_a?(Prism::LocalVariableWriteNode) && w.name.start_with?(ShownFormPass::SHOWN) } && call.is_a?(Prism::CallNode)

        as = call.arguments&.arguments || []
        next unless as.grep(Prism::LocalVariableReadNode).map(&:name) == writes.map(&:name) && as.all? { |a| a.is_a?(Prism::LocalVariableReadNode) || ShownFormPass::LITERALS.include?(a.class) }

        values = writes.to_h { |w| [w.name, w.value] }
        @edits[n] = lambda do
          shown = as.map { |a| a.is_a?(Prism::LocalVariableReadNode) ? bare(values[a.name]) : text(a) }
          "#{"#{text(call.receiver)}." if call.receiver}#{call.name}(#{shown.join(", ")})"
        end
      end
    end

    # 前の段が付けた `( … )` を外す。中が1つの式のときだけ
    PLAIN = [Prism::CallNode, Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::ConstantReadNode, Prism::ArrayNode, Prism::SelfNode, Prism::InterpolatedStringNode].freeze

    def bare(x)
      return text(x) unless x.is_a?(Prism::ParenthesesNode) && x.body.is_a?(Prism::StatementsNode) && x.body.body.size == 1 && PLAIN.include?(x.body.body[0].class)

      text(x.body.body[0])
    end
  end
end
