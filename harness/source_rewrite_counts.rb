# frozen_string_literal: true

require_relative "source_rewrite_builtin_keywords"

module SourceRewrite
  # 引数の数が合わない、組み込みのメソッドの呼び出し（docs/decisions/2026-12-25-keyword-calls.md）。意味論は対象外で止まるので、
  # CRuby と同じ ArgumentError を起こす。受け手のクラスは文面から決まらないので、動かすときに見る。
  #
  #   xs.size(1)     (__sr_miscounted("wrong number of arguments (given 1, expected 0)") if __sr_known(xs, ["Array", "Hash", …]); xs.size(1))
  #
  # 書き換えなくても読めるファイルにも使う（fill）。
  class CountPass < Pass
    include Prelude
    include OwnNames

    # 数が合わないかを、CRuby で実際に呼んで確かめる値
    PROBES = { Array: [], Hash: {}, String: "", Symbol: :a, Integer: 0, Float: 0.5, Rational: 1r, Range: (1..2), NilClass: nil, TrueClass: true, FalseClass: false, Proc: proc {},
               MatchData: "a".match(/a/), Complex: 1i, StandardError: StandardError.new, Enumerator: [].each, Set: Set[] }.freeze
    # 同じクラスでも値で数え方が変わるメソッドがあるので、例外の文がどれも同じになるときだけ、そのクラスを数える
    # （空の整数の Range の `last` は引数を見ずに [] を返し、端が String だと文が変わる）
    ALSO = { Array: [[1, nil]], Hash: [{ a: 1 }], String: ["ab"], Integer: [-1, 2**70], Float: [-0.0, Float::INFINITY], Rational: [-2r], Range: [(1...1), (1.0..2.5), ("a".."b")] }.freeze
    # 呼ぶと、書き換えている間に出力や警告を出すもの
    PRINTING = %i[display ruby2_keywords].freeze
    # ast.rb が、引数の数が合うものだけを読むメソッド
    UNREAD = %i[nil? itself hash frozen? is_a? kind_of? instance_of? respond_to?].freeze
    # 関数の中で呼ぶメソッド
    CALLED = %i[index class to_s nil? ! raise].freeze

    # 引数を size 個渡した name が「引数の数が違う」例外になるクラスを、メッセージごとに分けたもの。
    # `&b` があるときは、b が nil でもそうでなくても同じ例外になるものだけ
    def self.miscounted(name, size, block)
      without = probed(name, size, nil)
      return without if !block || without.empty?

      with = probed(name, size, proc { raise StopIteration })
      without.to_h { |message, ks| [message, ks & (with[message] || [])] }.reject { |_, ks| ks.empty? }
    end

    def self.probed(name, size, block)
      return {} if PRINTING.include?(name)

      (@probed ||= {})[[name, size, !block.nil?]] ||= PROBES.select { |_, v| v.public_methods.include?(name) }.keys.group_by do |k|
        messages = [PROBES[k], *ALSO[k]].map { |v| miscount(v, name, size, block) }.uniq
        messages[0] if messages.size == 1
      end.except(nil)
    end

    # v の name を、引数を size 個渡して呼んだときの、引数の数の例外の文（ほかの結果なら nil）
    def self.miscount(v, name, size, block)
      v.dup.public_send(name, *Array.new(size) { {} }, &block)
      nil
    rescue ArgumentError => e
      e.message[/\Awrong number of arguments \(given #{size}, expected \d+(?:\.\.\d+|\+)?\)\z/]
    rescue StandardError, NotImplementedError
      nil
    end

    # `Hash.new(1, 2)`・`Math.exp` のように、クラスやモジュールの名前に呼ぶもの。継承したクラスの new も、前の段がこの形にする
    MADE = %i[Array Hash String Set StringIO].to_h { [_1, %i[new]] }.merge(Math: Math.singleton_methods(false)).freeze

    # k（MADE の名前）の name を、引数を size 個渡して呼んだときの、引数の数の例外の文
    def self.maker_message(k, name, size)
      return unless MADE[k]&.include?(name)

      ((@makers ||= {})[[k, name, size]] ||= [miscount(Object.const_get(k), name, size, nil)])[0]
    end

    # `&` で渡すと TypeError になる値のクラス
    NOT_PROCS = '["Integer", "Float", "String", "Array", "Range", "TrueClass", "FalseClass"]'

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).filter_map do |n|
        next unless n.is_a?(Prism::CallNode) && counted?(n)

        groups = CountPass.miscounted(n.name, n.arguments&.arguments.to_a.size, !n.block.nil?)
        [n, groups] if groups.any? && (never?(n) || rescued?(n) || n.name == :last)
      end
      made = @nodes.grep(Prism::CallNode).filter_map { |n| (m = maker_message(n)) && [n, m] }
      return if (calls.empty? && made.empty?) || helpers_redefined? || code.match?(/\b(?:prepend|refine|BasicObject|method_missing)\b/n)

      own = own_names
      return if own[:class] || opened?

      closed = closed_names
      calls.reject! { |n, _| own[n.name] || closed[n.name] }
      made.reject! { |n, _| own[n.name] }
      made = [] if own[:initialize] && @nodes.grep(Prism::DefNode).any? { |d| d.name == :initialize && MADE.key?(owner_class(d)&.name) }
      return if calls.empty? && made.empty?

      made.each { |n, m| @edits[n] = -> { "(#{n.arguments&.arguments.to_a.reject { read_only?(_1) }.map { "#{temp} = #{text(_1)}; " }.join}#{PREFIX}miscounted(#{m.inspect}))" } }
      calls.each { |n, groups| @edits[n] = -> { checked(n, groups) } }
      return if @nodes.grep(Prism::DefNode).any? { |d| d.name == :"#{PREFIX}miscounted" }

      prepend_definitions { "def #{PREFIX}miscounted(message) = raise(ArgumentError, message); def #{PREFIX}known(x, names) = !names.index(x.class.to_s).nil?;" }
    end

    def maker_message(n)
      r = n.receiver
      return unless r.is_a?(Prism::ConstantReadNode) && MADE.key?(r.name) && n.block.nil? && !n.safe_navigation? && !heredocs_in?(n)

      as = n.arguments&.arguments.to_a
      CountPass.maker_message(r.name, n.name, as.size) unless as.any? { |a| [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| a.is_a?(k) } }
    end

    # どの組み込みのクラスにも、この数の引数では渡せないか
    def never?(n)
      name = n.name
      groups = CountPass.miscounted(name, n.arguments&.arguments.to_a.size, !n.block.nil?)
      groups.values.sum(&:size) == PROBES.count { |_, v| v.public_methods.include?(name) }
    end

    # 例外を受け取る所にあるか。そのほかの呼び出しで例外になれば、プログラムはそこで終わる
    def rescued?(n)
      c = n
      while (c = @parent[c])
        return true if c.is_a?(Prism::RescueModifierNode) || (c.is_a?(Prism::BeginNode) && c.rescue_clause)
      end
      false
    end

    # 関数の中で呼ぶメソッドを、組み込みのクラス・いちばん外側・モジュール・クラスの値で定義し直しているか
    def opened?
      @nodes.grep(Prism::DefNode).any? do |d|
        next false unless CALLED.include?(d.name)

        c = enclosing(d, Prism::ClassNode, Prism::ModuleNode)
        d.receiver || c.nil? || enclosing(d, Prism::SingletonClassNode) || c.is_a?(Prism::ModuleNode) || CORE_NAMES.include?(c.name)
      end
    end

    # 受け手が値かもしれず、引数の数が文面から決まる呼び出し
    def counted?(n)
      return false if n.receiver.nil? || n.safe_navigation? || n.attribute_write? || n.message_loc.nil? || !n.name.match?(/\A[a-z]/) || !BUILTIN[n.name]
      return false if n.receiver.is_a?(Prism::ConstantPathNode) || n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::SelfNode)
      # `$~` などを変数に入れると、書き換わる値の読み方が変わる。step は数にも Range にもあり、証明の対象のファイルの読み方を変えないように残す
      return false if n.name == :step || n.receiver.is_a?(Prism::GlobalVariableReadNode) || (n.name == :to_s && n.receiver.is_a?(Prism::IntegerNode))
      return false unless n.block.nil? || (n.block.is_a?(Prism::BlockArgumentNode) && n.block.expression && (n.block.expression.is_a?(Prism::SymbolNode) || read_only?(n.block.expression)))
      # 自作の `to_proc` があれば、`&b` は TypeError にならないかもしれない
      return false if n.block && @nodes.grep(Prism::DefNode).any? { _1.name == :to_proc }

      as = n.arguments&.arguments.to_a
      as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } && !heredocs_in?(n) && !enclosing(n, Prism::DefNode)&.name&.start_with?(PREFIX)
    end

    # `Encoding::UTF_8` など、変数に入れると意味論が読めなくなる定数
    def fixed?(e) = e.is_a?(Prism::ConstantPathNode) && e.parent.is_a?(Prism::ConstantReadNode) && e.parent.name == :Encoding

    def checked(n, groups)
      pre = []
      es = [n.receiver, *n.arguments&.arguments]
      # 後の引数を計算する間に、前の引数の変数が書き換わることがある
      last = es.rindex { !fixed?(_1) && !read_only?(_1) } || -1
      recv, *args = es.each_with_index.map { |e, i| i > last || fixed?(e) ? text(e) : temp.tap { |t| pre << "#{t} = #{text(e)}; " } }
      args << text(n.block) if n.block
      # CRuby は、`&b` の b を Proc にするのが引数の数を調べるより先（Proc にできない値なら TypeError）
      if n.block && !n.block.expression.is_a?(Prism::SymbolNode) && enclosing(n, Prism::DefNode)&.parameters&.block&.name != n.block.expression.then { _1.is_a?(Prism::LocalVariableReadNode) ? _1.name : nil }
        b = text(n.block.expression)
        pre << "raise(TypeError, \"no implicit conversion of \#{#{b}.class} into Proc\") if #{PREFIX}known(#{b}, #{NOT_PROCS}); "
      end
      tests = groups.map { |message, ks| "#{PREFIX}miscounted(#{message.inspect}) if #{PREFIX}known(#{recv}, [#{ks.map { "\"#{_1}\"" }.join(", ")}]); " }
      # 空でない整数の Range だけは、`last` が引数を数える
      tests << "#{PREFIX}miscounted(\"wrong number of arguments (given #{es.size - 1}, expected 1)\") if #{recv}.is_a?(Range) && #{recv}.begin.is_a?(Integer) && #{recv}.end.is_a?(Integer) && #{recv}.begin < #{recv}.end; " if n.name == :last
      # 引数のある `x.nil?(1)` などは文法の段階で読めない
      return "(#{pre.join}#{tests.join}#{PREFIX}out_of_model(\"#{n.name} with a wrong number of arguments\"))" if UNREAD.include?(n.name) && never?(n)

      "(#{pre.join}#{tests.join}#{recv}.#{n.name}#{"(#{args.join(", ")})" unless args.empty?})"
    end
  end
end
