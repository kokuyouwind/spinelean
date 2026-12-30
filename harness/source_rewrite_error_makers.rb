# frozen_string_literal: true

require_relative "source_rewrite_own_new"

module SourceRewrite
  # 本体のある例外クラス（ErrorPass）のうち、例外の作り方（docs/decisions/2026-12-27-core-inheritance.md）。ErrorPass の一部で、そのメソッドを使う。
  #
  #   k = [Bad, Worse][i]; raise k, "x"     __sr_error_raise1(k, "x")     （クラスの値ごとに、中身のあるクラスから作る）
  #   def self.new(m) = super(m + "!")      def self.__sr_error_new(m) = (new(m + "!").__sr_error)
  #   e.exception("y")・e.dup               中身を写して、例外を作り直す
  #   e.freeze                              中身を凍結する
  module ErrorMakers
    MAKERS = %i[new exception].freeze
    # 渡したクラスから、文面に出ないままオブジェクトを作るか、クラスを変えるもの
    CLASS_TAKERS = %i[raise fail send __send__ public_send method public_method define_method extend include prepend timeout instance_exec class_exec].freeze

    private

    # --- `def self.new` と `def self.exception` ---

    # 本体のあるクラス name か、その上のクラスが、`def self.f` を持つか
    def own_maker?(name, f)
      while @bodies.key?(name)
        return true if @makers[f].include?(name)

        name = @bodies[name].superclass.name
      end
      false
    end

    # `def self.new` を、名前を変えて残す。中の super は、上のクラスに同じ定義がなければ、例外を作る
    def maker_def(c, d)
      @makers[d.name] << c.name
      raise GiveUp if heredocs_in?(d)

      at = d.name_loc.end_offset
      @edits[d] = -> { "def self.#{SUFFIX_NAME}_#{d.name}".b + render(at, d.location.end_offset, d.compact_child_nodes - [d.receiver]) }
      unused_block(d)
      supers = descendants(d).select { |x| (x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode)) && enclosing(x, Prism::DefNode).equal?(d) }
      @maker_supers.concat(supers.map { |x| [c, d, x] })
    end

    # 引数を書かない super に渡るだけの `&b` は、使われない
    def unused_block(d)
      b = d.parameters&.block or return
      return if b.name && descendants(d).any? { |x| x.is_a?(Prism::LocalVariableReadNode) && x.name == b.name }

      ps = d.parameters
      @edits[ps] = -> { (ps.compact_child_nodes - [b]).map { text(_1) }.join(", ").b }
    end

    def maker_supers
      # ブロックを書かない super は、呼び出し元のブロックを initialize に渡す
      raise GiveUp if @maker_supers.any? { |_, _, x| x.block.nil? } && @bodies.each_value.any? { |c| block_read?(c) }

      @maker_supers.each do |c, d, x|
        next if own_maker?(c.superclass.name, d.name)

        base = root_class(c.name)
        raise GiveUp if self.class::MORE_ARGS.include?(base) && !(x.is_a?(Prism::SuperNode) ? one_value?(x) : one_required?(d))
        # 組み込みの exception は、キーワード引数を Hash の値にして initialize に渡す
        raise GiveUp if d.name == :exception && (x.is_a?(Prism::SuperNode) ? x.arguments&.arguments&.any?(Prism::KeywordHashNode) : d.parameters&.keywords&.any?) && !hash_given(x)

        @edits[x] = -> { "(new#{x.is_a?(Prism::SuperNode) ? given(x) : "(#{passed(d)})"}.#{SUFFIX_NAME})".b }
      end
    end

    # initialize がブロックを使うか
    def block_read?(c)
      descendants(c).any? do |d|
        d.is_a?(Prism::DefNode) && d.name == :initialize && (d.parameters&.block || descendants(d).any? { |y| y.is_a?(Prism::YieldNode) || y.is_a?(Prism::CallNode) && y.receiver.nil? && y.name == :block_given? })
      end
    end

    def hash_given(x)
      h = x.arguments.arguments.last if x.is_a?(Prism::SuperNode)
      return unless h.is_a?(Prism::KeywordHashNode) && h.elements.all? { |a| a.is_a?(Prism::AssocNode) && !a.value.is_a?(Prism::ImplicitNode) }

      @edits[h] = -> { "{#{inner(h)}}".b }
    end

    # 本体のあるクラス name の、いちばん上の組み込みの例外クラス
    def root_class(name)
      name = @first.find { _1.name == name }.superclass.name while @first.any? { _1.name == name }
      name
    end

    # 引数を書かない super が渡すもの。例外を作る組み込みのメソッドは、ブロックを使わない
    def passed(d)
      ps = d.parameters or return ""
      raise GiveUp if ps.posts.any? || ps.requireds.any?(Prism::MultiTargetNode) || (ps.rest && !(ps.rest.is_a?(Prism::RestParameterNode) && ps.rest.name)) || ps.keyword_rest

      [*ps.requireds.map(&:name), *ps.optionals.map(&:name), *("*#{ps.rest.name}" if ps.rest), *ps.keywords.map { "#{_1.name}: #{_1.name}" }].join(", ")
    end

    # 呼び出し n の、括弧をつけた引数とブロック
    def given(n)
      as = n.arguments&.arguments || []
      as += [n.block] if n.block.is_a?(Prism::BlockArgumentNode)
      "(#{as.map { text(_1) }.join(", ")})#{" #{text(n.block)}" if n.block.is_a?(Prism::BlockNode)}"
    end

    # クラス klass の例外を f（new か exception）で作る文面。args は括弧をつけた引数
    def made(klass, f, args)
      own_maker?(klass, f) ? "#{klass}#{SUFFIX_NAME}.#{SUFFIX_NAME}_#{f}#{args}" : "#{klass}#{SUFFIX_NAME}.new#{args}.#{SUFFIX_NAME}"
    end

    # `raise K, m` が作る例外。`self.exception` が例外でない値を返したら TypeError
    def raised(klass, args)
      return made(klass, :exception, args) unless own_maker?(klass, :exception)

      "#{SUFFIX_NAME}_checked(#{made(klass, :exception, args)})"
    end

    # --- 値にしたクラス ---

    # 名前を書いただけでは、どのクラスかわからない受け手か
    def unknown_class?(r)
      case r
      when nil, Prism::SelfNode, Prism::StringNode, Prism::InterpolatedStringNode, Prism::ArrayNode, Prism::HashNode, Prism::ConstantPathNode then false
      when Prism::ConstantReadNode then !@bodies.key?(r.name) && @nodes.grep(Prism::ConstantWriteNode).any? { |w| w.name == r.name && !(w.value.is_a?(Prism::CallNode) && w.value.receiver.is_a?(Prism::ConstantReadNode) && %i[Struct Data Class].include?(w.value.receiver.name)) }
      else true
      end
    end

    # クラスやモジュールの定義でなく、代入で作った定数か
    def value_constant?(r) = !@bodies.key?(r.name) && @nodes.any? { |w| w.class.name.match?(/Constant\w*(?:Write|Target)Node\z/) && w.respond_to?(:name) && w.name == r.name }

    def class_value(n)
      up = @parent[n]
      raise GiveUp if up.is_a?(Prism::SingletonClassNode) || up.is_a?(Prism::DefNode) || up.is_a?(Prism::DefinedNode) || up.is_a?(Prism::BlockArgumentNode)

      c = @parent[up] if up.is_a?(Prism::ArgumentsNode)
      raise GiveUp if c.is_a?(Prism::CallNode) && (CLASS_TAKERS.include?(c.name) || (c.receiver.is_a?(Prism::ConstantReadNode) && %i[Class Struct Data].include?(c.receiver.name)))

      @class_values = true
    end

    def class_values
      return unless @class_values
      raise GiveUp if code.match?(/\b(?:Thread|Fiber|Timeout)\b/n) || @nodes.grep(Prism::SymbolNode).any? { |n| %w[new raise fail].include?(n.unescaped) || @functions.key?(n.unescaped.to_sym) }

      @nodes.grep(Prism::CallNode).each do |n|
        if (n.name == :new || n.name == :exception && n.arguments.nil?) && unknown_class?(n.receiver) then value_new(n)
        elsif n.receiver.nil? && %i[raise fail].include?(n.name) then value_raise(n)
        elsif @functions.key?(n.name) && unknown_class?(n.receiver)
          raise GiveUp if n.safe_navigation?

          need_around(n.receiver, :class)
        end
      end
    end

    # `k.new(…)` と、引数のない `k.exception`
    def value_new(n)
      raise GiveUp if @edits[n] || n.safe_navigation? || heredocs_in?(n)

      t = temp
      @edits[n] = lambda do
        args = given(n)
        "(#{t} = (#{text(n.receiver)}); #{@bodies.keys.map { |k| "#{same(k, t)} ? #{made(k, n.name, args)} : " }.join}#{t}.#{n.name}#{args})".b
      end
    end

    # クラスの名前を書いていない `raise k`・`raise k, m`
    def value_raise(n)
      as = n.arguments&.arguments or return
      return if as.empty? || @edits[n.arguments] || own_raise?(n)

      x = as[0]
      return if x.is_a?(Prism::StringNode) || x.is_a?(Prism::InterpolatedStringNode) || x.is_a?(Prism::ConstantPathNode) || (x.is_a?(Prism::ConstantReadNode) && !unknown_class?(x)) || handled?(x)
      return if as.size == 1 && x.is_a?(Prism::CallNode) && MAKERS.include?(x.name) && x.receiver.is_a?(Prism::ConstantReadNode)
      raise GiveUp if as.size > 2 || n.block || heredocs_in?(n) || as.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      # ふつうの `raise x` の後で作った書き換え（cause）の代わり
      @raises.reject! { |args,| args.equal?(n.arguments) }
      name = need(:"raise#{as.size - 1}")
      @edits[n] = -> { "#{name}(#{as.map { text(_1) }.join(", ")})".b }
    end

    # 例外クラスの中の、自作の `def self.raise` への呼び出しか
    def own_raise?(n) = inside(n) == :class && @functions.key?(n.name)

    # 値 x が、クラス k そのものか
    def same(k, x) = @methods.key?(:==) || @nodes.grep(Prism::DefNode).any? { |d| d.name == :== } ? "#{k}.equal?(#{x})" : "#{k} == #{x}"

    # 中身のないクラス k の定義より前に、呼び出しなどの文があるか。そこから足した関数に来ると、k の名前はまだ読めない
    def later?(k)
      return false if @bodies.key?(k)

      tops = @root.statements.body
      at = tops.index { |x| x.is_a?(Prism::ClassNode) && x.name == k }
      return false if at && tops.first(at).all? { |x| [Prism::ClassNode, Prism::ModuleNode, Prism::DefNode].include?(x.class) }
      # `k.to_s` で見分けるので、名前を変えるクラスがあれば読まない
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| %i[name to_s].include?(d.name) && (d.receiver || enclosing(d, Prism::SingletonClassNode)) }

      true
    end

    # --- 例外の写しと凍結 ---

    # `e.dup`・`e.exception(m)`・`e.freeze`・`e.frozen?`。e は例外でないかもしれない
    def copied(n)
      raise GiveUp if n.safe_navigation? || n.block || heredocs_in?(n)

      as = n.arguments&.arguments || []
      case n.name
      when :exception
        raise GiveUp if as.size != 1 || as[0].is_a?(Prism::SplatNode) || as[0].is_a?(Prism::KeywordHashNode) || as[0].is_a?(Prism::ForwardingArgumentsNode)
      when :clone then raise GiveUp if as.any? || code.match?(/\bfreeze\b/n)
      else raise GiveUp if as.any?
      end
      if %i[dup clone exception].include?(n.name)
        # 写しは、cause と backtrace も持つ
        raise GiveUp if @causes || code.match?(/\bbacktrace|\binitialize_(?:copy|dup|clone)\b/n)

        @copies = true
      else
        # 凍結した例外の FrozenError は、受け手に中身のオブジェクトを持つ
        raise GiveUp if @nodes.grep(Prism::CallNode).any? { |x| x.name == :receiver && x.receiver }

        @freezes = true
      end
      name = need(n.name == :frozen? ? :frozen : n.name)
      @late << [n, -> { "#{name}(#{[n.receiver, *as].map { text(_1) }.join(", ")})".b }]
    end

    # --- 足す関数 ---

    # 関数 name を使う。返すのは呼ぶ名前
    def need(name)
      (@needs ||= {})[name] = true
      "#{SUFFIX_NAME}_#{name}"
    end

    SUFFIX_NAME = "#{PREFIX}error".freeze

    # 値 v が、本体のある例外か
    def body?(v) = roots.map { "#{v}.is_a?(#{_1.name})" }.join(" || ")

    def maker_texts
      out = []
      keys = (@needs || {}).keys
      s = SUFFIX_NAME
      caused = ->(x) { @causes ? "#{s}_caused(#{x})" : x }
      each = lambda do |args|
        # 意味論は、値にした自作の例外クラスを raise できない
        (@bodies.keys.map { |k| [k, caused[raised(k, args)]] } + @plain.map { |k| [k, "#{k}.new#{args}"] }).map { |k, e| "raise(#{e}) if #{later?(k) ? "k.class == Class && k.to_s == \"#{k}\"" : same(k, "k")}; " }.join
      end
      out << "def #{s}_raise0(k); #{each["()"]}#{"raise(#{caused["k"]}) if k.is_a?(Exception); " if @causes}raise(k); end" if keys.include?(:raise0)
      if keys.include?(:raise1)
        # `raise e, m` は、e の写しを作る
        raise GiveUp if @causes && !@class_values

        copy = @causes ? "#{PREFIX}out_of_model(\"raise of an exception with a new message\")" : "#{s}_exception(k, m)"
        need(:exception) unless @causes
        out << "def #{s}_raise1(k, m); #{each["(m)"]}raise(#{copy}) if k.is_a?(Exception); raise(k, m); end"
      end
      out << "def #{s}_class(k) = #{@bodies.keys.map { |k| "#{same(k, "k")} ? #{k}#{s} : " }.join}k" if keys.include?(:class)
      out << "def #{s}_checked(e) = e.is_a?(Exception) ? e : raise(TypeError, \"exception object expected\")" if @makers[:exception].any?
      keys = @needs&.keys || []
      # クラスの値の `k.exception(m)` は、新しい例外を作る
      made = (@bodies.keys.map { |k| "#{same(k, "e")} ? #{made(k, :exception, "(m)")} : " }.join if @class_values)
      # 凍結した例外の写しは凍結していて、文面を替えると FrozenError になる
      frozen = "#{s}_body(e).frozen? ? #{PREFIX}out_of_model(\"exception of a frozen exception with a new message\") : " if @freezes
      out << "def #{s}_exception(e, m) = #{made}#{body?("e")} ? (m.is_a?(Exception) && m.equal?(e) ? e : #{frozen}#{s}_body(e).#{s}_copy.#{s}_again(m)) : e.exception(m)" if keys.include?(:exception)
      %i[dup clone].each { |f| out << "def #{s}_#{f}(e) = #{body?("e")} ? #{s}_body(e).#{s}_copy.#{s}_same : e.#{f}" if keys.include?(f) }
      out << "def #{s}_freeze(e); if #{body?("e")}; #{s}_body(e).freeze; else; e.freeze; end; e; end" if keys.include?(:freeze)
      out << "def #{s}_frozen(e) = #{body?("e")} ? #{s}_body(e).frozen? : e.frozen?" if keys.include?(:frozen)
      out
    end

    # 中身のオブジェクトが持ちうるインスタンス変数
    def kept_names
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :instance_variable_set && !n.arguments&.arguments&.first.is_a?(Prism::SymbolNode) }

      names = @nodes.select { |n| n.class.name.include?("InstanceVariable") }.map { _1.name.to_s }
      names += @nodes.grep(Prism::SymbolNode).map(&:unescaped).select { _1.match?(/\A@[A-Za-z_]\w*\z/) }
      names += @methods.keys.map { "@#{_1.to_s.delete_suffix("=")}" }.select { |v| v.match?(/\A@[A-Za-z_]\w*\z/) && code.match?(/\battr_/n) }
      ["@#{SUFFIX_NAME}_text", *names].uniq
    end

    # 中身のクラスの親に足すメソッド
    def maker_methods
      return "" unless @copies || (@needs || {}).key?(:raise1)

      forget = "@#{SUFFIX_NAME}_made = nil; " if @keeps
      vars = kept_names.map { _1.delete_prefix("@") }
      "#{vars.map { |v| "def #{SUFFIX_NAME}_iv_#{v}(v) = @#{v} = v; " }.join}def #{SUFFIX_NAME}_copy; t = self.class.allocate; #{vars.map { |v| "t.#{SUFFIX_NAME}_iv_#{v}(@#{v}) if defined?(@#{v}); " }.join}t; end; " \
        "def #{SUFFIX_NAME}_same; #{forget}self.#{SUFFIX_NAME}; end; def #{SUFFIX_NAME}_again(m); @#{SUFFIX_NAME}_text = m; #{forget}self.#{SUFFIX_NAME}; end; "
    end
  end

  # ErrorPass が足した写しの関数の `allocate`。OwnNewPass は ErrorPass より前の段なので、もう一度使う
  class ErrorAllocatePass < OwnNewPass
    private

    def plan = (super if code.include?("def #{ErrorMakers::SUFFIX_NAME}_copy"))

    # 組み込みの例外の写しは、自分で定義した allocate を呼ばない
    def rename(n, m)
      return super unless m == :allocate && enclosing(n, Prism::DefNode)&.name == :"#{ErrorMakers::SUFFIX_NAME}_copy"

      @bare_used = true
      @edits[n] = -> { "self.class.#{BARE_NAME}()" }
    end

    def stray_init? = @nodes.grep(Prism::DefNode).any? { |d| d.name == :initialize && !@parent[@parent[d]].is_a?(Prism::ClassNode) }

    # 写すのは中身のクラスだけ
    def spaces = @bodies_only ||= super.select { |k, _| k.end_with?(ErrorMakers::SUFFIX_NAME) }
  end
end
