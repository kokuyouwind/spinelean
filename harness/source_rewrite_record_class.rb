# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # Struct・Data で作ったクラスの、クラス自身のメソッドを、モジュールの関数に移す（docs/decisions/2026-12-24-record-class-methods.md）。
  # 意味論の Struct・Data のクラスは、メンバーとインスタンスメソッドだけを持つ。
  #
  #   P = Struct.new(:x) do                 P = Struct.new(:x) do
  #     def self.zero = new(0)
  #   end                                   end; module P__sr_class; def self.zero = P.new(0); end
  #   P.zero                                P__sr_class.zero
  #   k.zero                                (P == (t = k) ? P__sr_class.zero : t.zero)
  #
  # 作ったクラスを継承したクラスがあれば、`self` が1つに決まらないので書き換えない（意味論も、その継承を読まない）。
  class RecordClassPass < Pass
    include MethodTable

    MODULE = "#{PREFIX}class"
    # クラスの値が、このファイルの定義のほかに答える名前
    ANSWERED = (Struct.new(:a).public_methods + Data.define(:a).public_methods).uniq.freeze
    MARKS = %i[private protected public private_class_method public_class_method module_function].freeze
    # クラスを引数にとるが、クラスのメソッドを呼ばない組み込みのメソッド
    ASKING = %i[is_a? kind_of? instance_of?].freeze

    # クラス name の、stmt（定数への代入か class の文）で書いた定義
    Opening = Struct.new(:name, :stmt, :body)

    private

    def plan
      return unless code.match?(/\b(?:Struct|Data)\b/n)

      records
      return if @opens.empty?

      @defs = {}.compare_by_identity
      @opens.each { |k, os| os.each { |o| defined(k, o.body) } }
      outside
      raise GiveUp if @defs.any? { |_, (_, m)| m == :members }
      @nodes.grep(Prism::CallNode).each { |n| members(n) if n.name == :members }
      return if @defs.empty?

      names = @defs.values.map(&:last).uniq
      raise GiveUp if shown? || helpers_redefined? || error_parts_read?
      # 別の名前で P を継承するクラスは、P のクラスメソッドも継承する
      raise GiveUp if @nodes.grep(Prism::ConstantWriteNode).any? { |n| n.value.is_a?(Prism::ConstantReadNode) && @opens.key?(n.value.name) }
      raise GiveUp if names.any? { |m| ANSWERED.include?(m) || !m.match?(/\A[A-Za-z_]\w*[?!]?\z/) || HOOK_DEFS.include?(m) } || @defs.values.uniq.size != @defs.size
      raise GiveUp if @nodes.of(Prism::ModuleNode, Prism::ClassNode).any? { |n| (n.is_a?(Prism::ModuleNode) || n.is_a?(Prism::ClassNode)) && !top?(n) && @opens.key?(n.name) }

      @defs.each_key { |d| body(d) }
      named(names)
      @nodes.grep(Prism::CallNode).each { |n| call(n, names) if names.include?(n.name) }
      @defs.each_key { |d| @edits[d] = -> { blank(d) } }
      emit
    rescue GiveUp
      @edits.clear
    end

    # `P.members` は、いつも同じ並び
    def members(n)
      k = n.receiver.is_a?(Prism::ConstantReadNode) ? n.receiver.name : nil
      return unless @opens.key?(k) && n.arguments.nil? && n.block.nil? && !n.safe_navigation?

      list = listed(k) and @edits[n] = -> { list }
    end

    def listed(k)
      made = @opens[k][0].stmt
      as = arguments(made.is_a?(Prism::ClassNode) ? made.superclass : made.value)
      "[#{as.map(&:slice).join(", ")}]" if as.all?(Prism::SymbolNode)
    end

    # @opens: Struct・Data のクラスの名前から、定義のあるところ
    def records
      @opens = Hash.new { |h, k| h[k] = [] }
      @root.statements.body.each do |s|
        case s
        when Prism::ConstantWriteNode
          next unless record?(s.value)

          raise GiveUp if @opens.key?(s.name)
          @opens[s.name] << Opening.new(s.name, s, s.value.block.is_a?(Prism::BlockNode) ? s.value.block : nil)
        when Prism::ClassNode
          next unless s.constant_path.is_a?(Prism::ConstantReadNode)

          raise GiveUp if s.superclass.is_a?(Prism::ConstantReadNode) && @opens.key?(s.superclass.name)
          next unless record?(s.superclass) || @opens.key?(s.name)

          @opens[s.name] << Opening.new(s.name, s, s)
        end
      end
    end

    # c の本体の `def self.f` と、`class << self` の中の def
    def defined(name, c)
      return if c.nil?

      stmts = body_of(c)
      stmts.each do |s|
        case s
        when Prism::DefNode then own(name, s) if s.receiver.is_a?(Prism::SelfNode)
        when Prism::SingletonClassNode
          raise GiveUp unless s.expression.is_a?(Prism::SelfNode) && body_of(s).all? { |x| x.is_a?(Prism::DefNode) && x.receiver.nil? }
          body_of(s).each { |d| own(name, d) }
          @edits[s] = -> { blank(s) }
        end
      end
    end

    def own(name, d) = @defs[d] = [name, d.name]

    # トップレベルの `def K.f`
    def outside
      @root.statements.body.each do |s|
        next unless s.is_a?(Prism::DefNode) && s.receiver.is_a?(Prism::ConstantReadNode) && @opens.key?(s.receiver.name)

        own(s.receiver.name, s)
        inner = @opens[s.receiver.name].flat_map { |o| constants(o) }
        raise GiveUp if descendants(s).any? { |n| n.is_a?(Prism::ConstantReadNode) && inner.include?(n.name) }
      end
    end

    # クラスの本体で定義する定数。ブロックの中の定数は、トップレベルの定数になる
    def constants(o) = o.stmt.is_a?(Prism::ClassNode) ? body_of(o.stmt).filter_map { |s| s.name if s.is_a?(Prism::ConstantWriteNode) || space?(s) } : []

    # d の本体の、self と、self に送る呼び出し
    def body(d)
      name = @defs[d][0]
      raise GiveUp if heredocs_in?(d)

      hidden = @opens[name].flat_map { |o| constants(o) }
      descendants(d).each do |n|
        next if n.equal?(d.receiver)

        case n
        when Prism::SelfNode then @edits[n] = -> { name.to_s }
        when Prism::CallNode
          next unless n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)

          if singles(name).key?(n.name) then @edits[n] = -> { sent(n, name) }
          elsif n.name == :members && n.arguments.nil? && (list = listed(name)) then @edits[n] = -> { list }
          elsif n.receiver then next
          elsif ANSWERED.include?(n.name) then @edits[n] = -> { "#{name}.".b + inner(n) }
          elsif MARKS.include?(n.name) || %i[binding eval block_given?].include?(n.name) && enclosing(n, Prism::DefNode).nil? then raise GiveUp
          end
        when Prism::ForwardingSuperNode, Prism::SuperNode, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode then raise GiveUp unless n.equal?(d)
        when Prism::ConstantReadNode then raise GiveUp if hidden.include?(n.name)
        else raise GiveUp if n.class.name.match?(/::(?:InstanceVariable|ClassVariable)/)
        end
      end
    end

    # クラス name が答える、このファイルのクラスのメソッドの名前から def
    def singles(name)
      @singles ||= {}
      @singles[name] ||= @defs.filter_map { |d, (k, m)| [m, d] if k == name }.to_h
    end

    # n を、クラス k のメソッドの呼び出しにした文面
    def sent(n, k)
      from = n.message_loc.start_offset
      "#{k}#{MODULE}.".b + render(from, n.location.end_offset, n.compact_child_nodes - [n.receiver])
    end

    # 名前の値から、移したメソッドを呼ぶか尋ねるもの
    def named(names)
      @nodes.each do |n|
        raise GiveUp if (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && n.unescaped.valid_encoding? && names.include?(n.unescaped.to_sym) && !label?(n)
        raise GiveUp if n.is_a?(Prism::CallNode) && %i[send __send__ public_send respond_to? to_proc].include?(n.name) && !names_of(arguments(n).first(1))
        raise GiveUp if n.is_a?(Prism::CallNode) && MARKS.include?(n.name) && @defs.each_key.any? { |d| descendants(n).include?(d) }
      end
    end

    def label?(n)
      up = @parent[n]
      up.is_a?(Prism::AssocNode) && up.key.equal?(n)
    end

    def call(n, names)
      d = enclosing(n, Prism::DefNode)
      r = n.receiver
      if r.nil? || r.is_a?(Prism::SelfNode)
        return if d && @defs.key?(d)
        # クラスの本体で、定義してすぐに呼ぶ形
        raise GiveUp if d.nil? && !enclosing(n, Prism::ClassNode).nil? || d.nil? && record_block?(n)
        return
      end
      if r.is_a?(Prism::ConstantReadNode) && @opens.key?(r.name)
        raise GiveUp unless singles(r.name).key?(n.name)

        early!(n, r.name)
        return @edits[n] = -> { sent(n, r.name) }
      end
      return if constant?(r) || (r.is_a?(Prism::ConstantReadNode) && (spaces.key?(r.name) || CORE_NAMES.include?(r.name))) || !values?

      dispatch(n)
    end

    def record_block?(n) = @opens.each_value.any? { |os| os.any? { |o| o.body && descendants(o.body).any? { _1.equal?(n) } } }

    # 定義の前に呼ばないか
    def early!(n, k)
      at = singles(k)[n.name].location.end_offset
      return if n.location.start_offset > at

      raise GiveUp unless enclosing(n, Prism::DefNode) && @root.statements.body.take_while { _1.location.start_offset <= at }.all? { |s| quiet?(s) || s.is_a?(Prism::DefNode) }
    end

    # Struct・Data のクラスを、値として使うところがあるか
    def values?
      return @values unless @values.nil?

      @values = @nodes.of(Prism::CallNode, Prism::ConstantReadNode, Prism::SelfNode).any? do |n|
        case n
        when Prism::CallNode then n.name == :class && !n.receiver.nil?
        when Prism::ConstantReadNode then @opens.key?(n.name) && !plain_use?(n)
        when Prism::SelfNode then @defs.key?(enclosing(n, Prism::DefNode)) && !receiver?(n) && !@parent[n].is_a?(Prism::DefNode)
        end
      end
    end

    def receiver?(n) = (up = @parent[n]).is_a?(Prism::CallNode) && up.receiver.equal?(n) || up.is_a?(Prism::ConstantPathNode)

    def plain_use?(n)
      up = @parent[n]
      receiver?(n) || up.is_a?(Prism::ClassNode) || up.is_a?(Prism::WhenNode) || up.is_a?(Prism::DefNode) || (up.is_a?(Prism::ArgumentsNode) && ASKING.include?(@parent[up].name))
    end

    # 受け手が、Struct・Data のクラスかもしれない呼び出し
    def dispatch(n)
      ks = @opens.keys.select { |k| singles(k).key?(n.name) }
      raise GiveUp if n.safe_navigation? || heredocs_in?(n) || n.slice.include?("\n")

      ks.each { |k| early!(n, k) }
      t = temp
      others = @nodes.of(Prism::DefNode, Prism::CallNode).any? { |d| d.is_a?(Prism::DefNode) && d.name == n.name && !@defs.key?(d) || reader?(d, n.name) } || CORE_NAMES.any? { |c| Object.const_defined?(c) && Object.const_get(c).then { |x| x.is_a?(Class) && (x.method_defined?(n.name) || x.respond_to?(n.name)) } }
      # ほかに答えるものがなければ、いつも NoMethodError。メッセージは受け手で決まる
      none = (@nodes.of(Prism::RescueNode, Prism::GlobalVariableReadNode).any? { |x| x.is_a?(Prism::RescueNode) && x.reference || x.is_a?(Prism::GlobalVariableReadNode) && x.name == :$! } ? "#{PREFIX}out_of_model(\"a message with an unknown receiver\")" : "raise(NoMethodError)").b
      @edits[n] = lambda do
        rest = n.compact_child_nodes - [n.receiver]
        last = others ? "#{t}.".b + render(n.message_loc.start_offset, n.location.end_offset, rest) : none
        first, *more = ks
        chain = more.map { |k| "#{k} == #{t} ? ".b + sent(n, k) + " : ".b }.join
        "(#{first} == (#{t} = ".b + text(n.receiver) + ") ? ".b + sent(n, first) + " : ".b + chain + last + ")".b
      end
    end

    def reader?(n, m) = n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[attr_reader attr_accessor attr].include?(n.name) && names_of(arguments(n))&.include?(m)

    # 定義を書いた文の後ろへ、モジュールを足す
    def emit
      @defs.each_key.group_by { |d| top_statement(d) }.each do |s, ds|
        mods = -> { ds.map { |d| "module #{@defs[d][0]}#{MODULE}; ".b + one_line(definition(d)) + "; end".b } }
        # トップレベルの `def K.f` は、文の全部がモジュールになる
        next @edits[s] = -> { mods.call.join + blank(s) } if ds[0].equal?(s)

        @edits[s] = -> { [inner(s), *mods.call].join("; ".b) }
      end
    end

    def definition(d) = "def self.".b + render(d.name_loc.start_offset, d.location.end_offset, d.compact_child_nodes - [d.receiver])

    def top_statement(n)
      n = @parent[n] until @parent[@parent[n]].is_a?(Prism::ProgramNode)
      n
    end
  end
end
