# frozen_string_literal: true

require_relative "source_rewrite_anonymous_records"

module SourceRewrite
  # クラス自身に手を加える（`class << Row; alias saved []; end` など）Struct・Data のクラスを、同じに動くふつうのクラスにする
  # （docs/decisions/2026-12-29-definition-rest.md）。意味論の Struct・Data のクラスは、メンバーとインスタンスメソッドだけを持つ。
  #
  #   Row = Struct.new(:x)                  class Row; attr_accessor :x; def initialize(x = nil); @x = x; end
  #                                           def inspect = "#<struct Row x=#{@x.inspect}>"; def to_s = …; def self.__sr_at(x = nil) = new(x); end
  #   class << Row                          class Row; class << self
  #     alias saved []                        def saved(x = nil) = new(x)
  #   end                                   end; end
  #   Row[1]                                Row.__sr_at(1)
  #
  # Struct・Data のほかのメソッド（each や == など）と、クラスの並びが見えるところがあれば、書き換えない。
  class RecordAliasPass < Pass
    include MethodTable

    MAKERS = { new: :Struct, define: :Data }.freeze
    AT = "#{PREFIX}at"
    OWN_NEW = "#{PREFIX}own_new"
    # 別名にしてよい、組み込みのクラスの関数
    SOURCES = %i[[] new].freeze
    # 書き換えたクラスも、同じに答えるもの
    KEPT = %i[to_s inspect to_a deconstruct].freeze
    PLAIN = Class.new
    # Struct・Data の値だけが持つか、値の中身を見るメソッド
    EXTRA = (((Struct.new(:a).instance_methods + Data.define(:a).instance_methods - Object.instance_methods - %i[a a=]) | AnonymousRecordPass::COMPARES | %i[hash eql? frozen? freeze]) - %i[equal? key]).to_h { [_1, true] }.freeze
    CLASS_EXTRA = ((Struct.new(:a).public_methods + Data.define(:a).public_methods).uniq - PLAIN.public_methods - SOURCES).freeze
    SEEN = /\b(?:superclass|ancestors|subclasses|included_modules|instance_methods|public_instance_methods|instance_method|methods|public_methods|singleton_methods|method_defined\?|instance_variables|instance_variable_get|instance_variable_set|instance_variable_defined\?|remove_instance_variable|Marshal|ObjectSpace|Ractor|TracePoint|const_source_location|backtrace|caller|caller_locations|__method__|full_message|detailed_message|curry|arity|parameters|binding|eval|Struct\.instance_method)(?!\w)/n

    # name のクラス。write は作る文、maker は `Struct.new(…)`、members はその名前、openings は開き直しと `class << name`
    Record = Struct.new(:name, :write, :maker, :members, :openings, :own_new) do
      def struct? = maker.name == :new
      def defaults = struct? ? members.map { "#{_1} = nil" }.join(", ") : members.join(", ")
    end

    private

    def plan
      return unless code.match?(/\b(?:Struct|Data)\b/n) && code.match?(/\bclass\s*<</n)

      @records = {}
      @root.statements.body.each { |s| record(s) }
      # ふつうの `def self.f` だけのクラスは、RecordClassPass がモジュールの関数にする
      return unless @records.each_value.any? { |r| r.openings.any? { |o| touched?(o) } }

      check
      @vis = Hash.new(:public)
      @aliased = {}
      @marked = @nodes.grep(Prism::CallNode).any? { |n| MARKS.include?(n.name) }
      @records.each_value { |r| rewrite(r) }
      @nodes.of(Prism::CallNode, Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode).each { |n| call(n) }
    rescue GiveUp
      @edits.clear
    end

    def record(s)
      if s.is_a?(Prism::ConstantWriteNode) && maker?(s.value)
        raise GiveUp if @records.key?(s.name)

        ms = arguments(s.value)
        raise GiveUp unless ms.any? && ms.all?(Prism::SymbolNode) && ms.all? { _1.unescaped.match?(/\A[a-z_]\w*\z/) } && ms.map(&:unescaped).uniq.size == ms.size
        raise GiveUp if s.value.block && !s.value.block.is_a?(Prism::BlockNode) || s.value.block&.parameters

        @records[s.name] = Record.new(s.name, s, s.value, ms.map { _1.unescaped.to_sym }, [])
        @records[s.name].openings << s.value.block if s.value.block
      elsif s.is_a?(Prism::ClassNode) && @records.key?(s.name) || s.is_a?(Prism::SingletonClassNode) && s.expression.is_a?(Prism::ConstantReadNode) && @records.key?(s.expression.name)
        raise GiveUp if s.is_a?(Prism::ClassNode) && s.superclass

        @records[s.is_a?(Prism::ClassNode) ? s.name : s.expression.name].openings << s
      end
    end

    def maker?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && MAKERS[n.name] == n.receiver.name

    def singles(o) = o.is_a?(Prism::SingletonClassNode) ? [o] : body_of(o).grep(Prism::SingletonClassNode)

    # def と `attr_*` のほかの文が、クラス自身の本体にあるか
    def touched?(o) = o.is_a?(Prism::SingletonClassNode) || singles(o).any? { |c| body_of(c).any? { |s| !s.is_a?(Prism::DefNode) } }

    def check
      raise GiveUp if code.match?(SEEN) || hooks? || @nodes.grep(Prism::DefNode).any? { |d| %i[attr_accessor attr_reader].include?(d.name) }
      # Struct・Data を、作るところのほかで使わない
      makers = @records.each_value.map { _1.maker.receiver }
      raise GiveUp if @nodes.grep(Prism::ConstantReadNode).any? { |n| %i[Struct Data Enumerable].include?(n.name) && makers.none? { _1.equal?(n) } }
      raise GiveUp if @nodes.any? { |n| n.is_a?(Prism::CaseMatchNode) || n.is_a?(Prism::MatchPredicateNode) || n.is_a?(Prism::MatchRequiredNode) || n.is_a?(Prism::ConstantPathNode) && !n.parent.nil? && n.parent.is_a?(Prism::ConstantReadNode) && @records.key?(n.parent.name) }
      # 別の名前（`Parent = Row`）から継承すると、クラスの関数の self が Row とは限らないことが、後の段から見えない
      raise GiveUp if @nodes.grep(Prism::ConstantWriteNode).any? { |n| n.value.is_a?(Prism::ConstantReadNode) && @records.key?(n.value.name) }
      # 自作のクラスと名前がぶつかるか、文より前に使うもの
      @records.each_value do |r|
        raise GiveUp if @nodes.grep(Prism::ConstantReadNode).any? { |n| n.name == r.name && n.location.start_offset < r.write.location.start_offset }
        raise GiveUp if @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode).any? { |n| n.name == r.name && !n.equal?(r.write) && r.openings.none? { _1.equal?(n) } }
        r.openings.each { |o| opening(r, o) }
      end
      @nodes.grep(Prism::CallNode).each { |n| used(n) }
    end

    # 開き直しの本体に、書き換えたクラスと違う動きをするものがないか
    def opening(r, o)
      raise GiveUp if heredocs_in?(o)

      descendants(o).each do |n|
        case n
        when Prism::DefNode
          raise GiveUp if n.name == :initialize || KEPT.include?(n.name) || r.members.include?(n.name) && !single?(n)
          raise GiveUp if n.name.match?(/\W\z/) && !n.name.match?(/[?!=]\z/) && !(n.name == :[] && single?(n))
          r.own_new = n if n.name == :new && single?(n)
        when Prism::SuperNode, Prism::ForwardingSuperNode
          d = enclosing(n, Prism::DefNode)
          raise GiveUp if d.nil? || EXTRA.key?(d.name) || !single?(d) || SOURCES.include?(d.name) || CLASS_EXTRA.include?(d.name)
        when Prism::ConstantWriteNode, Prism::ClassVariableReadNode, Prism::ClassVariableWriteNode then raise GiveUp
        when Prism::InstanceVariableReadNode, Prism::InstanceVariableWriteNode, Prism::InstanceVariableOrWriteNode, Prism::InstanceVariableOperatorWriteNode
          raise GiveUp if r.members.include?(n.name.to_s.delete_prefix("@").to_sym)
        end
      end
    end

    def single?(d) = d.receiver.is_a?(Prism::SelfNode) || enclosing(d, Prism::SingletonClassNode, Prism::ClassNode).is_a?(Prism::SingletonClassNode)

    # 呼び出し n が、Struct・Data の値かクラスに届いたら、違う答えになるか
    def used(n)
      return if maker?(n)

      r = n.receiver
      if r.is_a?(Prism::ConstantReadNode) && @records.key?(r.name)
        raise GiveUp if CLASS_EXTRA.include?(n.name) && !own_single?(n.name)
      elsif n.name == :[]
        raise GiveUp if classes_flow? && !never?(r)
        return
      elsif EXTRA.key?(n.name) && !KEPT.include?(n.name)
        raise GiveUp unless r.nil? || never?(r) || @records.any? { |_, x| x.members.include?(n.name) } || %i[== != ===].include?(n.name) && arguments(n).all? { never?(_1) }
      end
      made(n) if SOURCES.include?(n.name) || aliases.include?(n.name)
    end

    def own_single?(m) = @records.each_value.any? { |r| r.openings.any? { |o| descendants(o).any? { |d| d.is_a?(Prism::DefNode) && d.name == m && single?(d) } } }

    # Struct・Data の値にも、そのクラスにもならない式
    def never?(e)
      return true if constant?(e) || e.is_a?(Prism::ArrayNode) || e.is_a?(Prism::HashNode) || e.is_a?(Prism::InterpolatedStringNode) || e.is_a?(Prism::RangeNode)
      return never?(e.body.body[0]) if e.is_a?(Prism::ParenthesesNode) && e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1

      e.is_a?(Prism::ConstantReadNode) && (CORE_NAMES.include?(e.name) || e.name == :ARGV || spaces.key?(e.name) && !@records.key?(e.name)) ||
        e.is_a?(Prism::CallNode) && %i[size length to_s inspect message lines name to_i args].include?(e.name)
    end

    # クラスが、呼び出しの受け手のほかの値になるか
    def classes_flow?
      return @flow unless @flow.nil?

      @flow = @nodes.of(Prism::ConstantReadNode, Prism::SelfNode, Prism::CallNode).any? do |n|
        up = @parent[n]
        next false if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) || up.is_a?(Prism::SingletonClassNode) || up.is_a?(Prism::ClassNode) || up.is_a?(Prism::DefNode)

        n.is_a?(Prism::ConstantReadNode) ? @records.key?(n.name) : n.is_a?(Prism::SelfNode) ? !enclosing(n, *HOMES).nil? : n.name == :class
      end
    end

    HOMES = [Prism::ClassNode, Prism::SingletonClassNode, Prism::BlockNode].freeze

    # `[]`・`new` の別名
    def aliases
      @aliases ||= @records.each_value.flat_map { |r| r.openings.flat_map { |o| singles(o).flat_map { |c| body_of(c).filter_map { |s| (p = pair(s)) && SOURCES.include?(p[1]) ? p[0] : nil } } } }.uniq
    end

    def pair(s)
      names = case s
              when Prism::AliasMethodNode then [s.new_name, s.old_name]
              when Prism::CallNode then s.name == :alias_method && s.receiver.nil? && s.block.nil? ? arguments(s) : nil
              end
      names.map { _1.unescaped.to_sym } if names&.size == 2 && names.all? { |x| x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode) }
    end

    # 作る呼び出しの引数の数。合わないときの例外の文は、書き換えると変わる
    def made(n)
      as = arguments(n)
      raise GiveUp if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) } || n.block.is_a?(Prism::BlockArgumentNode)

      rs = receivers(n)
      return if rs.empty?
      raise GiveUp if n.block && n.name != :instance_exec

      if as.last.is_a?(Prism::KeywordHashNode)
        keys = as.size == 1 && as[0].elements.all? { |e| e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) } ? as[0].elements.map { _1.key.unescaped.to_sym } : raise(GiveUp)
        raise GiveUp unless rs.all? { |r| !r.struct? && r.members == keys } && only_records?(n)
        return @edits[n] = -> { render(n.location.start_offset, as[0].location.start_offset, [n.receiver].compact) + as[0].elements.map { text(_1.value) }.join(", ".b) + render(as[0].location.end_offset, n.location.end_offset, []) }
      end
      return if n.name == :[] && !n.receiver.is_a?(Prism::ConstantReadNode)

      raise GiveUp unless rs.all? { |r| r.struct? ? as.size <= r.members.size : as.size == r.members.size } || defined_name?(n.name)
    end

    # 呼び出し n が作りうる、書き換えるクラス
    def receivers(n)
      r = n.receiver
      return [@records[r.name]].compact if r.is_a?(Prism::ConstantReadNode)
      return [] if r && never?(r)
      # クラスの本体と `class << Row` の中の self は、そのクラスから
      if r.nil? || r.is_a?(Prism::SelfNode)
        home = @records.each_value.find { |x| x.openings.any? { |o| o.location.start_offset < n.location.start_offset && n.location.end_offset < o.location.end_offset } }
        return [home] if home
      end

      @records.values
    end

    # 名前 m を、このファイルの def でも定義するか
    def defined_name?(m) = @nodes.grep(Prism::DefNode).any? { _1.name == m }

    def only_records?(n) = n.receiver.is_a?(Prism::ConstantReadNode) || n.name != :new && !defined_name?(n.name)

    # --- 書き換え ---

    def rewrite(r)
      @edits[r.write] = -> { definition(r) }
      r.openings.each do |o|
        if o.is_a?(Prism::SingletonClassNode)
          @edits[o] = -> { "class #{r.name}; class << self".b + render(o.expression.location.end_offset, o.location.end_offset, o.compact_child_nodes - [o.expression]) + "; end".b }
        end
        singles(o).each { |c| single_body(r, c) }
        # `def self.[](…)`
        body_of(o).each { |s| rename(r, s) if s.is_a?(Prism::DefNode) && s.receiver }
      end
    end

    def definition(r)
      ms = r.members
      shown = "\"#<#{r.struct? ? "struct" : "data"} #{r.name} #{ms.map { |m| "#{m}=\#{@#{m}.inspect}" }.join(", ")}>\""
      body = r.maker.block
      extra = body && body.body ? "; ".b + render(body.body.location.start_offset, body.body.location.end_offset, [body.body]) : "".b
      lines = body && body.body ? r.maker.slice.b.count("\n") - extra.count("\n") : 0
      list = "; def to_a = [#{ms.map { "@#{_1}" }.join(", ")}]" if r.struct? && code.match?(/\bto_a\b/n)
      "class #{r.name}; attr_#{r.struct? ? "accessor" : "reader"} #{ms.map { ":#{_1}" }.join(", ")}; def initialize(#{r.defaults}); #{ms.map { "@#{_1} = #{_1}" }.join("; ")}; end; " \
        "def inspect = #{shown}; def to_s = #{shown}#{list}; def self.#{AT}(#{r.defaults}) = new(#{ms.join(", ")})".b + extra + "\n".b * lines + "; end".b
    end

    # `class << self` の本体。組み込みの `[]`・`new` を指す別名を、作る def にする。別名は、元のメソッドのいまの可視性を写す
    def single_body(r, c)
      own = {}
      aliased = (@aliased[r.name] ||= [])
      body_of(c).each do |s|
        if (p = pair(s))
          new, old = p
          # `def new = new(…)` は自分を呼び続ける
          raise GiveUp if new == :new

          if SOURCES.include?(old) && !own[old] && !own_before?(r, old, s)
            name = new == :[] ? AT : new
            # もう同じ中身の別名なら、CRuby は何もしない（可視性も変わらない）
            next @edits[s] = -> { "nil" } if aliased.include?(new)

            aliased << new
            vis = "; #{@vis[[r.name, old]]} :#{name}" if @marked
            @edits[s] = -> { "def #{name}(#{r.defaults}) = new(#{r.members.join(", ")})#{vis}" }
          elsif SOURCES.include?(old) || SOURCES.include?(new) then raise GiveUp
          end
        elsif s.is_a?(Prism::DefNode)
          rename(r, s)
          raise GiveUp if aliased.include?(s.name)

          own[s.name] = true
        else mark(r, s)
        end
      end
    end

    MARKS = %i[private protected public].freeze

    # `private :[]` など
    def mark(r, s)
      if s.is_a?(Prism::CallNode) && s.receiver.nil? && MARKS.include?(s.name) && s.block.nil?
        arguments(s).each do |a|
          raise GiveUp if descendants(a).any? { |x| x.is_a?(Prism::DefNode) && SOURCES.include?(x.name) }
          next unless a.respond_to?(:unescaped) && SOURCES.include?(a.unescaped.to_sym)

          @vis[[r.name, a.unescaped.to_sym]] = s.name
          @edits[a] = -> { ":#{AT}" } if a.unescaped == "[]"
        end
      elsif descendants(s).any? { |x| pair(x) || x.is_a?(Prism::DefNode) || (x.is_a?(Prism::SymbolNode) || x.is_a?(Prism::StringNode)) && SOURCES.include?(x.unescaped.b.to_sym) }
        raise GiveUp
      end
    end

    # 文 s より前に、old を自分で定義し直しているか
    def own_before?(r, old, s) = r.openings.any? { |o| descendants(o).any? { |d| d.is_a?(Prism::DefNode) && d.name == old && single?(d) && d.location.start_offset < s.location.start_offset } } || @nodes.grep(Prism::DefNode).any? { |d| d.name == old && d.receiver.is_a?(Prism::ConstantReadNode) && d.receiver.name == r.name }

    def rename(r, d)
      return unless SOURCES.include?(d.name)
      raise GiveUp if d.name == :new && classes_flow?

      @edits[d] = -> { render(d.location.start_offset, d.name_loc.start_offset, [d.receiver].compact) + (d.name == :new ? OWN_NEW : AT).b + render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes - [d.receiver]) }
    end

    # `Row[1]` と、自分で定義し直した `new`
    def call(n)
      r = n.receiver
      return raise(GiveUp) if !n.is_a?(Prism::CallNode) && r.is_a?(Prism::ConstantReadNode) && @records.key?(r.name)
      return unless n.is_a?(Prism::CallNode)

      if n.name == :[] && (k = klass(n))
        raise GiveUp if n.safe_navigation?

        @edits[n] = -> { "#{k == :self ? "self" : k}.#{AT}(".b + arguments(n).map { text(_1) }.join(", ".b) + ")".b }
      elsif n.name == :new && (k = klass(n))
        rec = k == :self ? home(n) : @records[k]
        return unless rec&.own_new
        raise GiveUp if n.location.start_offset < rec.own_new.location.start_offset && enclosing(n, Prism::DefNode).nil?

        @edits[n] = -> { render(n.location.start_offset, n.message_loc.start_offset, [r].compact) + OWN_NEW.b + render(n.message_loc.end_offset, n.location.end_offset, n.compact_child_nodes - [r]) }
      end
    end

    # 呼び出し n の受け手が、書き換えるクラスか、そのクラスの関数の self か
    def klass(n)
      return (n.receiver.name if @records.key?(n.receiver.name)) if n.receiver.is_a?(Prism::ConstantReadNode)
      return nil unless n.receiver.is_a?(Prism::SelfNode) || n.receiver.nil? && n.name == :new

      d = enclosing(n, Prism::DefNode)
      :self if d && single?(d) && home(n)
    end

    def home(n) = @records.each_value.find { |r| r.openings.any? { |o| descendants(o).any? { _1.equal?(n) } } }
  end
end
