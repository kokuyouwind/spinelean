# frozen_string_literal: true

module SourceRewrite
  # `Object.new` を、空のクラスのオブジェクトにする（docs/decisions/2026-12-24-respond-to.md）。
  #
  #   o = Object.new; p o.class      class Object__sr_new; end; o = Object__sr_new.new; p __sr_object_class(o.class)
  #
  # `x.class` は、そのクラスなら Object に戻すので、クラスの値から名前は見えない。名前が見えるのは例外の message だけで、そこは文字列を直す。
  # オブジェクトそのものの表示には、番地が出る inspect を足す（AddressText）。
  class ObjectPass < Pass
    include Prelude
    include ShownNames
    include AddressText

    NAME = "Object#{PREFIX}new"
    CLASS_OF = "#{PREFIX}object_class"
    # 特異メソッドやメソッドの一覧を見せるもの、クラスの名前をほかの形で見せるもの（組み込みの private のメソッドの Method は、受け手のクラスの名前を見せる）
    REFLECTION = /\bmethod\s*\(?\s*:(?:initialize|respond_to_missing)|\b(?:define_singleton_method|singleton_method|class_exec|public_methods|source_location|undef|Marshal|super_method|Ractor|ObjectSpace|full_message|detailed_message|backtrace|subclasses)(?!\w)|class\s*<<(?!\s*self\b)/n
    # 受け手（本体に書いたものは self）がこのファイルのクラスか `x.class` なら、Object.new の値とは関係のないもの
    OF_CLASS = %i[extend class_eval ancestors superclass instance_methods instance_method methods singleton_methods singleton_class prepend undef_method remove_method].freeze
    # 書き換えた文面が呼ぶメソッド
    CALLED = %i[puts inspect gsub each size [] to_s class ==].freeze

    private

    def plan
      news = @nodes.grep(Prism::CallNode).select { |n| object_new?(n) }
      return if news.empty? || @root.statements.body.empty? || code.match?(REFLECTION)
      return if @nodes.of(Prism::DefNode, Prism::SymbolNode, Prism::CallNode, Prism::ClassNode).any? { |n| called?(n) || symbol_class?(n) || (n.is_a?(Prism::CallNode) && OF_CLASS.include?(n.name) && !of_class?(n)) || (n.is_a?(Prism::ClassNode) && %i[Object BasicObject].include?(n.name)) || mixed_in?(n) }

      news.each { |n| @edits[n] = -> { "#{NAME}.new" } }
      @nodes.each do |n|
        if instance_of_object?(n) then @edits[n] = -> { NAME }
        elsif class_call?(n) then @edits[n] = -> { "#{CLASS_OF}(#{inner(n)})" }
        elsif n.is_a?(Prism::BlockArgumentNode) && class_symbol?(n.expression)
          c = @parent[n]
          raise GiveUp unless c.is_a?(Prism::CallNode) && c.block.equal?(n) && %i[map collect group_by each sort_by min_by max_by uniq filter_map flat_map to_h sum count tally_by partition].include?(c.name) && c.arguments.nil? && c.receiver && !pairs?(c.receiver)

          v = temp
          @edits[c] = -> { "#{text(c.receiver)}#{c.call_operator}#{c.name} { |#{v}| #{CLASS_OF}(#{v}.class) }" }
        end
      end
      names
      shown = address_inspect(:Object, ivars: false)
      asked = @nodes.of(Prism::CallNode, Prism::BlockArgumentNode).any? { |n| class_call?(n) || (n.is_a?(Prism::BlockArgumentNode) && class_symbol?(n.expression)) }
      prepend_definitions { "class #{NAME}; attr_writer :#{PREFIX}w;#{shown} end;#{" def #{CLASS_OF}(k); #{same_class("k", NAME)} ? Object : k; end;" if asked}" }
    rescue GiveUp
      @edits.clear
    end

    # ブロックに値を2つ渡す Enumerator。`&:class` は2つめを class の引数にして、ArgumentError になる
    def pairs?(r) = r.is_a?(Prism::CallNode) && r.name.match?(/with_index|with_object|each_pair|\Achunk_while\z|\Aslice_when\z|\Aeach_entry\z|\A(?:to_enum|enum_for)\z/)

    # `Object.include(M)`。M のメソッドの中の super が、足したクラスの名前を見せうる
    def mixed_in?(n) = n.is_a?(Prism::CallNode) && %i[include prepend].include?(n.name) && (object?(n.receiver) || (n.receiver.is_a?(Prism::ConstantReadNode) && %i[Kernel BasicObject].include?(n.receiver.name)))

    def object?(n) = n.is_a?(Prism::ConstantReadNode) && n.name == :Object

    def object_new?(n) = n.is_a?(Prism::CallNode) && n.name == :new && object?(n.receiver) && n.arguments.nil? && n.block.nil? && !n.safe_navigation?

    # 書き換えた文面が呼ぶメソッドの、組み込みのクラスやトップレベルでの定義し直し
    def called?(n) = n.is_a?(Prism::DefNode) && CALLED.include?(n.name) && ((c = enclosing(n, Prism::ClassNode, Prism::ModuleNode)).nil? || CORE_NAMES.include?(c.name))

    # Object.new の値のクラスを尋ねうる `x.class`。クラスの関数や new を呼ぶだけなら、そのままでよい。`name` などは、
    # インスタンスのメソッドとして定義してあっても、クラスの名前を見せる
    def class_call?(n)
      return false unless n.is_a?(Prism::CallNode) && n.name == :class && n.receiver && !own_self?(n.receiver) && n.arguments.nil? && n.block.nil?

      up = @parent[n]
      !(up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && (up.name == :new || @nodes.grep(Prism::DefNode).any? { |d| d.name == up.name && enclosing(d, Prism::ClassNode, Prism::ModuleNode) && (d.receiver || enclosing(d, Prism::SingletonClassNode) || !Class.method_defined?(d.name)) }))
    end

    # クラスの def に直に書いた self は、Object.new の値にならない。ブロックの self は instance_exec で、トップレベルの def の self は
    # `o.instance_eval { helper }` などで、Object.new の値になりうる
    def own_self?(n)
      return false unless n.is_a?(Prism::SelfNode) && (d = enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)).is_a?(Prism::DefNode)

      enclosing(d, Prism::ClassNode, Prism::ModuleNode).is_a?(Prism::ClassNode)
    end

    def class_symbol?(n) = n.is_a?(Prism::SymbolNode) && n.unescaped == "class"

    # `:class` を、`&:class` のほかで使うところ（`o.send(:class)` など）
    def symbol_class?(n) = class_symbol?(n) && !@parent[n].is_a?(Prism::BlockArgumentNode)

    def of_class?(n)
      r = n.receiver
      return enclosing(n, Prism::DefNode).nil? && !enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil? if r.nil? || r.is_a?(Prism::SelfNode)
      return true if class_call?(r)

      r.is_a?(Prism::ConstantReadNode) && !%i[Object BasicObject].include?(r.name) && (CORE_NAMES.include?(r.name) || @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |k| (k.is_a?(Prism::ClassNode) || k.is_a?(Prism::ModuleNode)) && k.name == r.name })
    end

    # `x.instance_of?(Object)` の Object。書き換えた後は、Object だけの値は main のほかにない
    def instance_of_object?(n)
      return false unless object?(n) && (up = @parent[n]).is_a?(Prism::ArgumentsNode) && up.arguments.size == 1

      c = @parent[up]
      return false unless c.is_a?(Prism::CallNode) && c.name == :instance_of?
      raise GiveUp if c.receiver.nil? || c.receiver.is_a?(Prism::SelfNode) || @nodes.grep(Prism::DefNode).any? { |d| d.name == :instance_of? } || code.match?(/\bObject#{PREFIX}\d/n)

      true
    end

    # 名前の変わったクラスは、値としては見えない
    def class_value?(_) = false

    def show_call(n, own) = n.name == :class ? nil : super

    # 名前が見える文字列は、例外の message だけ
    def name_call(n, own) = n.name == :message || rescue_variable?(n.receiver) || (n.receiver.is_a?(Prism::GlobalVariableReadNode) && n.receiver.name == :$!) ? super : nil

    # 例外を表示しうるときだけ直す
    def show_p(n)
      super if descendants(n).any? { |x| rescue_variable?(x) || (x.is_a?(Prism::GlobalVariableReadNode) && x.name == :$!) }
    end

    def back = ".gsub(\"#{NAME}\", \"Object\")"
  end

  # Regexp の関数を、`Regexp.new` と `$~` で書く（docs/decisions/2026-12-24-module-body.md）。`Regexp.new` は harness/ast_regexp.rb が読む。
  #
  #   Regexp.last_match(1)       $1
  #   Regexp.escape(s)           __sr_re_escape(s)
  #   Regexp.union("a", /b/)     __sr_re_union(["a", /b/])
  class RegexpPass < Pass
    include Prelude

    ESCAPE = <<~'RUBY'.lines.map(&:strip).join("; ").freeze
      s = x.is_a?(Symbol) ? x.to_s : x
      s.is_a?(String) || __sr_out_of_model("Regexp.escape of a value other than a String or a Symbol")
      s.chars.map { |c| "[]{}()|-*.\\?+^$#".dup.include?(c) ? "\\" + c : c == " " ? "\\ " : c == "\n" ? "\\n" : c == "\t" ? "\\t" : c == "\r" ? "\\r" : c == "\f" ? "\\f" : c == "\v" ? "\\v" : c }.join
    RUBY
    # 1つなら Regexp はそのもの、String と Symbol は中身を写したもの。2つ以上なら Regexp は `to_s`（オプションが付く）、Symbol は TypeError
    UNION = <<~'RUBY'.lines.map(&:strip).join("; ").freeze
      ys = xs.size == 1 && xs[0].is_a?(Array) ? xs[0] : xs
      ys.each { |y| (y.nil? || (ys.size > 1 && y.is_a?(Symbol)) || y == true || y == false || y.is_a?(Integer) || y.is_a?(Float)) && raise(TypeError, "no implicit conversion of #{y.is_a?(Numeric) || y.is_a?(Symbol) ? y.class : y.inspect} into String") }
      ys.any? { |y| !y.is_a?(String) && !y.is_a?(Symbol) && !(Regexp === y) } && __sr_out_of_model("Regexp.union of a value other than a Regexp, a String or a Symbol")
      zs = ys.map { |y| Regexp === y ? y.to_s : __sr_re_escape(y) }
      ys.size == 1 && Regexp === ys[0] ? ys[0] : Regexp.new(ys.empty? ? "(?!)" : zs.join("|"))
    RUBY
    USES = %i[is_a? dup to_s chars map include? == + join any? size [] empty? each].freeze

    private

    def plan
      calls = @nodes.grep(Prism::CallNode).select { |n| n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Regexp && !n.safe_navigation? && !heredocs_in?(n) }
      return if calls.empty? || @nodes.of(Prism::ClassNode, Prism::DefNode).any? { |n| (n.is_a?(Prism::ClassNode) && n.name == :Regexp) || (n.is_a?(Prism::DefNode) && !n.receiver.nil? && n.receiver.slice == "Regexp") }

      calls.each { |n| call(n, n.arguments&.arguments || []) }
      return unless @escape || @union

      prepend_definitions { "def #{PREFIX}re_escape(x); #{ESCAPE}; end;#{" def #{PREFIX}re_union(xs); #{UNION}; end;" if @union}" }
    end

    def call(n, as)
      return if n.block || as.any? { |a| (a.is_a?(Prism::SplatNode) && n.name != :union) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      case n.name
      when :compile then @edits[n] = -> { "Regexp.new(#{as.map { |a| text(a) }.join(", ")})" } if [1, 2].include?(as.size)
      when :last_match then last_match(n, as)
      when :escape, :quote
        return unless as.size == 1 && plain_builtins?

        @escape = true
        @edits[n] = -> { "#{PREFIX}re_escape(#{text(as[0])})" }
      when :union
        # `/…/n` は、ほかの組み合わせで結果の encoding が変わる
        return if !plain_builtins? || @nodes.of(Prism::RegularExpressionNode, Prism::InterpolatedRegularExpressionNode).any? { |x| (x.is_a?(Prism::RegularExpressionNode) || x.is_a?(Prism::InterpolatedRegularExpressionNode)) && x.ascii_8bit? }

        @union = true
        @edits[n] = -> { "#{PREFIX}re_union([#{as.map { |a| text(a) }.join(", ")}])" }
      end
    end

    def last_match(n, as)
      return @edits[n] = -> { "$~" } if as.empty?
      return unless as.size == 1

      a = as[0]
      if a.is_a?(Prism::IntegerNode) && a.value >= 0 then @edits[n] = -> { a.value.zero? ? "$&" : "$#{a.value}" }
      elsif constant?(a) then @edits[n] = -> { "($~ && $~[#{text(a)}])" }
      else @edits[n] = -> { (t = temp) && "(#{t} = (#{text(a)}); $~ && $~[#{t}])" }
      end
    end

    # 足す定義が呼ぶ組み込みのメソッドを、このファイルが定義し直していないか
    def plain_builtins?
      return @plain if defined?(@plain)

      @plain = !helpers_redefined? && @nodes.grep(Prism::DefNode).none? { |d| USES.include?(d.name) && ((c = owner_class(d)).nil? || CORE_NAMES.include?(c.name)) }
    end
  end
end
