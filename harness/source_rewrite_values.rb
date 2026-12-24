# frozen_string_literal: true

module SourceRewrite
  # `Object.new` を、空のクラスのオブジェクトにする。クラスの名前が見えるところ（`x.class`・`p x`・例外の message など）は Object に戻す
  # （docs/decisions/2026-12-24-module-body.md）。
  class ObjectPass < Pass
    include Prelude
    include ShownNames

    NAME = "Object#{PREFIX}new"
    # 祖先・クラスの中身・特異メソッドを見せるもの、クラスの名前をほかの形で見せるもの
    REFLECTION = /\b(?:singleton_class|singleton_methods|define_singleton_method|singleton_method|extend|class_eval|class_exec|ancestors|superclass|instance_methods|instance_method|methods|public_methods|source_location|method_missing|respond_to_missing\?|instance_of\?|prepend|undef_method|remove_method|undef|Marshal|super_method|Ractor|ObjectSpace|full_message|detailed_message|backtrace|warn|subclasses)(?!\w)|class\s*<<\s*(?!self\b)/n

    private

    def plan
      news = @nodes.select { |n| object_new?(n) }
      return if news.empty? || helpers_redefined? || @root.statements.body.empty? || code.match?(REFLECTION)
      # Object そのものを値として使うと、`x.class == Object` などが変わる
      return if @nodes.any? { |n| object?(n) && !hidden?(n) } || @nodes.any? { |n| n.is_a?(Prism::ClassNode) && %i[Object BasicObject].include?(n.name) }

      news.each { |n| @edits[n] = -> { "#{NAME}.new" } }
      names
      prepend_definitions { "class #{NAME}; attr_writer :#{PREFIX}w; end;" }
    rescue GiveUp
      @edits.clear
    end

    def object?(n) = n.is_a?(Prism::ConstantReadNode) && n.name == :Object

    def object_new?(n) = n.is_a?(Prism::CallNode) && n.name == :new && object?(n.receiver) && n.arguments.nil? && n.block.nil? && !n.safe_navigation?

    # Object が、`Object.new`・`x.is_a?(Object)`・`Object === x`・`when Object`・`class C < Object` のどれかか
    def hidden?(n)
      up = @parent[n]
      case up
      when Prism::CallNode then up.receiver.equal?(n) && (object_new?(up) || up.name == :===)
      when Prism::ArgumentsNode then @parent[up].is_a?(Prism::CallNode) && %i[is_a? kind_of?].include?(@parent[up].name)
      when Prism::WhenNode, Prism::InNode then true
      when Prism::ClassNode then up.superclass.equal?(n)
      else false
      end
    end

    # 名前の変わったクラスを定数で書くところはない
    def class_value?(_) = false

    # オブジェクトそのものの表示は番地が出るので、意味論の対象外で止まる。クラスの値か例外を表示しうるときだけ直す
    def show_p(n)
      @classes = @nodes.any? { |x| x.is_a?(Prism::CallNode) && x.name == :class } if @classes.nil?
      super if @classes || descendants(n).any? { |x| rescue_variable?(x) || (x.is_a?(Prism::GlobalVariableReadNode) && x.name == :$!) }
    end

    def back = ".gsub(\"#{NAME}\", \"Object\")"
  end

  # Regexp の関数を、`Regexp.new` と `$~` で書く（docs/decisions/2026-12-24-module-body.md）。`Regexp.new` は harness/ast_regexp.rb が読む。
  #
  #   Regexp.last_match(1)       $1
  #   Regexp.escape(s)           __sr_re_escape(s)
  #   Regexp.union("a", /b/)     Regexp.new(__sr_re_union(["a", /b/]))
  class RegexpPass < Pass
    include Prelude

    ESCAPE = <<~'RUBY'.lines.map(&:strip).join("; ").freeze
      s = x.is_a?(Symbol) ? x.to_s : x
      s.is_a?(String) || __sr_out_of_model("Regexp.escape of a value other than a String or a Symbol")
      s.chars.map { |c| "[]{}()|-*.\\?+^$#".include?(c) ? "\\" + c : c == " " ? "\\ " : c == "\n" ? "\\n" : c == "\t" ? "\\t" : c == "\r" ? "\\r" : c == "\f" ? "\\f" : c == "\v" ? "\\v" : c }.join
    RUBY
    UNION = <<~'RUBY'.lines.map(&:strip).join("; ").freeze
      ys = xs.size == 1 && xs[0].is_a?(Array) ? xs[0] : xs
      ys.any? { |y| !y.is_a?(String) && !y.is_a?(Symbol) } && __sr_out_of_model("Regexp.union of a value other than a String or a Symbol")
      ys.empty? ? "(?!)" : ys.map { |y| __sr_re_escape(y) }.join("|")
    RUBY
    USES = %i[is_a? to_s chars map include? == + join any? size [] empty?].freeze

    private

    def plan
      calls = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && n.receiver.name == :Regexp && !n.safe_navigation? && !heredocs_in?(n) }
      return if calls.empty? || @nodes.any? { |n| (n.is_a?(Prism::ClassNode) && n.name == :Regexp) || (n.is_a?(Prism::DefNode) && !n.receiver.nil? && n.receiver.slice == "Regexp") }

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
        return unless plain_builtins?

        @union = true
        @edits[n] = -> { "Regexp.new(#{PREFIX}re_union([#{as.map { |a| text(a) }.join(", ")}]))" }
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
