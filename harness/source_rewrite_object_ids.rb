# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_dispatch"
require_relative "source_rewrite_lazy"

module SourceRewrite
  # `object_id`・`__id__`。値は環境で変わるので、同じオブジェクトかを比べる使い方だけを読む（docs/decisions/2026-12-25-small-forms.md）。
  #
  #   a.object_id == b.object_id     (a).equal?(b)
  #   a.object_id.is_a?(Integer)     (a; true)
  #   ids << a.object_id             ids << __sr_object_id(a)
  #
  # `__sr_object_id` は、整数の代わりに、元のオブジェクトを持つ印を返す。印は `equal?` で比べ、数として使ったり表示したりすると、意味論の対象外になる。
  # nil・true・false と、62 ビットに収まる Integer の番号は決まっているので、そのまま整数にする。
  class ObjectIdPass < Pass
    include Prelude
    include DefinedNames

    NAMES = %i[object_id __id__].freeze
    CLASS = "ObjectId#{PREFIX[..-2]}"
    FIXED = { Prism::NilNode => nil.object_id, Prism::TrueNode => true.object_id, Prism::FalseNode => false.object_id }.freeze
    # 印が Integer でないことを見せる書き方
    SHOWN = /\b(?:respond_to\?|instance_of\?|frozen\?|Marshal|ObjectSpace|_id2ref|WeakRef|JSON|integer\?|method_missing)(?!\w)|\b(?:Integer|Float|Rational|Complex|String|Array|format|sprintf|printf)\s*\(|:equal\?|\bcompare_by_identity\b|\.\s*hash\b/n
    NUMBERS = %i[Integer Numeric Comparable].freeze
    # Integer にあって、ほかのオブジェクトにないメソッド。受け手か演算の相手が印なら、意味論の対象外にする
    OWN = ((Integer.instance_methods - Object.instance_methods) + %i[<=>]).to_h { [_1, true] }.freeze
    OPERATOR_WRITES = [Prism::LocalVariableOperatorWriteNode, Prism::InstanceVariableOperatorWriteNode, Prism::GlobalVariableOperatorWriteNode].freeze

    private

    def plan
      ids = @nodes.grep(Prism::CallNode).select { |n| id?(n) }
      passed = @nodes.grep(Prism::BlockArgumentNode).select { |n| n.expression.is_a?(Prism::SymbolNode) && NAMES.include?(n.expression.unescaped.to_sym) }
      return if (ids.empty? && passed.empty?) || helpers_redefined? || code.match?(/\bBasicObject\b|\brefine\b/n)
      return if defined_names.intersect?([*NAMES, :equal?]) || ids.any? { heredocs_in?(_1) }
      # レシーバのない `object_id` は書き換えないので、印と比べられない
      return if @nodes.grep(Prism::CallNode).any? { |n| n.receiver.nil? && NAMES.include?(n.name) }

      done = {}.compare_by_identity
      ids.each { |n| done[n] = true if direct(n) }
      rest = ids.reject { |n| done[n] || @direct&.key?(n) }
      marks(rest, passed) unless rest.empty? && passed.empty?
      literals
    rescue GiveUp
      @edits.clear
    end

    def id?(n) = n.is_a?(Prism::CallNode) && NAMES.include?(n.name) && n.receiver && n.arguments.nil? && n.block.nil? && !n.safe_navigation?

    # 番号そのものを使わない形
    def direct(n)
      if (v = fixed(n.receiver))
        @edits[n] = -> { v.to_s }
        return true
      end
      up = @parent[n]
      up = @parent[up] if up.is_a?(Prism::ArgumentsNode) && up.arguments.size == 1
      return false unless up.is_a?(Prism::CallNode) && !up.safe_navigation? && up.block.nil?

      other = up.arguments&.arguments&.first
      if %i[== != equal? eql?].include?(up.name) && id?(up.receiver) && id?(other) && fixed(up.receiver.receiver).nil? && fixed(other.receiver).nil?
        (@direct ||= {}.compare_by_identity)[up.receiver] = @direct[other] = true
        @edits[up] = -> { "(#{"!" if up.name == :!=}(#{text(up.receiver.receiver)}).equal?(#{text(other.receiver)}))" }
      elsif up.receiver.equal?(n) && %i[is_a? kind_of? instance_of?].include?(up.name) && other.is_a?(Prism::ConstantReadNode)
        @edits[up] = -> { "(#{text(n.receiver)}; #{Integer.ancestors.map(&:name).include?(other.name.to_s) && (up.name != :instance_of? || other.name == :Integer)})" }
      elsif up.receiver.equal?(n) && up.name == :class && other.nil?
        @edits[up] = -> { "(#{text(n.receiver)}; Integer)" }
      else return false
      end
      true
    end

    # 書いたままで番号が決まる受け手
    def fixed(r)
      return FIXED[r.class] if FIXED.key?(r.class)

      r.is_a?(Prism::IntegerNode) && r.value.bit_length < 62 ? r.value * 2 + 1 : nil
    end

    # 残りの番号を印にする
    def marks(ids, passed)
      raise GiveUp if code.match?(SHOWN)

      ids.each { |n| @edits[n] = -> { "#{PREFIX}object_id(#{text(n.receiver)})" } }
      passed.each { |n| @edits[n] = -> { (x = temp) && "{ |#{x}| #{PREFIX}object_id(#{x}) }" } }
      passed.each do |n|
        c = @parent[n]
        raise GiveUp unless c.is_a?(Prism::CallNode) && c.arguments.nil?
        next unless c.closing_loc

        @edits.delete(n)
        @edits[c] = -> { (x = temp) && "#{render(c.location.start_offset, c.opening_loc.start_offset, [c.receiver].compact)} { |#{x}| #{PREFIX}object_id(#{x}) }" }
      end
      asks
      numbers
      prepend_definitions do
        "class #{CLASS}; def initialize(x); @#{PREFIX}x = x; end; attr_reader :#{PREFIX}x; def hash = 0; def ==(o) = eql?(o); " \
          "def inspect = #{PREFIX}out_of_model(\"an object_id shown as a String\"); def eql?(o); return @#{PREFIX}x.equal?(o.#{PREFIX}x) if o.is_a?(#{CLASS}); return false if !o.is_a?(Integer) || o % 8 != 0; #{PREFIX}out_of_model(\"an object_id compared with an Integer\"); end; end; " \
          "def #{PREFIX}object_id(x); return #{nil.object_id} if x.nil?; return #{true.object_id} if x.is_a?(TrueClass); return #{false.object_id} if x.is_a?(FalseClass); " \
          "return x * 2 + 1 if x.is_a?(Integer) && x < 4611686018427387904 && x >= -4611686018427387904; #{CLASS}.new(x); end; " \
          "def #{PREFIX}plain(x); #{PREFIX}out_of_model(\"an object_id used as a number\") if x.is_a?(#{CLASS}); x; end; " \
          "#{"def #{PREFIX}shown(x); x.each { |y| #{PREFIX}shown(y) } if x.is_a?(Array); #{PREFIX}plain(x); end; " if @shown}#{"def #{PREFIX}id_number(x) = x.is_a?(Integer) || x.is_a?(#{CLASS}); " if @asked}#{"def #{PREFIX}id_class(x) = x.is_a?(#{CLASS}) ? Integer : x.class; " if @classes}"
      end
    end

    def numbers
      raise GiveUp if @nodes.of(Prism::BlockArgumentNode, Prism::IndexOperatorWriteNode, Prism::CallOperatorWriteNode).any? { |n| (n.is_a?(Prism::BlockArgumentNode) && n.expression.is_a?(Prism::SymbolNode) && OWN.key?(n.expression.unescaped.to_sym)) || n.is_a?(Prism::IndexOperatorWriteNode) || n.is_a?(Prism::CallOperatorWriteNode) }

      @nodes.each do |n|
        if n.is_a?(Prism::CallNode) && OUTPUTS.include?(n.name)
          raise GiveUp if n.name == :display || n.arguments&.arguments&.any?(Prism::SplatNode)

          n.arguments&.arguments&.each { |x| wrap(x, :shown) unless [Prism::StringNode, Prism::InterpolatedStringNode].any? { |k| x.is_a?(k) } || constant?(x) }
        elsif n.is_a?(Prism::CallNode) && OWN.key?(n.name) && n.receiver
          [n.receiver, *(n.arguments&.arguments if n.arguments&.arguments&.size == 1 && !n.name.match?(/\A\w|\[\]|<</))].each { |x| plain(x) }
        elsif OPERATOR_WRITES.any? { n.is_a?(_1) }
          plain(n.value)
          @edits[n] = -> { "(#{PREFIX}plain(#{n.name}); #{inner(n)})" }
        end
      end
    end

    # x の値が印なら止める。値が印でないと文面からわかるものは、そのまま
    def plain(x)
      return if constant?(x) || PLAIN.any? { x.is_a?(_1) } || (x.is_a?(Prism::CallNode) && (x.receiver.nil? ? KERNEL.include?(x.name) : OWN.key?(x.name) && x.name != :[]))

      wrap(x, :plain)
    end

    def wrap(x, name)
      @shown ||= name == :shown
      was = @edits[x]
      @edits[x] = -> { "#{PREFIX}#{name}(#{was ? instance_exec(&was) : inner(x)})" }
    end

    PLAIN = [Prism::ArrayNode, Prism::HashNode, Prism::InterpolatedStringNode, Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::SplatNode, Prism::BlockArgumentNode, Prism::SelfNode].freeze
    KERNEL = %i[rand].freeze
    OUTPUTS = %i[puts print putc write display].freeze
    private_constant :PLAIN, :KERNEL, :OUTPUTS

    # クラスを聞く書き方では、印を Integer として答える
    def asks
      known = {}.compare_by_identity
      @nodes.grep(Prism::CallNode).each do |n|
        next if @edits[n] || n.receiver.nil? || n.safe_navigation?

        c = n.arguments&.arguments&.first
        if %i[is_a? kind_of?].include?(n.name) && c.is_a?(Prism::ConstantReadNode) && NUMBERS.include?(c.name)
          known[c] = @asked = true
          @edits[n] = -> { c.name == :Integer ? "#{PREFIX}id_number(#{text(n.receiver)})" : raise(GiveUp) }
        elsif n.name == :equal? && c && !c.is_a?(Prism::SplatNode) && !n.receiver.is_a?(Prism::SelfNode)
          # 番号は Integer なので、同じ番号なら `equal?` も真になる
          @edits[n] = -> { (x = temp) && "((#{x} = #{text(n.receiver)}).is_a?(#{CLASS}) ? #{x} == (#{text(c)}) : #{x}.equal?(#{text(c)}))" }
        elsif n.name == :class && c.nil? && !n.receiver.is_a?(Prism::SelfNode)
          @classes = true
          @edits[n] = -> { "#{PREFIX}id_class(#{text(n.receiver)})" }
        end
      end
      raise GiveUp if @nodes.grep(Prism::ConstantReadNode).any? { |n| NUMBERS.include?(n.name) && !known[n] && !receiver_of_direct?(n) }
    end

    def receiver_of_direct?(n) = (up = @parent[@parent[n]]).is_a?(Prism::CallNode) && !@edits[up].nil?

    # 文字列リテラルは、評価するたびに新しいオブジェクトになる（`# frozen_string_literal: true` がなければ）。意味論が見分けられるように `+"…"` にする
    def literals
      return if @src.match?(/\A(?:#.*\n)*#.*frozen[_-]string[_-]literal:\s*true/n)

      # リテラルの文字列に `+` を付けると別のオブジェクトになるが、`+"…"` にした後では同じものになる
      raise GiveUp if @nodes.of(Prism::CallNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::CallNode) && n.name == :+@ && n.receiver && ![Prism::StringNode, Prism::InterpolatedStringNode, Prism::IntegerNode].any? { |k| (n.receiver.is_a?(Prism::ParenthesesNode) ? n.receiver.body&.body&.first : n.receiver).is_a?(k) }) || (n.is_a?(Prism::SymbolNode) && n.unescaped == "+@") }

      @nodes.grep(Prism::StringNode).each do |n|
        next unless n.is_a?(Prism::StringNode) && !heredoc?(n) && n.opening_loc && !@edits[n]

        up = @parent[n]
        kept = up.is_a?(Prism::LocalVariableWriteNode) || up.is_a?(Prism::InstanceVariableWriteNode) || (up.is_a?(Prism::ArrayNode) && up.opening_loc&.slice == "[") || (up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && NAMES.include?(up.name))
        @edits[n] = -> { "(+#{inner(n)})" } if kept
      end
    end
  end
end
