# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # `instance_exec`・`instance_eval` を自分で定義するクラスのあるファイル（docs/decisions/2026-12-27-runtime-calls.md）。
  #
  #   class C; def instance_exec(&b) = b.call; end
  #   o.instance_exec(1) { … }        __sr_instance_exec_of(o, 1) { … }
  #
  # 定義の名前を変え、動かすときに受け手のクラスで分ける。
  class OwnExecPass < Pass
    include Prelude

    NAMES = %i[instance_exec instance_eval].freeze
    REFLECTS = %i[send __send__ public_send method public_method instance_method respond_to? define_method alias_method].freeze

    # そのまま読めても、動かすと止まるファイルか（harness/ast.rb の read_first）
    def self.better?(source) = source.b.match?(/\bdef\s+instance_(?:exec|eval)\b/n)

    private

    def plan
      @nodes.grep(Prism::DefNode).select { |d| NAMES.include?(d.name) }.group_by(&:name).each { |name, ds| own(name, ds) }
    end

    def own(name, ds)
      return if helpers_redefined?

      classes = ds.map { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::DefNode, Prism::BlockNode) }
      return unless ds.zip(classes).all? { |d, c| d.receiver.nil? && c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode) && !CORE_NAMES.include?(c.name) && enclosing(c, Prism::ClassNode, Prism::ModuleNode, Prism::DefNode, Prism::BlockNode, Prism::SingletonClassNode).nil? }
      # 名前を値として使うもの（送る名前が文面からわからないものも）と、private なもの、受け手を書かない呼び出し、super
      return if @nodes.of(Prism::SymbolNode, Prism::StringNode).any? { |n| n.unescaped == name.to_s }
      return if @nodes.grep(Prism::CallNode).any? { |n| REFLECTS.include?(n.name) && !name_literal?(n.arguments&.arguments&.first) }
      # メソッドの名前を読むもの（`__method__`・`instance_methods` など）と、クラスができる途中に自分のコードを動かすフックも
      return if code.match?(/\b(?:private|protected|__method__|__callee__|binding|caller(?:_locations)?|(?:\w+_)?methods|inherited|included|extended|prepended|method_added|const_missing)\b/n)
      return unless defined_first?(classes)
      return unless ds.zip(classes).all? { |d, c| builtin_supers?(d, c) }

      calls = @nodes.grep(Prism::CallNode).select { |n| n.name == name }
      return if calls.any? { |n| n.receiver.nil? || n.safe_navigation? || heredocs_in?(n) || (name == :instance_eval && n.arguments) || n.arguments&.arguments.to_a.any? { |a| a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::ForwardingArgumentsNode) } }

      ds.each { |d| rewrite_supers(d, name) }
      mine = "#{PREFIX}own_#{name}"
      ds.each { |d| @edits[d] = -> { inner(d).sub(/(def\s+)#{name}\b/n) { "#{$1}#{mine}" } } }
      calls.each do |n|
        as = [n.receiver, *n.arguments&.arguments]
        block = n.block
        @edits[n] = lambda do
          args = [*as, *(block if block.is_a?(Prism::BlockArgumentNode))].map { text(_1) }.join(", ")
          "#{PREFIX}#{name}_of(#{args})#{" #{text(block)}" if block.is_a?(Prism::BlockNode)}"
        end
      end
      which = classes.map(&:name).uniq.map { |c| "o.is_a?(#{c})" }.join(" || ")
      prepend_definitions { "def #{PREFIX}#{name}_of(o, *a, &b); #{which} ? o.#{mine}(*a, &b) : o.#{name}(#{"*a, " if name == :instance_exec}&b); end;" }
    end

    # クラスの文の中で受け手なしに呼んでも、メソッドの本体を動かさないもの
    QUIET = %i[attr_reader attr_writer attr_accessor attr include extend prepend require require_relative].freeze

    # 定義がそろう前に、呼び出しを動かさないか（分けるときに見るクラスが、まだないかもしれない）
    def defined_first?(classes)
      last = classes.map { _1.location.end_offset }.max
      @nodes.of(Prism::CallNode, Prism::SuperNode, Prism::ForwardingSuperNode).none? do |n|
        n.location.start_offset < last && !(n.is_a?(Prism::CallNode) && n.receiver.nil? && QUIET.include?(n.name)) && enclosing(n, Prism::DefNode).nil?
      end
    end

    # 上のクラスのない（開き直す前の `class C < P` も見る）クラスの `super` は、組み込みのメソッドを呼ぶ。名前を変えた後なら `self.instance_exec` と書ける
    def builtin_supers?(d, c)
      supers = supers_of(d)
      return true if supers.empty?
      return false if @nodes.grep(Prism::ClassNode).any? { |k| k.superclass && k.constant_path.slice == c.constant_path.slice } || code.match?(/\b(?:include|prepend|extend)\b/n) || supers.any? { |x| enclosing(x, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode) != d || heredocs_in?(x) }

      (passed_parameters(d.parameters) || supers.none?(Prism::ForwardingSuperNode)) && supers.none? { |x| x.block.nil? && d.parameters&.block.nil? }
    end

    def supers_of(d) = descendants(d).select { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }

    def rewrite_supers(d, name)
      passed = passed_parameters(d.parameters)
      block = d.parameters&.block&.name
      supers_of(d).each do |x|
        own = x.block
        @edits[x] = lambda do
          args = x.is_a?(Prism::SuperNode) ? x.arguments&.arguments.to_a.map { text(_1) } : passed.dup
          args << (own.is_a?(Prism::BlockArgumentNode) ? text(own) : "&#{block}") unless own.is_a?(Prism::BlockNode)
          "self.#{name}(#{args.join(", ")})#{" #{text(own)}" if own.is_a?(Prism::BlockNode)}"
        end
      end
    end

    # 引数のない `super` が渡す引数。書けなければ nil
    def passed_parameters(ps)
      return [] if ps.nil?
      return nil unless ps.keywords.empty? && ps.keyword_rest.nil? && ps.posts.empty? && ps.requireds.all?(Prism::RequiredParameterNode)
      return nil if ps.rest && ps.rest.name.nil?

      [*ps.requireds, *ps.optionals].map { |q| q.name.to_s } + (ps.rest ? ["*#{ps.rest.name}"] : [])
    end
  end
end
