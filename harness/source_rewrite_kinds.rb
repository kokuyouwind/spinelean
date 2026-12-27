# frozen_string_literal: true

require_relative "source_rewrite_dispatch"

module SourceRewrite
  # クラスを変数や式で渡す `x.is_a?(k)`・`x.instance_of?(k)` と、`x.is_a?(Class)`・`x.is_a?(Module)`
  # （docs/decisions/2026-12-27-reflection-calls.md）。
  #
  #   x.is_a?(k)          __sr_is_kind(x, k)      k がクラスでもモジュールでもなければ TypeError、ほかは k === x（k が Class か Module なら、x.class で答える）
  #   x.instance_of?(k)   __sr_is_exact(x, k)     同じように、ほかは x.class == k
  #   x.is_a?(Class)      __sr_is_class(x)    x.class == Class
  #
  # is_a?・class・=== などをこのファイルが定義していれば、書き換えない。
  class KindPass < Pass
    include Prelude

    # この段と ClassTextPass が足した関数か。ModuleValuePass は、中の Class・Module をそのまま読む
    def self.added?(name) = name.to_s.match?(/\A#{PREFIX}(?:is_(?:class|module|kind|exact)|class_(?:name|to_s|inspect))\z/)

    KINDS = %i[is_a? kind_of?].freeze
    ASKED = [*KINDS, :instance_of?].freeze
    # 定義し直すと、足す関数の答えが変わる名前
    OWN = [*ASKED, :class, :===, :==, :to_s, :name, :include?].freeze
    CHECK = "raise(TypeError, \"class or module required\") unless k.class == Class || k.class == Module"
    ADDED = {
      class: "def #{PREFIX}is_class(x); x.class == Class; end; ",
      module: "def #{PREFIX}is_module(x); x.class == Class || x.class == Module; end; ",
      kind: "def #{PREFIX}is_kind(x, k); #{CHECK}; k == Class ? x.class == Class : k == Module ? x.class == Class || x.class == Module : k === x; end; ",
      exact: "def #{PREFIX}is_exact(x, k); #{CHECK}; x.class == k; end; "
    }.freeze

    private

    def plan
      bare = @nodes.grep(Prism::CallNode).select { |n| bare?(n) }
      asked = @nodes.grep(Prism::CallNode).filter_map { |n| (h = helper(n)) && [n, h] }
      return if asked.empty? && bare.empty? || helpers_redefined? || redefined?

      asked.each { |n, h| @edits[n] = -> { "#{PREFIX}is_#{h}(#{[n.receiver ? text(n.receiver) : "self", *(text(argument(n)) if %i[kind exact].include?(h))].join(", ")})" } }
      (bare - asked.map(&:first)).each { |n| @edits[n] = -> { "self.#{inner(n)}" } }
      prepend_definitions { asked.map(&:last).uniq.map { ADDED[_1] }.join.b } if asked.any?
    end

    # メソッドの中の、受け手のない `instance_of?(C)`
    def bare?(n) = ASKED.include?(n.name) && n.receiver.nil? && n.block.nil? && n.arguments&.arguments&.size == 1 && argument(n).is_a?(Prism::ConstantReadNode) && !enclosing(n, Prism::DefNode).nil?

    def argument(n) = n.arguments.arguments[0]

    # 呼び出し n を置き換える関数。そのままで読める形か、書き換えられない形なら nil
    def helper(n)
      return unless ASKED.include?(n.name) && n.block.nil? && !n.safe_navigation? && n.arguments&.arguments&.size == 1 && !heredocs_in?(n)

      a = argument(n)
      return if a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode)

      exact = n.name == :instance_of?
      return exact ? :exact : :kind unless a.is_a?(Prism::ConstantReadNode)
      return exact && @nodes.of(Prism::ModuleNode).any? { |m| m.name == a.name } ? :exact : nil if own_constant?(a.name)

      case a.name
      when :Class then exact ? :class : :class
      when :Module then :module unless exact
      when :Comparable, :Enumerable, :Kernel then :exact if exact
      end
    end

    # このファイルが、その名前のクラス・モジュール・定数を作るか
    def own_constant?(name)
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| c.name == name } || @nodes.any? { |x| x.class.name.match?(/::Constant(?:Path)?\w*(?:Write|Target)Node/) && x.respond_to?(:name) && x.name == name }
    end

    # is_a? を持たないオブジェクトがありうるか。`BasicObject` を尋ねるだけのところは除く
    def blank?
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).any? do |c|
        up = @parent[@parent[c]]
        c.name == :BasicObject && !(@parent[c].is_a?(Prism::ArgumentsNode) && up.is_a?(Prism::CallNode) && ASKED.include?(up.name))
      end
    end

    # `class M < Module`・`Class.new(Module)`。そのオブジェクトも、クラスを尋ねる値になる
    def made_modules?
      @nodes.of(Prism::ClassNode).any? { |c| module_class?(c.superclass) } || @nodes.of(Prism::CallNode).any? { |n| n.name == :new && module_class?(n.receiver) && n.receiver.name == :Class && module_class?(n.arguments&.arguments&.first) }
    end

    def module_class?(n) = (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && %i[Module Class].include?(n.name)

    # クラスの側の to_s・name・include? と、どこかの ==・=== などの定義。ふつうのオブジェクトの to_s などは、足す関数が呼ばない
    def redefined?
      return true if blank? || made_modules? || undone?(OWN) || defines_any?(OWN - %i[to_s name include? ==]) || defines_on_object?(OWN)

      @nodes.of(Prism::SingletonClassNode, Prism::ModuleNode, Prism::ClassNode).any? { |c| class_value_body?(c) && descendants(c).any? { |d| d.is_a?(Prism::DefNode) && OWN.include?(d.name) } } ||
        @nodes.of(Prism::ClassNode).any? { |c| %i[String Array].include?(c.name) && descendants(c).any? { |d| d.is_a?(Prism::DefNode) && OWN.include?(d.name) } }
    end
  end
end
