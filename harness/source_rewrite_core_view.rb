# frozen_string_literal: true

module SourceRewrite
  # Array・Hash・Range のメソッドを置き換えた def の super が、Enumerable の同じ名前のメソッドに届く形
  # （docs/decisions/2026-12-25-range-walk.md）。CorePass（source_rewrite_core.rb）の一部で、そのメソッドを使う。
  #
  #   class Array; def take(n) = super(n + 1); end
  #     → def __sr_Array_take(__sr_self, n) = Each__sr_core.new(__sr_self).take(n + 1)
  #
  # Each__sr_core は、Enumerable を include して、each を中の値に頼むだけのクラス。
  module CoreView
    VIEW = "Each#{PREFIX}core".freeze
    VIEWED = %i[Array Hash Range].freeze
    # 値を1つずつブロックに渡すもの
    ONE_VALUE = %i[map collect flat_map collect_concat select filter find_all reject filter_map find detect find_index partition group_by sort_by min_by max_by minmax_by take_while drop_while
                   any? all? none? one? count sum tally uniq first take drop include? member? to_a entries each_slice each_cons each_entry].freeze
    TWO_VALUES = %i[inject reduce sort min max minmax each_with_index each_with_object chunk_while slice_when].freeze
    # 受け手を返すもの
    ITSELF = %i[each_slice each_cons each_entry each_with_index].freeze

    private

    def viewed?(m, owner)
      owner.equal?(core(m.klass)) && VIEWED.include?(m.klass) && (ONE_VALUE + TWO_VALUES).include?(m.name) && Enumerable.method_defined?(m.name) && !@groups.key?(:each) && @subs.empty?
    end

    # args は引数の文面の並び、given はブロックの文面（`&b` か `{ … }`）
    def view_text(name, args, given)
      call = "#{VIEW}.new(#{CorePass::SELF}).#{name}#{"(#{args.join(", ")})" if args.any?}"
      text = if given.nil? || !given.start_with?("&") then "#{call}#{" #{given}" if given}"
             else
               f = given.delete_prefix("&")
               raise GiveUp unless f.match?(/\A\w+\z/)

               xs = TWO_VALUES.include?(name) ? "x, y" : "x"
               "(#{f}.nil? ? #{call} : #{call} { |#{xs}| #{f}.call(#{xs}) })"
             end
      ITSELF.include?(name) ? "#{PREFIX}core_viewed(#{text})" : text
    end

    def view_helpers
      return [] unless @viewed

      ["class #{VIEW}; include Enumerable; def initialize(r); @r = r; end; def #{PREFIX}inside = @r; def each; @r.each { |x| yield x }; self; end; end",
       "def #{PREFIX}core_viewed(r) = r.is_a?(#{VIEW}) ? r.#{PREFIX}inside : r"]
    end
  end
end
