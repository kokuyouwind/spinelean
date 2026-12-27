# frozen_string_literal: true

require "prism"
require_relative "source_rewrite_splat"

# クラスやモジュールが定義した `===`（docs/decisions/2026-12-24-array-pack.md）。
module SourceRewrite
  # `def ===(x)` を `def __sr_case_eq(x)` に、`p === v` と `when p` を、p がそのメソッドを持っていれば呼び、持っていなければ元の `===` を呼ぶ
  # `__sr_eqq(p, v)` にする。`case … in` の値のパターンは、harness/ast_pattern.rb が同じ関数を呼ぶ。
  #
  # 組み込みのメソッドが中で `===` を呼ぶところのうち、`any?(p)`・`all?(p)`・`none?(p)`・`one?(p)` はブロックに書き出す。
  # ほか（`grep` のブロック、`rescue` など）に自作の `===` を持つ値が渡りうるファイルは、書き換えない
  class CaseEqPass < CasePass
    include Prelude

    NAME = "#{PREFIX}case_eq"
    ASK = "#{PREFIX}eqq"
    COUNTING = %i[any? all? none? one?].freeze
    GREPS = %i[grep grep_v].freeze
    INSIDE = %i[slice_before slice_after].freeze
    REFLECTION = /["']===["']|:===|\balias\s+===|\b(?:instance_methods|public_methods|singleton_methods|methods|instance_method|method_missing|method_added|singleton_method_added|refine|BasicObject|TracePoint|__method__|private|protected|Module|prepend)\b/n

    private

    def plan
      defs = @nodes.grep(Prism::DefNode).select { |n| n.name == :=== }
      return if defs.empty?
      # 関数の中で呼ぶ Regexp#=== は、呼び出し元の `$~` を書かない
      raise GiveUp if code.match?(/\$[~&`'+1-9]|\blast_match\b/n)
      raise GiveUp if helpers_redefined? || code.match?(REFLECTION) || method_names.intersect?(COUNTING + GREPS + %i[is_a? respond_to? select reject each_entry])

      # 自作の `===` をクラスの関数として持つクラス・モジュール（継承したものも）
      @singles = defs.filter_map { |d| singleton_name(d) }
      spaces = @nodes.grep(Prism::ClassNode).select { |n| n.superclass.is_a?(Prism::ConstantReadNode) }
      while (more = spaces.find { |c| @singles.include?(c.superclass.name) && !@singles.include?(c.name) })
        @singles << more.name
      end
      defs.each { |d| rename(d) }
      check_rescues
      check_mixins(defs)
      objects(defs.map { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode) })
      @nodes.each { |n| n.is_a?(Prism::CaseNode) ? case_node(n) : (call(n) if n.is_a?(Prism::CallNode)) }
      prepend_definitions { "def #{ASK}(p, v); p.is_a?(String) ? p == v : !p.is_a?(Proc) && p.respond_to?(:#{NAME}) ? p.#{NAME}(v) : p === v; end;" }
    end

    # `def self.===` のクラス・モジュールの名前。インスタンスの `===` なら nil
    def singleton_name(d)
      at = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode)
      raise GiveUp if descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }
      if at.is_a?(Prism::BlockNode)
        up = @parent[at]
        raise GiveUp unless up.is_a?(Prism::CallNode) && up.receiver.is_a?(Prism::ConstantReadNode) && { new: :Struct, define: :Data }[up.name] == up.receiver.name && d.receiver.nil?

        return nil
      end
      single = d.receiver.is_a?(Prism::SelfNode)
      if at.is_a?(Prism::SingletonClassNode)
        raise GiveUp unless at.expression.is_a?(Prism::SelfNode) && d.receiver.nil?

        single = true
        at = enclosing(at, Prism::ClassNode, Prism::ModuleNode)
      end
      raise GiveUp if at.nil? || (d.receiver && !single) || !at.constant_path.is_a?(Prism::ConstantReadNode) || CORE_NAMES.include?(at.name)
      raise GiveUp if at.is_a?(Prism::ClassNode) && at.superclass.is_a?(Prism::ConstantReadNode) && CORE_NAMES.include?(at.superclass.name) && !(CORE_ERRORS + [:Object]).include?(at.superclass.name)

      at.name if single
    end

    def rename(d)
      at = d.name_loc
      @edits[d] = lambda do
        @src.byteslice(d.location.start_offset, at.start_offset - d.location.start_offset) + NAME.b + render(at.end_offset, d.location.end_offset, [d.parameters, d.body].compact)
      end
    end

    # モジュールに書いた `===` を、`include M` したクラス。Object#=== を足すと、モジュールの `===` を隠してしまう
    def check_mixins(defs)
      mods = defs.select { |d| d.receiver.nil? }.map { |d| enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode) }.grep(Prism::ModuleNode).map(&:name)
      @mixed = []
      return if mods.empty?
      raise GiveUp if code.match?(/\bextend\b/n)

      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :include && n.receiver.nil? && (n.arguments&.arguments || []).any? { |a| !a.is_a?(Prism::ConstantReadNode) || mods.include?(a.name) }

        c = @parent[@parent[n]]
        raise GiveUp unless c.is_a?(Prism::ClassNode) && c.constant_path.is_a?(Prism::ConstantReadNode)

        @mixed << c.name
      end
    end

    # `===` を定義していないクラスのオブジェクトの `===`（Object#===。同じものか、`==` が真か）。いちばん上のクラスに足す
    def objects(owners)
      names = []
      @nodes.grep(Prism::ClassNode).each do |c|
        next unless c.constant_path.is_a?(Prism::ConstantReadNode) && !names.include?(c.name) && !CORE_NAMES.include?(c.name) && (c.superclass.nil? || c.superclass.is_a?(Prism::CallNode))

        # 上のクラスを書かずに開き直しただけのクラス（`prepend` の層など）は、いちばん上ではない
        next if @nodes.grep(Prism::ClassNode).any? { |k| k.name == c.name && k.superclass.is_a?(Prism::ConstantReadNode) }

        names << c.name
        next if @mixed.include?(c.name)
        next if owners.any? { |o| o.is_a?(Prism::ClassNode) && o.name == c.name } && !@singles.include?(c.name)

        at = (c.superclass || c.constant_path).location.end_offset
        @edits[c] = lambda do
          render(c.location.start_offset, at, c.compact_child_nodes) + "; def #{NAME}(o) = self.equal?(o) || self == o ? true : false;".b + render(at, c.location.end_offset, c.compact_child_nodes)
        end
      end
    end

    # `rescue C` は `C === e` を呼ぶ
    def check_rescues
      @nodes.grep(Prism::RescueNode).each do |r|
        raise GiveUp unless r.exceptions.all? { |e| fixed?(e) }
      end
    end

    # `===` が、このファイルの定義したものにならないパターン
    def fixed?(e)
      case e
      when Prism::ConstantReadNode then !@singles.include?(e.name) && module_name?(e.name)
      when Prism::RegularExpressionNode, Prism::InterpolatedStringNode, Prism::FloatNode, Prism::NilNode, Prism::TrueNode, Prism::FalseNode, Prism::RangeNode then true
      when Prism::ParenthesesNode then e.body.is_a?(Prism::StatementsNode) && e.body.body.size == 1 && fixed?(e.body.body[0])
      else literal?(e)
      end
    end

    def module_name?(name)
      return false if @nodes.grep(Prism::ConstantWriteNode).any? { |n| n.name == name }

      CORE_NAMES.include?(name) || @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode)) && n.constant_path.is_a?(Prism::ConstantReadNode) && n.name == name }
    end

    # `p === v` の文面。p は、評価の順を変えずに引数に書ける文面
    def ask(e, p, v)
      return "#{e.name}.#{NAME}(#{v})" if e.is_a?(Prism::ConstantReadNode) && @singles.include?(e.name)
      # 意味論は、文字列どうしの `===` を持たない
      return "(#{p} == #{v})" if e.is_a?(Prism::StringNode)
      return "(#{p} === #{v})" if fixed?(e)

      "#{ASK}(#{p}, #{v})"
    end

    def call(n)
      as = n.arguments&.arguments || []
      return if n.receiver.nil?
      raise GiveUp if n.safe_navigation? && [:===, *COUNTING, *GREPS, *INSIDE].include?(n.name)
      return if as.empty?

      if n.name == :===
        raise GiveUp if as.size != 1 || as[0].is_a?(Prism::SplatNode) || n.block || heredocs_in?(n)

        @edits[n] = -> { ask(n.receiver, text(n.receiver), text(as[0])) } unless fixed?(n.receiver)
      elsif (COUNTING + GREPS + INSIDE).include?(n.name)
        # 配列の `===` は `==` なので、自作の `===` を呼ばない
        return if as.size == 1 && (fixed?(as[0]) || as[0].is_a?(Prism::ArrayNode) && as[0].elements.all? { fixed?(_1) })
        raise GiveUp if as.size != 1 || as[0].is_a?(Prism::SplatNode) || n.block || heredocs_in?(n) || INSIDE.include?(n.name)
        raise GiveUp if COUNTING.include?(n.name) && packs_values?

        xs, p, x = temp, temp, temp
        keep = as[0].is_a?(Prism::ConstantReadNode) && @singles.include?(as[0].name)
        body = if !GREPS.include?(n.name) then "#{xs}.#{n.name} { |#{x}| \0 }"
               elsif code.match?(/\blazy\b/n) then raise GiveUp
               elsif code.match?(/\bEnumer(?:able|ator)\b/n) # 並べることと `===` を、要素ごとに交互に行う
                 ys = temp
                 "#{ys} = []; #{xs}.each_entry { |#{x}| #{ys} << #{x} #{n.name == :grep ? :if : :unless} \0 }; #{ys}"
               else "#{xs}.to_a.#{n.name == :grep ? :select : :reject} { |#{x}| \0 }"
               end
        @edits[n] = -> { "(#{xs} = #{text(n.receiver)}; #{"#{p} = #{text(as[0])}; " unless keep}#{body.sub("\0") { ask(as[0], p, x) }})" }
      end
    end

    # 値を2つ以上渡しうる受け手があるか。`any?(p)` などは、渡った値を1つの配列にまとめて比べる
    def packs_values?
      return @packs_values[0] if @packs_values

      counted = @nodes.any? { |n| paired_enumerator?(n) && !((up = @parent[n]).is_a?(Prism::CallNode) && up.receiver.equal?(n) && !COUNTING.include?(up.name)) }
      @packs_values = [counted || several_values?(/\bEnumer(?:able|ator)\b|\b(?:to_enum|enum_for)\b/n)]
      @packs_values[0]
    end

    def case_node(c)
      return if c.predicate.nil?

      cs = c.conditions.flat_map(&:conditions)
      return if cs.all? { |e| fixed?(e) }
      raise GiveUp if heredocs_in?(c.predicate) || cs.any? { heredocs_in?(_1) || _1.is_a?(Prism::SplatNode) }

      t = temp
      c.conditions.each_with_index { |w, i| @edits[w] = -> { when_text(c, w, i, t) } }
      @edits[c] = -> { "(#{t} = (#{text(c.predicate)}); #{render(c.predicate.location.end_offset, c.location.end_offset, [*c.conditions, c.else_clause].compact)})" }
    end

    def test_text(_case, e, v) = ask(e, left_text(e), v)
  end
end
