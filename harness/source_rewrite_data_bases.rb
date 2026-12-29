# frozen_string_literal: true

require_relative "source_rewrite_struct_bases"

module SourceRewrite
  # Data を、ふつうのクラスに書き換える（docs/decisions/2026-12-28-definition-names.md）。ほかの書き換えだけでは読めないファイルに使う。
  #
  #   P = Data.define(:x, :y) do                class P__sr_members < Data__sr_base; attr_reader :x, :y; def initialize(x:, y:); …; freeze; end; …; end
  #     def initialize(x:, y: 0) = super          P = Class.new(P__sr_members) do def initialize(x:, y: 0) = super … end
  #   end
  #   P.new(1, 2)                               P.new(x: 1, y: 2)
  #
  # 親の代わりのクラスは spinelean の Ruby で書いてある（harness/library_sources/core_data.rb）。`new` は位置の引数を、メンバーの名前の
  # キーワードにして initialize に渡すので、呼ぶところで同じ形に書き直す。
  class DataBasePass < StructBasePass
    BASE = "Data#{PREFIX}base"
    IMPLICIT = %i[initialize inspect __sr_names __sr_labels __sr_slot __sr_all __sr_get].freeze
    # 自分では定義できないメンバーの名前
    REFUSED_MEMBERS = (REFUSED + LibraryPass.source("core_data")[1].keys.map(&:to_s) + %w[with freeze dup clone]).uniq.freeze
    # 写しは凍結しないので、写しに代入すると FrozenError にならない
    COPIES = /\bdef\s+freeze\b|\bclone\b|\bdup\b(?m:.*)(?:\bfrozen\?|\binstance_variable_set\b)|(?:\bfrozen\?|\binstance_variable_set\b)(?m:.*)\bdup\b/n

    private

    def kind = :Data
    def maker = :define
    def base = BASE

    def plan
      return unless @src.include?("Data")

      @families = @nodes.grep(Prism::ClassNode).select { |c| family?(c) }
      @news = @nodes.grep(Prism::CallNode).select { |n| struct_new?(n) }
      return if @news.empty?
      raise GiveUp if @families.any? || code.match?(/\b(?:display|pp|pretty_inspect)\b|\?=[\s("']/n) || code.match?(HIDDEN) || code.match?(COPIES)
      raise GiveUp if @nodes.any? { |n| opened?(n) || (n.is_a?(Prism::DefNode) && (HOOKS + %i[respond_to?]).include?(n.name)) || unseen?(n) }

      raise GiveUp if text_keys?

      @members = {}.compare_by_identity
      @news.each { |n| made(n) }
      raise GiveUp if own_makers.any? { |d| record_body(d) || named_record(d) } || @nodes.grep(Prism::DefNode).any? { |d| lost_super?(d) }

      @nodes.each { |n| constant_use(n) }
      with_defs if names_written.include?(:with)
      @helpers = {}
      @nodes.grep(Prism::CallNode).each { |n| maker_call(n) }
      texts unless defined_here?(:to_s)
      text = source
      prepend_definitions { "#{[*("$#{PREFIX}data_showing = []" if cyclic?), text, *@helpers.values].join("; ")};" }
    end

    # `P = Data.define(…)` の後の `class P` は、ブロックの本体と同じクラスに足す
    def unseen?(n) = !n.is_a?(Prism::ClassNode) && super

    def members(n)
      as = n.arguments&.arguments || []
      raise GiveUp unless as.all?(Prism::SymbolNode)

      names = as.map(&:unescaped)
      raise GiveUp if names.uniq.size != names.size || names.any? { |m| REFUSED_MEMBERS.include?(m) || m.start_with?(PREFIX) || KEYWORD_NAMES.include?(m) || !m.match?(/\A[a-z_]\w*\z/) }

      names
    end

    # キーワード引数の名前には使えるが、変数としては読めない名前
    KEYWORD_NAMES = %w[__ENCODING__ __FILE__ __LINE__ BEGIN END alias and begin break case class def defined do else elsif end ensure false for if in module next nil not or redo rescue retry return self super then true undef unless until when while yield].freeze

    def made(n)
      raise GiveUp if n.safe_navigation? || heredocs_in?(n) || !(n.block.nil? || n.block.is_a?(Prism::BlockNode)) || n.block&.parameters

      names = @members[n] = members(n)
      c = @parent[n]
      # 名前のないクラスは、後で定数に入れると名前がつく。モジュールの中のクラスの表示には、モジュールの名前もつく
      raise GiveUp unless (c.is_a?(Prism::ConstantWriteNode) || (c.is_a?(Prism::ClassNode) && c.superclass.equal?(n))) && @parent[c].is_a?(Prism::StatementsNode)

      b = n.block
      body = b&.body
      raise GiveUp unless body.nil? || body.is_a?(Prism::StatementsNode)

      name = "#{c.is_a?(Prism::ClassNode) ? c.constant_path.slice : c.name}#{PREFIX}members"
      head = "class #{name} < #{base}; #{member_defs(names)}; end; "
      own = names_written.include?(:with) && names.any? ? " #{with_def(n, c.is_a?(Prism::ClassNode) ? c.constant_path.slice : c.name)};" : ""
      if c.is_a?(Prism::ClassNode)
        # Data.define に渡したブロックの def は、クラスの本体の def とは別のクラスに入る
        raise GiveUp if body

        @edits[c] = -> { "#{head}class #{c.constant_path.slice} < #{name};#{own}".b + lines(n.location.start_offset, nil, n) + render(n.location.end_offset, c.location.end_offset, c.compact_child_nodes) }
      else
        @edits[c] = -> { "#{head}#{c.name} = Class.new(#{name})#{" {#{own}#{lines(n.location.start_offset, body, n)}#{text(body) if body}#{lines(body ? body.location.end_offset : n.location.end_offset, nil, n)} }" if b}#{" {#{own} }#{lines(n.location.start_offset, nil, n)}" unless b}" }
      end
    end

    # Data.define の作るクラスの中の def は、メンバーのメソッドを置き換えるので、super では呼べない
    def lost_super?(d)
      return false unless descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } && (r = record_body(d)) && @members[r].include?(d.name.to_s)

      c = enclosing(d, Prism::ClassNode, Prism::BlockNode)
      c.is_a?(Prism::BlockNode) || c.superclass.nil?
    end

    # Data は文字列のキーを Symbol にして受け取る。書き出した initialize はそのままのキーで調べる
    def text_keys?
      calls = @nodes.grep(Prism::CallNode).select { |n| %i[new with []].include?(n.name) && n.arguments&.arguments&.last.is_a?(Prism::KeywordHashNode) }.map { _1.arguments.arguments.last }
      text = ->(e) { e.is_a?(Prism::AssocNode) && (e.key.is_a?(Prism::StringNode) || e.key.is_a?(Prism::InterpolatedStringNode)) }
      return true if calls.any? { |h| h.elements.any?(&text) }

      calls.any? { |h| h.elements.any?(Prism::AssocSplatNode) } && @nodes.grep(Prism::HashNode).any? { |h| h.is_a?(Prism::HashNode) && h.elements.any?(&text) }
    end

    # `new` か `[]` を定義する関数
    def own_makers = @nodes.grep(Prism::DefNode).select { |d| %i[[] new].include?(d.name) && (d.receiver || enclosing(d, Prism::SingletonClassNode)) }

    # `class << P` の中か `def P.new` の P が指す Data のクラス
    def named_record(d)
      r = d.receiver || enclosing(d, Prism::SingletonClassNode).expression
      record(r) if const_ref?(r)
    end

    # `with` は、自分のクラスの initialize を呼ぶ。クラスごとに、作るクラスの名前を書いて定義する
    def with_defs
      raise GiveUp if @members.value?([])
      # 引数がなければ自分を返し、位置の引数は例外になる
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| n.name == :with && !n.arguments&.arguments&.all?(Prism::KeywordHashNode) }
      raise GiveUp if @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |n| n.is_a?(Prism::DefNode) ? n.name == :with && record_body(n) : n.unescaped == "with" }

      @nodes.grep(Prism::ClassNode).each do |c|
        next unless (d = c.superclass && !@members.key?(c.superclass) && record(c.constant_path))

        was = @edits[c.superclass]
        @edits[c.superclass] = -> { "#{was ? instance_exec(&was) : inner(c.superclass)}; #{with_def(d, c.constant_path.slice)}; " }
      end
    end

    # メンバーでないキーは、クラスの initialize が受け取るかもしれないので、そのまま渡す
    def with_def(d, name)
      names = @members[d]
      more = with_keys.any? { |k| k.nil? || !names.include?(k) }
      "def with(#{[*names.map { |m| "#{m}: #{ivar(m)}" }, *("**#{PREFIX}more" if more)].join(", ")}) = #{name}.new(#{[*names.map { |m| "#{m}: #{m}" }, *("**#{PREFIX}more" if more)].join(", ")})"
    end

    # ファイルの `with(…)` に書いたキー。名前のわからないものは nil
    def with_keys
      @with_keys ||= @nodes.grep(Prism::CallNode).select { |n| n.name == :with }.flat_map { |n| (n.arguments&.arguments || []).flat_map { |h| !h.is_a?(Prism::KeywordHashNode) ? [nil] : h.elements.map { |e| e.key.unescaped if e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) } } }.uniq
    end

    def member_defs(names)
      get = method(:ivar)
      list = "[#{names.map { |m| ":#{m}" }.join(", ")}]"
      out = ["def #{PREFIX}names = #{list}", "def #{PREFIX}labels = [#{names.map { |m| "\"#{m}\"" }.join(", ")}]",
             "def #{PREFIX}slot(k) = #{names.each_with_index.map { |m, i| "k == :#{m} ? #{i} : " }.join}nil", "def #{PREFIX}all = [#{names.map(&get).join(", ")}]"]
      out << "def #{PREFIX}get(i) = #{names.each_with_index.map { |m, i| i == names.size - 1 ? get.(m) : "i == #{i} ? #{get.(m)} : " }.join}" unless names.empty?
      out << "def initialize#{"(#{names.map { |m| "#{m}:" }.join(", ")})" unless names.empty?}; #{names.map { |m| "#{get.(m)} = #{m}; " }.join}freeze; end"
      out << "def self.members = #{list}" if names_written.include?(:members)
      plain, other = names.partition { |m| reader?(m) }
      out << "attr_reader #{plain.map { |m| ":#{m}" }.join(", ")}" unless plain.empty?
      other.each { |m| out << "def #{m} = #{get.(m)}" }
      out.join("; ")
    end

    # Data のメンバーは @m とは別なので、@m がファイルにあれば使わない
    def reader?(m) = !code.include?("@#{m}")
    def ivar(m) = reader?(m) ? "@#{m}" : "@#{PREFIX}m_#{m}"

    # --- Data を作る呼び出し ---

    # 定数か、Data のクラスの関数の中の self が指す Data.define の呼び出し
    def record(r)
      name = r.slice.split("::").last.to_sym
      seen = []
      loop do
        found = @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode, Prism::ModuleNode).select { |d| (d.is_a?(Prism::ConstantWriteNode) ? d.name : d.constant_path.slice.split("::").last.to_sym) == name && !(d.is_a?(Prism::ClassNode) && d.superclass.nil?) }
        return nil if found.empty? || seen.include?(name)

        ups = found.map { |d| d.is_a?(Prism::ConstantWriteNode) ? d.value : (d.superclass if d.is_a?(Prism::ClassNode)) }
        hit = ups.find { |u| @members.key?(u) }
        # 同じ名前の定数がほかにあると、どちらを指すか決めない
        raise GiveUp if hit && ups.size > 1
        return hit if hit
        return nil unless ups.size == 1 && (ups[0].is_a?(Prism::ConstantReadNode) || ups[0].is_a?(Prism::ConstantPathNode))

        seen << name
        name = ups[0].slice.split("::").last.to_sym
      end
    end

    def const_ref?(r) = r.is_a?(Prism::ConstantReadNode) || r.is_a?(Prism::ConstantPathNode)

    # n を囲む、Data のクラスの本体。なければ nil
    def record_body(n)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode)
      c = enclosing(c, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode) while c.is_a?(Prism::BlockNode) && !@members.key?(@parent[c])
      case c
      when Prism::BlockNode then @parent[c]
      when Prism::ClassNode then record(c.constant_path)
      end
    end

    def maker_call(n)
      return unless %i[new []].include?(n.name) && !@members.key?(n)
      return if n.name == :[] && !const_ref?(n.receiver)

      r = n.receiver
      if const_ref?(r)
        d = record(r)
        return if d.nil?
      elsif r.nil? || r.is_a?(Prism::SelfNode) || (r.is_a?(Prism::CallNode) && r.name == :class && (r.receiver.nil? || r.receiver.is_a?(Prism::SelfNode)))
        d = record_body(n)
        return if d.nil?
      else
        return unknown_maker(n)
      end
      as = n.arguments&.arguments || []
      raise GiveUp if heredocs_in?(n) || n.safe_navigation? || n.block
      return if as.empty? && n.name == :new
      raise GiveUp if as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::ForwardingArgumentsNode) }

      target = -> { "#{"#{text(r)}." if r}new" }
      return @edits[n] = -> { "#{target.()}(#{text(n.arguments) if n.arguments})" } if as.empty? || (as.size == 1 && as[0].is_a?(Prism::KeywordHashNode))

      names = @members[d]
      if as.any?(Prism::KeywordHashNode) || as.size > names.size
        given = as.size
        # `**{}` は何も渡さない
        raise GiveUp if as.last.is_a?(Prism::KeywordHashNode) && !as.last.elements.all?(Prism::AssocNode)

        limit = as.any?(Prism::KeywordHashNode) || names.empty? ? "0" : "0..#{names.size}"
        @edits[n] = -> { "(#{as.map { |a| a.is_a?(Prism::KeywordHashNode) ? "{#{text(a)}}" : text(a) }.join("; ")}; raise(ArgumentError, \"wrong number of arguments (given #{given}, expected #{limit})\"))" }
      else
        @edits[n] = -> { "#{target.()}(#{as.each_with_index.map { |a, i| "#{names[i]}: #{text(a)}" }.join(", ")})" }
      end
    end

    # `k.new(1, 2)` の k は、値として使われる Data のクラスになりうる
    def unknown_maker(n)
      return if n.name != :new || n.arguments.nil? || n.arguments.arguments.all?(Prism::KeywordHashNode)

      raise GiveUp if @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).any? { |c| const_ref?(c) && value_use?(c) && record(c) } || code.match?(/\.class\b/n)
    end

    def source
      seen = IMPLICIT.dup
      seen << :== if compared? || @nodes.grep(Prism::CallNode).any? { |n| %i[sort sort! min max minmax <=>].include?(n.name) }
      seen += %i[== eql? hash] if keyed?
      seen += %i[deconstruct deconstruct_keys] if @nodes.of(Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode).any?
      seen += LibraryPass.source("core_data")[1].keys if @nodes.grep(Prism::CallNode).any? { |n| %i[send __send__ public_send].include?(n.name) && !n.arguments&.arguments&.first.is_a?(Prism::SymbolNode) }
      own = cyclic? ? {} : { __sr_inspect: "def #{PREFIX}inspect = #{PREFIX}fields" }
      own = own.merge(PLAIN_TO_H) unless block_to_h?
      library_class("core_data", seen + (@helpers.key?(:text) ? [:__sr_inspect] : []), own, defined_here?(:to_s) ? [] : [:to_s])
    end
  end
end
