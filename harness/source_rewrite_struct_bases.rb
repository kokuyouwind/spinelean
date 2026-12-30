# frozen_string_literal: true

require_relative "source_rewrite_core_bases"
require_relative "source_rewrite_own_new"

module SourceRewrite
  # Struct を、ふつうのクラスに書き換える（docs/decisions/2026-12-25-struct-classes.md）。ほかの書き換えだけでは読めないファイルに使う。
  #
  #   class Opts < Struct; …; end         class Struct__sr_base; …; end; class Opts < Struct__sr_base; …; end
  #   P = Struct.new(:x) do … end         P = Class.new(Struct__sr_base) do def x = @__sr_m0; …; … end
  #   class R < Opts.new(:x); …; end      class R__sr_members < Opts; def x = @__sr_m0; …; end; class R < R__sr_members; …; end
  #
  # 親の代わりのクラスは spinelean の Ruby で書いてある（harness/library_sources/core_struct.rb）。
  class StructBasePass < Pass
    include Prelude
    include LibraryClass
    include RecordSupers

    BASE = "Struct#{PREFIX}base"
    # メソッドや変数の一覧、上のクラスを見るもの、フック、写すもの
    HIDDEN = /\b(?:instance_methods?|public_methods|singleton_methods|methods|method_defined\?|instance_variables|superclass|ancestors|allocate|Marshal|ObjectSpace|undef|undef_method|remove_method|prepend|refine|BasicObject|instance_method|public_instance_method|source_location|initialize_copy|subclasses|public_method|JSON|respond_to_missing\?)(?!\w)/n
    # ファイルに名前がなくても、意味論や、足した定義が呼ぶもの
    IMPLICIT = %i[include initialize each inspect __sr_names __sr_labels __sr_slot __sr_all __sr_get __sr_put __sr_fill].freeze
    # 自分では定義できないメンバーの名前
    REFUSED = %w[each class equal? object_id instance_of? is_a? kind_of? nil? initialize hash eql? frozen? respond_to? send __send__ __id__ method raise block_given?].freeze
    # each を定義し直したときのメソッド。Enumerable のものと違い、Struct の to_a・select・filter は each を呼ばない
    OWN_EACH = { to_a: "def to_a = #{PREFIX}all", **%i[select filter].to_h { |m| [m, "def #{m}; #{PREFIX}out_of_model(\"#{m} without a block on a Struct\") unless block_given?; r = []; #{PREFIX}all.each { |v| r << v if yield v }; r; end"] } }.freeze
    KEYWORDS = {
      initialize: "def initialize(*v, **k); if true == __sr_keyed && (v.size == 1 && k.empty? && v[0].is_a?(Hash)); __sr_fill_keys([], v[0]); elsif true == __sr_keyed || __sr_keyed.nil? && v.empty? && !k.empty?; __sr_fill_keys(v, k); else; " \
                  "v += [k] unless k.empty?; raise ArgumentError, \"struct size differs\" if v.size > __sr_names.size; __sr_fill(v); end; end"
    }.freeze
    # ブロックを渡さない to_h。super で呼べる
    PLAIN_TO_H = { to_h: "def to_h; h = {}; i = 0; while i < #{PREFIX}names.size; h[#{PREFIX}names[i]] = #{PREFIX}get(i); i += 1; end; h; end" }.freeze
    # 値の中身を後から変えるメソッド。1つもなければ、値が自分を中に持つことはない
    STORES = %i[[]= << push append unshift prepend insert concat replace store update merge! fill send __send__ public_send instance_variable_set].freeze

    private

    # 書き換えるクラスの名前、そのクラスを作るメソッド、親の代わりのクラス（DataBasePass が置き換える）
    def kind = :Struct
    def maker = :new
    def base = BASE
    def word = kind.to_s.downcase

    def plan
      return unless @src.include?("Struct")

      @families = @nodes.grep(Prism::ClassNode).select { |c| family?(c) }
      news = @nodes.grep(Prism::CallNode).select { |n| struct_new?(n) }
      return if news.empty? && @families.empty?
      # pp は長い値を折り返し、自分で定義した inspect を使わない
      raise GiveUp if code.match?(/\b(?:pp|pretty_inspect)\b|\?=[\s("']/n) || hides? || record_supers.any? || @nodes.any? { |n| opened?(n) || (n.is_a?(Prism::DefNode) && (HOOKS + %i[respond_to?]).include?(n.name)) || unseen?(n) }

      @news = news
      @keyed = false
      @keyed_shown = keyed_shown?
      news.each { |n| made(n) }
      @nodes.grep(Prism::CallNode).each { |n| listed_variables(n) || blank_new(n) }
      @nodes.each { |n| constant_use(n) }
      @nodes.each { |n| bracket_new(n, news) }
      @helpers = {}
      brackets unless defined_here?(:[]) || defined_here?(:[]=)
      texts unless defined_here?(:to_s)
      base = source
      prepend_definitions { "#{[*("$#{PREFIX}showing = []" if cyclic?), base, *@helpers.values].join("; ")};" }
    end

    # 足した定義や、メンバーを入れる変数が見える書き方があるか。`x.instance_variables` と、`def self.new` の中の `allocate` は、下で書き直す
    def hides?
      words = code.scan(HIDDEN).uniq
      words.delete("instance_variables") if lists_variables?
      words.delete("undef") if @nodes.grep(Prism::UndefNode).all? { |n| harmless_undef?(n) }
      words.delete("allocate") if @nodes.grep(Prism::CallNode).all? { |n| n.name != :allocate || blank_new?(n) } && !named?("allocate")
      words.any?
    end

    # `x.instance_variables` から、メンバーを入れた変数を除く。Struct のメンバーは、インスタンス変数ではない
    def listed_variables(n)
      return unless n.name == :instance_variables && !@edits.key?(n)

      @edits[n] = -> { "#{inner(n)}.reject { |v| v.to_s.start_with?(\"@#{PREFIX}m\") }" }
    end

    # Struct のクラスの `def self.new` の中の `allocate`。initialize を定義していなければ、メンバーが全部 nil の `super()` と同じ
    def blank_new?(n)
      d = enclosing(n, Prism::DefNode)
      return false unless n.arguments.nil? && n.block.nil? && (n.receiver.nil? || n.receiver.is_a?(Prism::SelfNode)) && d&.name == :new && enclosing(n, Prism::LambdaNode).nil?

      c = d.receiver.is_a?(Prism::ConstantReadNode) ? d.receiver : (enclosing(d, Prism::ClassNode)&.constant_path if d.receiver.is_a?(Prism::SelfNode) && enclosing(d, Prism::DefNode, Prism::ClassNode).is_a?(Prism::ClassNode))
      c.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::ConstantWriteNode).select { |w| w.name == c.name }.then { |ws| ws.one? && struct_new?(ws[0].value) && ws[0].value.block.nil? } &&
        @nodes.grep(Prism::ClassNode).none? { |x| x.superclass.respond_to?(:name) && x.superclass.name == c.name } &&
        @nodes.grep(Prism::DefNode).none? { |x| x.name == :initialize && (enclosing(x, Prism::ClassNode, Prism::ModuleNode)&.name == c.name || enclosing(x, Prism::ModuleNode)) }
    end

    def blank_new(n)
      @edits[n] = -> { "super()" } if n.name == :allocate && blank_new?(n)
    end

    # Struct のメンバーのほかの、足した定義が使う名前を取り消さない `undef` か。Struct と関係のないクラスでは、どの名前でもよい
    def harmless_undef?(n)
      c = enclosing(n, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode, Prism::DefNode)
      return false unless c.is_a?(Prism::ClassNode) && n.names.all?(Prism::SymbolNode)

      plain = c.superclass.nil? || c.superclass.is_a?(Prism::ConstantReadNode) && resolve(c.superclass)&.superclass.nil? && !resolve(c.superclass).nil?
      plain && @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode).none? { |w| w.name == c.name && (w.is_a?(Prism::ConstantWriteNode) || !w.superclass.nil? && !w.superclass.is_a?(Prism::ConstantReadNode)) } ||
        n.names.all? { |x| member_names.include?(x.unescaped) && !LibraryPass.source("core_struct")[1].key?(x.unescaped.to_sym) }
    end

    # 名前 word を、呼び出しでない形（Symbol・文字列・def）で書いているか
    def named?(word) = @nodes.of(Prism::SymbolNode, Prism::StringNode, Prism::DefNode).any? { |n| (n.is_a?(Prism::DefNode) ? n.name.to_s : n.unescaped) == word }

    def lists_variables? = code.include?("instance_variables") && !named?("instance_variables") && @nodes.grep(Prism::CallNode).none? { |n| n.name == :instance_variables && (n.arguments || n.safe_navigation?) }

    # この書き換えだけでは、呼ばれるメソッドや引数が決まらない書き方
    def unseen?(n)
      case n
      when Prism::AliasMethodNode then n.old_name.slice.match?(/\A:?(?:new|\[\])\z/)
      # 名前が実行時に決まる respond_to? には、足した定義が見える
      when Prism::CallNode
        return true if n.name == :respond_to? && !n.arguments&.arguments&.first.then { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) }
        return true if %i[send __send__ public_send].include?(n.name) && n.arguments&.arguments&.first.then { |a| a.respond_to?(:unescaped) && a.unescaped.start_with?("instance_variable_") }
        return true if %i[send __send__ public_send].include?(n.name) && n.arguments&.arguments&.first.then { |a| a.respond_to?(:unescaped) && a.unescaped == "[]" }
        return true if n.name == :alias_method && n.arguments&.arguments&.any? { |a| a.respond_to?(:unescaped) && %w[new []].include?(a.unescaped) }
        # メンバーは、名前の違うインスタンス変数に入っている。計算した名前では、それが見えうる
        return true if n.name.start_with?("instance_variable_") && !n.arguments&.arguments&.first.then { |a| a.is_a?(Prism::SymbolNode) || a.is_a?(Prism::StringNode) }
        return true if n.name == :remove_instance_variable
        # メンバーのメソッドの引数の並び
        return true if n.name == :method && !n.arguments&.arguments&.first.then { |a| a.is_a?(Prism::SymbolNode) && !member_names.include?(a.unescaped.chomp("=")) }
        # 名前のないクラスの name は nil
        return true if n.name == :name && n.receiver && !member_names.include?("name") && !n.receiver.is_a?(Prism::ConstantReadNode) && @nodes.grep(Prism::CallNode).any? { |s| struct_new?(s) && !@parent[s].is_a?(Prism::ConstantWriteNode) && !@parent[s].is_a?(Prism::ClassNode) }

        # メンバーでない同じキーを2度書いたときの、例外の文面の並び
        n.arguments&.arguments&.last.then { |h| h.is_a?(Prism::KeywordHashNode) && h.elements.filter_map { |e| e.key.unescaped if e.is_a?(Prism::AssocNode) && e.key.is_a?(Prism::SymbolNode) && !member_names.include?(e.key.unescaped) }.then { _1.uniq.size != _1.size } }
      # `def self.new(…) = super` は、クラスを作るときも、そのクラスのオブジェクトを作るときも呼ばれる
      when Prism::DefNode then n.name == :new && enclosing(n, Prism::ClassNode).then { |c| c && @families.any? { _1.equal?(c) } } && descendants(n).any? { |d| d.is_a?(Prism::SuperNode) || d.is_a?(Prism::ForwardingSuperNode) }
      # `P = Data.define(…)` の開き直し
      when Prism::ClassNode then n.superclass.nil? && @nodes.grep(Prism::ConstantWriteNode).any? { |w| w.name == n.name && w.value.is_a?(Prism::CallNode) && w.value.name == :define }
      end
    end

    def member_names = @member_names ||= @nodes.grep(Prism::CallNode).select { |n| struct_new?(n) }.flat_map { |n| n.arguments&.arguments.to_a.grep(Prism::SymbolNode).map(&:unescaped) }

    def struct?(c) = (c.is_a?(Prism::ConstantReadNode) && c.name == kind) || (c.is_a?(Prism::ConstantPathNode) && c.parent.nil? && c.name == kind)

    # `class X < Struct` か、それを継承したクラスか
    def family?(c, seen = [])
      return false if c.nil? || seen.any? { _1.equal?(c) }
      return true if struct?(c.superclass)

      up = c.superclass
      (up.is_a?(Prism::ConstantReadNode) || up.is_a?(Prism::ConstantPathNode)) && family?(resolve(up), seen + [c])
    end

    # 定数 r の指すクラスの、最初の定義。文面から1つに決まらなければ nil
    def resolve(r)
      path = r.slice.delete_prefix("::")
      here = r.slice.start_with?("::") ? [] : outer_names(r)
      # 自分の superclass に書いた名前は、自分の外側から探す
      loop do
        full = [*here, path].join("::")
        found = @nodes.of(Prism::ClassNode, Prism::ModuleNode, Prism::ConstantWriteNode).find { |n| (n.is_a?(Prism::ClassNode) || n.is_a?(Prism::ModuleNode) || n.is_a?(Prism::ConstantWriteNode)) && full_name(n) == full }
        return found.is_a?(Prism::ClassNode) ? found : nil if found
        return nil if here.empty?

        here = here[0...-1]
      end
    end

    def full_name(n) = (outer_names(n) + [n.is_a?(Prism::ConstantWriteNode) ? n.name.to_s : n.constant_path.slice]).join("::")

    # n を囲むクラス・モジュールの名前
    def outer_names(n)
      names = []
      x = n
      while (up = @parent[x])
        names.unshift(up.constant_path.slice) if (up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ModuleNode)) && !x.equal?(up.constant_path) && !(up.is_a?(Prism::ClassNode) && x.equal?(up.superclass))
        x = up
      end
      names
    end

    # `Struct.new(…)` か、`class X < Struct` の `X.new(…)` か
    def struct_new?(n)
      return false unless n.is_a?(Prism::CallNode) && n.name == maker && n.receiver
      return true if struct?(n.receiver)
      return false unless n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode)

      c = resolve(n.receiver)
      return false if c.nil? || @families.none? { _1.equal?(c) }

      !own_new?(c)
    end

    # X か、その上のクラスが、自分で new を定義しているか
    def own_new?(c)
      name = full_name(c)
      bodies = @nodes.grep(Prism::ClassNode).select { full_name(_1) == name }
      return true if bodies.any? { |b| descendants(b).any? { |d| d.is_a?(Prism::DefNode) && d.name == :new } }

      up = c.superclass
      !struct?(up) && own_new?(resolve(up))
    end

    # Struct を開くか、同じ名前の定数を作る
    def opened?(n)
      case n
      when Prism::ClassNode, Prism::ModuleNode then [kind.to_s, *%w[Enumerable Object Kernel Comparable Class]].include?(n.constant_path.slice.delete_prefix("::"))
      when Prism::ConstantWriteNode then n.name == kind || (struct_new?(n.value) && CORE_NAMES.include?(n.name))
      when Prism::ConstantPathNode then n.name == kind && !n.parent.nil?
      else false
      end
    end

    # --- メンバー ---

    def members(n)
      as = n.arguments&.arguments || []
      keyed = nil
      if as.last.is_a?(Prism::KeywordHashNode)
        pairs = as.last.elements
        raise GiveUp unless pairs.size == 1 && pairs[0].is_a?(Prism::AssocNode) && pairs[0].key.is_a?(Prism::SymbolNode) && pairs[0].key.unescaped == "keyword_init"

        keyed = { Prism::TrueNode => true, Prism::FalseNode => false, Prism::NilNode => nil }.fetch(pairs[0].value.class) { raise GiveUp }
        as = as[0...-1]
      end
      raise GiveUp unless as.all?(Prism::SymbolNode)

      names = as.map(&:unescaped)
      raise GiveUp if names.uniq.size != names.size || names.any? { |m| REFUSED.include?(m) || m.start_with?(PREFIX) || !m.match?(/\A[A-Za-z_]\w*\??\z/) }

      @keyed = true if keyed
      [names, keyed]
    end

    # メンバーを読み書きするメソッド。own は、同じ本体で定義し直す名前
    def member_defs(names, keyed, own, title)
      plain = names.select { |m| attribute?(m) }
      get = ->(i) { plain.include?(names[i]) ? "@#{names[i]}" : "@#{PREFIX}m#{i}" }
      list = "[#{names.map { |m| ":#{m}" }.join(", ")}]"
      last = names.size - 1
      out = ["def #{PREFIX}names = #{list}", "def #{PREFIX}labels = [#{names.map { |m| m.match?(/\?\z/) ? "\":#{m}\"" : "\"#{m}\"" }.join(", ")}]",
             "def #{PREFIX}slot(k) = #{names.each_with_index.map { |m, i| "k == :#{m} ? #{i} : " }.join}nil", "def #{PREFIX}all = [#{names.each_index.map(&get).join(", ")}]"]
      unless names.empty?
        out << "def #{PREFIX}get(i) = #{names.each_index.map { |i| i == last ? get.(i) : "i == #{i} ? #{get.(i)} : " }.join}"
        out << "def #{PREFIX}put(i, v); #{names.each_index.map { |i| "#{get.(i)} = v if i == #{i}" }.join("; ")}; v; end"
        out << "def #{PREFIX}fill(v); #{names.each_index.map { |i| "#{get.(i)} = v[#{i}]" }.join("; ")}; nil; end"
      end
      # 名前のないクラス
      out << "def #{PREFIX}title = \"#<struct#{" " if names.empty?}\"" unless title
      out << "def #{PREFIX}keyed = #{keyed}" unless keyed.nil?
      out << "def self.inspect = \"\#{self.name}(keyword_init: true)\"" if keyed && title && @keyed_shown
      out << "def self.keyword_init? = #{keyed.inspect}" if names_written.include?(:keyword_init?)
      out << "def self.members = #{list}" if names_written.include?(:members)
      out << "attr_accessor #{plain.map { |m| ":#{m}" }.join(", ")}" unless plain.empty?
      names.each_with_index do |m, i|
        next if plain.include?(m)

        out << "def #{m} = #{get.(i)}" unless own.include?(m.to_sym)
        out << "def #{m}=(v); #{get.(i)} = v; end" unless m.end_with?("?") || own.include?(:"#{m}=")
      end
      out.join("; ")
    end

    # メンバー m を attr_accessor で書けるか。`s.m += 1` は、def で書いた代入のメソッドでは読めない。Struct のメンバーは @m とは別なので、
    # @m がファイルにあれば使わない
    def attribute?(m)
      return false if lists_variables?
      return false if !m.match?(/\A[a-z_]\w*\z/) || LibraryPass.source("core_struct")[1].key?(m.to_sym)

      return false if code.include?("@#{m}")

      @nodes.of(Prism::DefNode, Prism::CallNode).none? do |n|
        (n.is_a?(Prism::DefNode) && [m, "#{m}="].include?(n.name.to_s)) ||
          (n.is_a?(Prism::CallNode) && %i[attr attr_reader attr_writer attr_accessor].include?(n.name) && descendants(n).any? { |x| x.respond_to?(:unescaped) && x.unescaped == m })
      end
    end

    def made(n)
      raise GiveUp if n.safe_navigation? || heredocs_in?(n) || !(n.block.nil? || n.block.is_a?(Prism::BlockNode)) || n.block&.parameters

      names, keyed = members(n)
      c = @parent[n]
      # `M::P = Struct.new(…)` の表示には、モジュールの名前もつく
      raise GiveUp if c.is_a?(Prism::ConstantPathWriteNode)
      # `foo?=` は、`respond_to?` や `send` からだけ見える
      raise GiveUp if names.any? { _1.end_with?("?") } && code.match?(/\w\?=["']/n)

      b = n.block
      body = b&.body
      raise GiveUp unless body.nil? || body.is_a?(Prism::StatementsNode)

      # 名前のないクラスは、後で定数に入れると名前がつく
      raise GiveUp if !c.is_a?(Prism::ClassNode) && !c.is_a?(Prism::ConstantWriteNode) && @nodes.grep(Prism::ConstantWriteNode).any? { |w| [Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::GlobalVariableReadNode, Prism::IndexOperatorWriteNode, Prism::CallNode].any? { |k| w.value.is_a?(k) } && !struct_new?(w.value) && !literal_call?(w.value) }

      own = (body&.body || []).filter_map { |d| d.name if d.is_a?(Prism::DefNode) && d.receiver.nil? }
      # 本体の def は、メンバーのメソッドを置き換えるので、super では呼べない
      raise GiveUp if (body&.body || []).any? { |d| d.is_a?(Prism::DefNode) && names.include?(d.name.to_s.chomp("=")) && descendants(d).any? { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) } }

      up = struct?(n.receiver) ? base : n.receiver.slice
      defs = member_defs(names, keyed, own, c.is_a?(Prism::ClassNode) || c.is_a?(Prism::ConstantWriteNode))
      if c.is_a?(Prism::ClassNode) && c.superclass.equal?(n)
        name = "#{c.constant_path.slice}#{PREFIX}members"
        @edits[c] = -> { "class #{name} < #{up}; #{defs}; #{lines(n.location.start_offset, body, n)}#{text(body) if body}; #{lines(body ? body.location.end_offset : n.location.end_offset, nil, n)}end; class #{c.constant_path.slice} < #{name}".b + render(n.location.end_offset, c.location.end_offset, c.compact_child_nodes) }
      elsif b
        # `Struct.new(…) do` の改行を残す
        head = lines(n.location.start_offset, body, n)
        @edits[n] = -> { "Class.new(#{up}) { #{defs}; #{head}#{text(body) if body}; #{lines(body ? body.location.end_offset : n.location.end_offset, nil, n)}}" }
      else
        @edits[n] = -> { "Class.new(#{up}) { #{defs}; #{lines(n.location.start_offset, nil, n)}}" }
      end
    end

    # `[1, 2].freeze` のように、クラスを返さないとわかる呼び出しか
    def literal_call?(v) = v.is_a?(Prism::CallNode) && (v.name == :freeze || (v.receiver.is_a?(Prism::ConstantReadNode) && v.name == :new && v.receiver.name != :Class))

    # from から、body の始まり（なければ n の終わり）までの改行
    def lines(from, body, n = nil)
      to = body ? body.location.start_offset : n&.location&.end_offset || from
      "\n".b * @src.byteslice(from, to - from).count("\n")
    end

    # --- Struct の定数 ---

    def constant_use(n)
      return unless struct?(n) && !@parent[n].is_a?(Prism::ConstantPathNode)

      up = @parent[n]
      return if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && up.name == maker
      # `Struct` の名前や中身を見る式
      raise GiveUp if up.is_a?(Prism::CallNode) && up.receiver.equal?(n) && up.name != :===

      call = up.is_a?(Prism::ArgumentsNode) ? @parent[up] : up
      known = up.is_a?(Prism::ClassNode) || up.is_a?(Prism::WhenNode) || up.is_a?(Prism::InNode) || (call.is_a?(Prism::CallNode) && %i[is_a? kind_of? instance_of? === < <= include?].include?(call.name))
      raise GiveUp unless known

      @edits[n] = -> { base }
    end

    # `P[1, 2]` は `P.new(1, 2)`
    def bracket_new(n, news)
      return unless n.is_a?(Prism::CallNode) && n.name == :[] && (n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode)) && n.call_operator_loc.nil?
      return unless struct_class?(n.receiver, news)
      # `P[…]` は、自分で定義した `self.new` を呼ばない
      raise GiveUp if heredocs_in?(n) || own_maker?

      @edits[n] = -> { "#{text(n.receiver)}.new(#{text(n.arguments) if n.arguments})" }
    end

    # クラスの関数 new か [] を自分で定義しているか
    def own_maker? = @nodes.grep(Prism::DefNode).any? { |d| %i[[] new].include?(d.name) && (d.receiver || enclosing(d, Prism::SingletonClassNode)) }

    def struct_class?(r, news, seen = [])
      name = r.slice.split("::").last.to_sym
      return false if seen.include?(name)

      # 同じ名前の、Struct のクラスでない定数がほかの場所にあると、どちらを指すか決めない
      others = @nodes.of(Prism::ConstantWriteNode, Prism::ModuleNode).any? { |d| (d.is_a?(Prism::ConstantWriteNode) && d.name == name && news.none? { _1.equal?(d.value) }) || (d.is_a?(Prism::ModuleNode) && d.name == name) }
      found = @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode).any? do |d|
        case d
        when Prism::ConstantWriteNode then d.name == name && news.any? { _1.equal?(d.value) }
        when Prism::ClassNode
          d.constant_path.slice.split("::").last.to_sym == name &&
            (news.any? { _1.equal?(d.superclass) } || ((d.superclass.is_a?(Prism::ConstantReadNode) || d.superclass.is_a?(Prism::ConstantPathNode)) && !struct?(d.superclass) && struct_class?(d.superclass, news, seen + [name])))
        end
      end
      raise GiveUp if found && others

      found
    end

    # Struct のクラスかモジュールが name を定義しているか
    def defined_here?(name) = @nodes.of(Prism::DefNode, Prism::AliasMethodNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::DefNode) && n.name == name && struct_body?(n)) || (n.is_a?(Prism::AliasMethodNode) && [n.new_name, n.old_name].any? { |x| x.respond_to?(:unescaped) && x.unescaped == name.to_s }) || (n.is_a?(Prism::SymbolNode) && n.unescaped == name.to_s) }

    def struct_body?(d)
      c = enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::BlockNode, Prism::LambdaNode, Prism::DefNode)
      case c
      when nil then false
      when Prism::ClassNode then !d.receiver && (@families.any? { _1.equal?(c) } || struct_class?(c.constant_path, @news))
      when Prism::BlockNode then @news.any? { _1.block.equal?(c) } || !(@parent[c].is_a?(Prism::CallNode) && class_block?(c))
      else true
      end
    end

    # --- 添字と文字列 ---

    # 値が Struct でないとわかる式
    def other?(r) = r.nil? || (constant?(r) && !r.is_a?(Prism::SelfNode)) || [Prism::ArrayNode, Prism::HashNode, Prism::InterpolatedStringNode, Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::RangeNode, Prism::LambdaNode].any? { r.is_a?(_1) }

    # `s[i]`・`s[i] = v` を、s が Struct ならメンバーを読み書きする関数に。クラスに `[]` を定義すると、読めない形が増えるため
    def brackets
      @nodes.of(Prism::CallNode, Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode, Prism::IndexTargetNode).each do |n|
        case n
        when Prism::CallNode
          next if !%i[[] []=].include?(n.name) || @edits.key?(n) || (other?(n.receiver) && !n.receiver.is_a?(Prism::ConstantReadNode))

          as = n.arguments&.arguments || []
          raise GiveUp if as.empty?
          next if n.block || heredocs_in?(n)

          n.name == :[] ? read_index(n, as) : write_index(n, as)
        when Prism::IndexOperatorWriteNode, Prism::IndexOrWriteNode, Prism::IndexAndWriteNode then update_index(n)
        when Prism::IndexTargetNode then raise GiveUp unless other?(n.receiver)
        end
      end
    end

    def splatted?(as) = as.any? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) || a.is_a?(Prism::BlockArgumentNode) }

    REF = "def #{PREFIX}struct_ref(o, i) = o.is_a?(#{BASE}) ? o.#{PREFIX}ref(i) : o.class == Class ? #{PREFIX}out_of_model(\"[] of a class value\") : o[i]".freeze
    PUT = "def #{PREFIX}struct_set(o, i, v); if o.is_a?(#{BASE}); o.#{PREFIX}set(i, v); else; o[i] = v; end; v; end".freeze

    # `s[*i]`・`s&.[](i)` は書き換えないので、クラスに `[]`・`[]=` を残す
    def keep_brackets
      @brackets_kept = true
      nil
    end

    # 値として使われる Struct のクラスの名前。`k[1, 2]` の k になりうる
    def class_values
      @class_values_seen ||= @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && value_use?(n) && struct_class?(n, @news) }.map { |n| n.slice }.uniq
    end

    def value_use?(n)
      up = @parent[n]
      return false if up.is_a?(Prism::ClassNode) || up.is_a?(Prism::ConstantPathNode) || up.is_a?(Prism::WhenNode) || (up.is_a?(Prism::CallNode) && up.receiver.equal?(n))

      !(up.is_a?(Prism::ArgumentsNode) && @parent[up].is_a?(Prism::CallNode) && %i[is_a? kind_of? instance_of? include? == equal?].include?(@parent[up].name))
    end

    # `k[1, 2]`。k が Struct のクラスなら作り、ほかのクラスなら止める
    def class_index(n, as)
      list = text(n.arguments)
      k = temp
      # 後に書いたクラスは、まだない
      known = class_values.reject { |c| enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).nil? && @nodes.of(Prism::ClassNode, Prism::ConstantWriteNode).none? { |d| (d.is_a?(Prism::ClassNode) || d.is_a?(Prism::ConstantWriteNode)) && full_name(d).end_with?(c.delete_prefix("::")) && d.location.start_offset < n.location.start_offset } }
      return as.size == 1 ? read_one(text(n.receiver), as[0], list) : "#{text(n.receiver)}[#{list}]" if known.empty?

      "((#{k} = (#{text(n.receiver)})).class == Class ? (#{known.map { |c| "#{k} == #{c}" }.join(" || ")} ? #{k}.new(#{list}) : #{PREFIX}out_of_model(\"[] of a class value\")) : " \
        "#{as.size == 1 ? read_one(k, as[0], list) : "#{k}[#{list}]"})"
    end

    def read_index(n, as)
      if class_values.any? && !n.receiver.is_a?(Prism::ConstantReadNode) && !splatted?(as) && !n.safe_navigation? && as.none? { |a| descendants(a).any? { |x| x.is_a?(Prism::BlockNode) || x.is_a?(Prism::LocalVariableWriteNode) } }
        raise GiveUp if own_maker?

        @helpers[:ref] = REF if as.size == 1
        return @edits[n] = -> { class_index(n, as) }
      end
      return keep_brackets if splatted?(as) || n.safe_navigation?
      return if as.size != 1

      @helpers[:ref] = REF
      @edits[n] = -> { read_one(text(n.receiver), as[0], text(as[0])) }
    end

    # `r[key]`。文字列の `[]` が置く `$~` をファイルが読むなら、文字列にはその場で呼ぶ
    def read_one(r, key, list)
      return "#{PREFIX}struct_ref(#{r}, #{list})" unless sets_last_match?(key)

      o, i = temp, temp
      "(#{o} = (#{r}); #{i} = (#{list}); #{o}.is_a?(String) || #{o}.is_a?(Symbol) ? #{o}[#{i}] : #{PREFIX}struct_ref(#{o}, #{i}))"
    end

    def write_index(n, as)
      return keep_brackets if splatted?(as) || n.safe_navigation?
      return if as.size != 2

      @helpers[:put] = PUT
      @edits[n] = -> { "#{PREFIX}struct_set(#{text(n.receiver)}, #{text(as[0])}, #{text(as[1])})" }
    end

    # `s[i] += v` など
    def update_index(n)
      as = n.arguments&.arguments || []
      return if other?(n.receiver)
      raise GiveUp if as.size != 1 || splatted?(as) || n.safe_navigation? || heredocs_in?(n)

      @helpers[:ref] = REF
      @helpers[:put] = PUT
      @edits[n] = lambda do
        o, i = temp, temp
        read = "#{PREFIX}struct_ref(#{o} = (#{text(n.receiver)}), #{i} = (#{text(as[0])}))"
        put = ->(v) { "#{PREFIX}struct_set(#{o}, #{i}, #{v})" }
        case n
        when Prism::IndexOrWriteNode then "(#{read} || #{put.("(#{text(n.value)})")})"
        when Prism::IndexAndWriteNode then "(#{read} && #{put.("(#{text(n.value)})")})"
        else
          t = temp
          "(#{t} = #{read}; #{put.("#{t} #{n.binary_operator} (#{text(n.value)})")})"
        end
      end
    end

    # 式展開・puts・print・`.to_s` に渡した Struct を、文字列にする
    def texts
      @nodes.of(Prism::EmbeddedStatementsNode, Prism::CallNode).each do |n|
        case n
        when Prism::EmbeddedStatementsNode
          e = n.statements&.body
          shown(e[0]) if e&.size == 1 && !heredoc?(@parent[n])
        when Prism::CallNode
          if n.name == :display && n.receiver && n.arguments.nil? then shown(n.receiver)
          elsif %i[puts print].include?(n.name) && n.receiver.nil? then (n.arguments&.arguments || []).each { |e| listed(e, n.name) }
          elsif n.name == :to_s && n.receiver.nil? && n.arguments.nil? && enclosing(n, Prism::DefNode)
            text_helper
            @edits[n] = -> { "#{PREFIX}#{word}_text(self).to_s" }
          elsif n.name == :to_s && n.arguments.nil? && n.block.nil? && !n.safe_navigation? then shown(n.receiver)
          end
        end
      end
    end

    # 値が Struct でないとわかる呼び出し
    PLAIN = %i[to_s inspect size length count name join to_i to_f + - * / % == != < > <= >= nil? is_a? empty? any? all? include? format message upcase downcase to_a to_h members].freeze

    # puts・print の引数。`*xs` と、puts に渡した配列は、中の Struct も文字列にする
    def listed(e, name)
      if e.is_a?(Prism::SplatNode)
        return if simple_items?(e.expression)
        raise GiveUp if e.expression.nil? || heredocs_in?(e)

        name == :puts ? texts_helper : text_helper
        @edits[e] = -> { "*[#{inner(e)}].map { |v| #{PREFIX}#{word}_text#{"s" if name == :puts}(v) }" }
      elsif name == :puts && !heredocs_in?(e) && (e.is_a?(Prism::ArrayNode) ? !simple_items?(e) : listing?(e))
        texts_helper
        was = @edits[e]
        @edits[e] = -> { "#{PREFIX}#{word}_texts((#{was ? instance_exec(&was) : inner(e)}))" }
      else shown(e)
      end
    end

    # 中に Struct のない配列のリテラルか
    def simple_items?(e) = e.is_a?(Prism::ArrayNode) && e.elements.all? { |x| x.is_a?(Prism::ArrayNode) ? simple_items?(x) : other?(x) }

    # 配列かもしれない式か
    def listing?(e) = !other?(e) && !(e.is_a?(Prism::CallNode) && (PLAIN - %i[to_a + - *]).include?(e.name))

    def shown(e)
      return if other?(e) || heredocs_in?(e) || (e.is_a?(Prism::CallNode) && PLAIN.include?(e.name))

      text_helper
      was = @edits[e]
      @edits[e] = -> { "#{PREFIX}#{word}_text((#{was ? instance_exec(&was) : inner(e)}))" }
    end

    def texts_helper
      text_helper
      @helpers[:texts] = "def #{PREFIX}#{word}_texts(o) = o.is_a?(Array) ? o.flatten.map { |v| #{PREFIX}#{word}_text(v) } : #{PREFIX}#{word}_text(o)"
    end

    def text_helper
      @helpers[:text] = "def #{PREFIX}#{word}_text(o) = o.is_a?(#{base}) ? o.#{PREFIX}inspect : o"
    end

    def cyclic? = @nodes.any? { |n| (n.is_a?(Prism::CallNode) && (STORES.include?(n.name) || n.name.match?(/\A\w+=\z/))) || n.class.name.match?(/Index\w*WriteNode|CallOperatorWriteNode|CallOrWriteNode|CallAndWriteNode|IndexTargetNode|CallTargetNode/) }

    # `keyword_init: true` のクラスの inspect は、名前に続けて "(keyword_init: true)" と書く。クラスの値を見せうるファイルでは、そう書く
    # `self.inspect` を足す。見せるところは ClassTextPass（source_rewrite_class_texts.rb）が、その関数の呼び出しに書き出す
    def keyed_shown?
      keyed = @news.select { |n| n.arguments&.arguments&.last.then { |h| h.is_a?(Prism::KeywordHashNode) && h.elements.any? { |e| e.is_a?(Prism::AssocNode) && e.value.is_a?(Prism::TrueNode) } } }
      return false if keyed.empty?
      return true if names_written.include?(:const_get)

      names = @nodes.of(Prism::ConstantWriteNode, Prism::ClassNode).filter_map do |n|
        next n.constant_path.slice.split("::").last.to_sym if n.is_a?(Prism::ClassNode) && n.superclass

        n.name if n.is_a?(Prism::ConstantWriteNode) && keyed.any? { _1.equal?(n.value) }
      end
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode, Prism::CallNode, Prism::SelfNode).any? { |n| class_value?(n, names) && !unshown?(n) }
    end

    # names のクラスの値になりうる式か。`x.class` と、クラスの本体・クラスの関数の中の self・受け手のない inspect も数える
    def class_value?(n, names)
      case n
      when Prism::ConstantReadNode, Prism::ConstantPathNode then names.include?(n.name)
      when Prism::CallNode then n.name == :class && !only_rescued?(n.receiver) || (n.name == :inspect && n.receiver.nil? && class_self?(n))
      else class_self?(n)
      end
    end

    def class_self?(n)
      d = enclosing(n, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode)
      d = enclosing(d, Prism::DefNode, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::BlockNode) while d.is_a?(Prism::BlockNode) && @news.none? { _1.block.equal?(d) }
      d.is_a?(Prism::DefNode) ? !d.receiver.equal?(n) && singleton_def?(d) : !d.nil?
    end

    # クラスを並べた配列の代入 w の変数を、`ks[i].new(…)` だけに使うか
    def only_made?(w)
      w.is_a?(Prism::LocalVariableWriteNode) && @nodes.of(Prism::LocalVariableReadNode, Prism::LocalVariableTargetNode).select { _1.name == w.name }.all? do |r|
        at = @parent[r]
        at.is_a?(Prism::CallNode) && at.receiver.equal?(r) && at.name == :[] && (c = @parent[at]).is_a?(Prism::CallNode) && c.receiver.equal?(at) && c.name == :new
      end
    end

    # `mk = ->(k) { k.new(1) }; mk.call(K)` の呼び出し c。i 番目の引数を、`k.new(…)` だけに使うか
    def makes_only?(c, i)
      return false unless c.name == :call && c.receiver.is_a?(Prism::LocalVariableReadNode) && (bs = bindings(c.receiver)) && bs.size == 1 && bs[0].is_a?(Prism::LocalVariableWriteNode) && bs[0].value.is_a?(Prism::LambdaNode)

      l = bs[0].value
      ps = l.parameters.is_a?(Prism::BlockParametersNode) && l.parameters.parameters
      return false unless ps && ps.requireds.all?(Prism::RequiredParameterNode) && ps.compact_child_nodes.size == ps.requireds.size && (k = ps.requireds[i])

      descendants(l).all? do |x|
        next !x.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) || x.name != k.name unless x.is_a?(Prism::LocalVariableReadNode) && x.name == k.name

        (up = @parent[x]).is_a?(Prism::CallNode) && up.receiver.equal?(x) && up.name == :new
      end
    end

    # クラスの値 n を、中身を見せないところだけに使うか
    def unshown?(n)
      up = @parent[n]
      case up
      when Prism::CallNode then up.receiver.equal?(n) && (%i[new [] name to_s === == != equal? members keyword_init? attr_reader attr_accessor private public].include?(up.name) || @nodes.grep(Prism::DefNode).any? { _1.name == up.name })
      when Prism::ArgumentsNode then @parent[up].is_a?(Prism::CallNode) && (%i[is_a? kind_of? instance_of? == != equal? === include?].include?(@parent[up].name) || makes_only?(@parent[up], up.arguments.index(n)))
      when Prism::StatementsNode then @parent[up].is_a?(Prism::EmbeddedStatementsNode)
      when Prism::ArrayNode then only_made?(@parent[up])
      else [Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode, Prism::WhenNode, Prism::InNode].any? { up.is_a?(_1) }
      end
    end

    # to_h にブロックが渡りうるか
    def block_to_h?
      @nodes.of(Prism::CallNode, Prism::SymbolNode, Prism::SuperNode, Prism::ForwardingSuperNode, Prism::DefNode).any? do |n|
        case n
        when Prism::CallNode then n.name == :to_h && (n.block || n.arguments) && !(n.receiver.is_a?(Prism::ArrayNode) || n.receiver.is_a?(Prism::HashNode))
        when Prism::SymbolNode then n.unescaped == "to_h"
        when Prism::DefNode then n.name == :to_h && n.parameters
        else n.is_a?(Prism::SuperNode) && n.block && enclosing(n, Prism::DefNode)&.name == :to_h
        end
      end || @nodes.grep(Prism::CallNode).any? { |n| %i[send __send__ public_send].include?(n.name) && !n.arguments&.arguments&.first.is_a?(Prism::SymbolNode) }
    end

    # --- 親の代わりのクラス ---

    def source
      seen = names_written
      extra = IMPLICIT.dup
      # Object の <=> は、中で == を呼ぶ
      extra << :== if compared? || @nodes.grep(Prism::CallNode).any? { |n| %i[sort sort! min max minmax <=>].include?(n.name) }
      extra += %i[== eql? hash] if keyed?
      extra += %i[deconstruct deconstruct_keys] if @nodes.of(Prism::CaseMatchNode, Prism::MatchPredicateNode, Prism::MatchRequiredNode).any? { |n| n.is_a?(Prism::CaseMatchNode) || n.is_a?(Prism::MatchPredicateNode) || n.is_a?(Prism::MatchRequiredNode) }
      # 名前を実行時に決める呼び出し
      extra += LibraryPass.source("core_struct")[1].keys if @nodes.grep(Prism::CallNode).any? { |n| %i[send __send__ public_send].include?(n.name) && !(n.arguments&.arguments&.first.is_a?(Prism::SymbolNode)) }
      @keyed ||= @nodes.grep(Prism::KeywordHashNode).any? { |n| @parent[@parent[n]].then { |c| (c.is_a?(Prism::CallNode) && %i[new []].include?(c.name) && !struct?(c.receiver) && !struct_new?(c)) || c.is_a?(Prism::SuperNode) } }
      own = @keyed ? KEYWORDS : {}
      # Enumerable の to_a は each を使う。Struct の to_a は使わない
      if @nodes.grep(Prism::DefNode).any? { |n| n.name == :each && n.receiver.nil? }
        own = own.merge(OWN_EACH)
        extra << :to_a
      end
      own = own.merge(PLAIN_TO_H) unless block_to_h?
      own = own.merge(__sr_inspect: "def #{PREFIX}inspect = #{PREFIX}fields") unless cyclic?
      drop = []
      drop += %i[[] []=] unless @brackets_kept || defined_here?(:[]) || defined_here?(:[]=)
      drop << :to_s unless defined_here?(:to_s)
      library_class("core_struct", extra + (@keyed ? %i[__sr_keyed __sr_fill_keys] : []) + @helpers.keys.filter_map { { ref: :__sr_ref, put: :__sr_set, text: :__sr_inspect }[_1] }, own, drop)
    end
  end
end
