# frozen_string_literal: true

require_relative "source_rewrite_core_facts"
require_relative "source_rewrite_namespaces"

# モジュールの `def self.append_features` と `def initialize`（docs/decisions/2026-12-28-class-body-forms.md）
module SourceRewrite
  # モジュール自身の `append_features`。`super` で include されるので、`included` と同じところで動く。`super` を呼ばなければ include されない。
  #
  #   def self.append_features(b); super; b.extend(K); end     def self.included(b); nil; b.extend(K); end
  #   def self.append_features(b) = false                      （include M の M を消す）
  class AppendFeaturesPass < Pass
    include CoreFacts

    OTHERS = /\b(?:included|extended|prepended|extend_object|prepend_features|instance_method|singleton_methods|method_defined\?|singleton_method_added)(?!\w)/n

    private

    def plan
      defs = @nodes.grep(Prism::DefNode).select { _1.name == :append_features }
      return if defs.empty? || code.match?(OTHERS) || code.scan(/\bappend_features\b/n).size != defs.size

      homes = defs.map { |d| home(d) || raise(GiveUp) }
      raise GiveUp if homes.map(&:name).uniq.size != homes.size
      defs.zip(homes) { |d, m| edit(d, m) }
    end

    # トップレベルかモジュールの中の `module M` に直接書いた `def self.append_features(b)`
    def home(d)
      m = @parent[@parent[d]]
      ps = d.parameters
      return unless d.receiver.is_a?(Prism::SelfNode) && m.is_a?(Prism::ModuleNode) && d.body.is_a?(Prism::StatementsNode)
      return unless ps && ps.requireds.size == 1 && ps.requireds[0].is_a?(Prism::RequiredParameterNode) && ps.compact_child_nodes.size == 1
      # 同じ名前のモジュールがほかにあれば、include の行き先を取り違える
      return if @nodes.grep(Prism::ModuleNode).count { _1.name == m.name } != 1

      m
    end

    def edit(d, m)
      base = d.parameters.requireds[0].name
      supers = descendants(d.body).select { |n| n.is_a?(Prism::SuperNode) || n.is_a?(Prism::ForwardingSuperNode) }
      return cancel(d, m) if supers.empty?

      s = supers[0]
      at = d.body.body.index { _1.equal?(s) }
      raise GiveUp if supers.size != 1 || at.nil? || s.is_a?(Prism::SuperNode) && !(s.block.nil? && s.arguments&.arguments&.map(&:slice) == [base.to_s])
      raise GiveUp if descendants(d.body).any? { |n| n.respond_to?(:name) && n.name == base && n.class.name.match?(/LocalVariable\w*(?:Write|Target)Node\z/) }
      raise GiveUp unless d.body.body.take(at).all? { |x| x.is_a?(Prism::CallNode) && x.name == :extend && x.receiver&.slice == base.to_s && x.arguments&.arguments&.all?(Prism::ConstantReadNode) }

      @edits[s] = -> { "nil" }
      name = d.name_loc
      from = d.location.start_offset
      @edits[d] = -> { "#{@src.byteslice(from, name.start_offset - from)}included".b + render(name.end_offset, d.location.end_offset, d.compact_child_nodes.reject { _1.location.end_offset <= name.start_offset }) }
    end

    # `super` を呼ばないので、include しても何も起きない
    def cancel(d, m)
      raise GiveUp unless d.body.body.all? { constant?(_1) }

      uses = @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| n.name == m.name && !@parent[n].is_a?(Prism::ModuleNode) }
      mixed = uses.select { |n| (c = @parent[@parent[n]]).is_a?(Prism::CallNode) && @parent[n].is_a?(Prism::ArgumentsNode) && !%i[include? p puts < <= > >= == !=].include?(c.name) }
      calls = mixed.map { @parent[@parent[_1]] }.uniq(&:__id__)
      raise GiveUp unless calls.all? { |c| c.name == :include && c.receiver.nil? && c.block.nil? && [Prism::ClassNode, Prism::ModuleNode].include?(@parent[@parent[c]].class) }
      raise GiveUp if uses.any? { |n| [Prism::ConstantWriteNode, Prism::ArrayNode, Prism::LocalVariableWriteNode].include?(@parent[n].class) }

      calls.each do |c|
        kept = c.arguments.arguments.reject { |a| mixed.any? { _1.equal?(a) } }
        @edits[c] = -> { (kept.empty? ? "" : "include #{kept.map { inner(_1) }.join(", ")}") + "\n" * c.slice.b.count("\n") }
      end
      @edits[d] = -> { "\n" * d.slice.b.count("\n") }
    end
  end

  # モジュールの `initialize`。include したクラスに写す。NamespacePass の後なので、モジュールもクラスもトップレベルにある。
  #
  #   module M; def initialize(n) = @n = n; end; class K; include M; end
  #   module M; end; class K; include M; def initialize(n) = @n = n; end
  class MixinInitPass < Pass
    include CoreFacts
    include OneLine

    SEEN = /\b(?:instance_methods?|private_instance_methods|private_methods|method_defined\?|private_method_defined\?|source_location|owner|super_method|method_added|method|define_method|remove_method|undef_method|undef|alias|alias_method|prepend|refine|__LINE__|caller|caller_locations|backtrace|included|append_features|Class\.new|Module\.new|class_eval|module_eval|class_exec|module_exec|instance_eval|eval)(?!\w)/n

    private

    def plan
      inits = @nodes.grep(Prism::DefNode).select { |d| d.name == :initialize && d.receiver.nil? && enclosing(d, Prism::ClassNode, Prism::ModuleNode, Prism::SingletonClassNode).is_a?(Prism::ModuleNode) }
      return if inits.empty? || code.match?(SEEN)

      @classes = @nodes.grep(Prism::ClassNode).group_by { _1.constant_path.slice.to_sym }
      homes = inits.map { |d| enclosing(d, Prism::ModuleNode) }
      raise GiveUp if homes.map(&:name).uniq.size != homes.size || homes.any? { |m| !top?(m) || CORE_NAMES.include?(m.name) }
      raise GiveUp unless @classes.each_value.all? { |cs| cs.all? { top?(_1) } }

      @added = Hash.new { |h, k| h[k] = [] }.compare_by_identity
      @taken = []
      inits.zip(homes) { |d, m| move(d, m) }
      @added.each { |c, texts| @edits[c] = -> { "#{inner(c)}; #{texts.join("; ")}" } }
    end

    def top?(n) = @parent[@parent[n]].is_a?(Prism::ProgramNode)

    def move(d, m)
      raise GiveUp unless @parent[@parent[d]].equal?(m) && fixed_scope?(d)
      line = one_line(d) or raise GiveUp

      includes(m).each do |c, k|
        # 開き直した組み込みのクラスでは、組み込みの initialize が先に見つかる
        raise GiveUp if CORE_NAMES.include?(k.name)
        # 上のクラスがもう include していれば、2度目の include は何もしない
        raise GiveUp if above(k.name).any? { |up| includes(m).any? { |_, x| x.name == up } }
        raise GiveUp if @taken.include?(k.name) || d.location.start_offset > c.location.start_offset
        @taken << k.name

        own = @classes[k.name].flat_map { |x| descendants(x).grep(Prism::DefNode).select { |f| f.name == :initialize && f.receiver.nil? } }
        raise GiveUp if own.any? { |f| f.location.start_offset < c.location.start_offset && !within?(f, k) }

        calls = own.flat_map { |f| supers(f) }
        if calls.any?
          @added[c] << called_apart(d, line, m, k)
          calls.each { |s| @edits[s] = -> { "#{apart(m)}(#{super_arguments(s)})" } }
        end
        @added[c] << line if own.none? { within?(_1, k) }
      end
      @edits[d] = -> { "\n" * d.slice.b.count("\n") }
    end

    def supers(n) = descendants(n).select { |x| x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode) }

    # 自分の initialize の super が呼ぶ、モジュール m の initialize の名前
    def apart(m) = "#{PREFIX}initialize_#{m.name}"

    # モジュールの initialize を、名前を変えて写す文面。中の super は、上のクラスのない k では Object の initialize を呼ぶ
    def called_apart(d, line, m, k)
      raise GiveUp if d.parameters&.block || descendants(d).any? { |x| x.is_a?(Prism::YieldNode) || (x.is_a?(Prism::CallNode) && x.receiver.nil? && %i[block_given? __method__ binding proc lambda].include?(x.name) && x.block.nil?) }

      out = line.dup
      copy = Prism.parse(line.dup.force_encoding(@enc)).value.statements.body[0]
      inner = []
      copy.breadth_first_search { |x| inner << x if x.is_a?(Prism::SuperNode) || x.is_a?(Prism::ForwardingSuperNode); false }
      raise GiveUp if inner.any? && (k.superclass || @nodes.grep(Prism::ModuleNode).count { |x| x.name == m.name } != 1 || includes_of(k) != 1)

      inner.sort_by { |x| -x.location.start_offset }.each { |x| out[x.location.start_offset, x.location.length] = root_call(x, copy) }
      out.sub(/\Adef\s+initialize/n, "def #{apart(m)}".b)
    end

    def includes_of(k) = @classes[k.name].sum { |x| descendants(x).count { |n| n.is_a?(Prism::CallNode) && n.receiver.nil? && %i[include prepend].include?(n.name) } }

    # Object の initialize を呼ぶ super
    def root_call(x, d)
      raise GiveUp if x.is_a?(Prism::SuperNode) && x.arguments || x.block

      ps = d.parameters
      return "(nil)".b if x.is_a?(Prism::SuperNode) || ps.nil?
      raise GiveUp unless ps.compact_child_nodes == [ps.rest] && ps.rest.is_a?(Prism::RestParameterNode)

      "([*#{ps.rest.name}].empty? ? nil : raise(ArgumentError, \"wrong number of arguments (given \#{[*#{ps.rest.name}].size}, expected 0)\"))".b
    end

    # super が渡す引数の文面
    def super_arguments(s)
      raise GiveUp if s.block || heredocs_in?(s)
      return (s.arguments&.arguments || []).map { |a| a.is_a?(Prism::ForwardingArgumentsNode) ? raise(GiveUp) : text(a) }.join(", ") if s.is_a?(Prism::SuperNode)

      d = enclosing(s, Prism::DefNode)
      raise GiveUp unless enclosing(s, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode).equal?(d)

      (passed_on(d) || raise(GiveUp)).join(", ")
    end

    def within?(n, k) = n.location.start_offset.between?(k.location.start_offset, k.location.end_offset)

    def above(name)
      up = @classes[name]&.filter_map(&:superclass)&.first
      return [] if up.nil?
      raise GiveUp unless up.is_a?(Prism::ConstantReadNode)

      [up.name, *above(up.name)]
    end

    # モジュール m を include する [文, クラス]。クラスの本体に直接書いたものだけ。extend なら initialize は使われない
    def includes(m)
      @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| n.name == m.name && @parent[n].is_a?(Prism::ArgumentsNode) }.filter_map do |n|
        c = @parent[@parent[n]]
        next if c.is_a?(Prism::CallNode) && %i[include? extend is_a? kind_of? === p puts].include?(c.name)

        k = @parent[@parent[c]]
        raise GiveUp unless c.is_a?(Prism::CallNode) && c.name == :include && c.receiver.nil? && c.arguments.arguments.size == 1 && k.is_a?(Prism::ClassNode) && !heredocs_in?(c)
        [c, k]
      end
    end

    # 写した先でも同じものを指すか（定数とクラス変数は、書いた場所からたどる）
    def fixed_scope?(d)
      written = @nodes.grep(Prism::ConstantWriteNode).map(&:name)
      descendants(d).none? { |n| n.class.name.include?("ClassVariable") || n.is_a?(Prism::ConstantReadNode) && written.include?(n.name) }
    end
  end
end
