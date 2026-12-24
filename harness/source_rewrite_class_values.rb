# frozen_string_literal: true

require_relative "source_rewrite_forms"

module SourceRewrite
  # 値 k が、クラス c か。`==` を定義したファイルでは、それを呼ばない形にする
  module ClassTest
    private

    # トップレベルに名前だけで書いたクラスか。ほかは、名前だけではどこからでも読めるとは限らない
    def top_class?(c) = c.constant_path.is_a?(Prism::ConstantReadNode) && @parent[@parent[c]].is_a?(Prism::ProgramNode)

    def same(k, c) = method_names.include?(:==) ? "#{c}.equal?(#{k})" : "#{k} == #{c}"
  end

  # 値にしたクラスにブロックを渡す `k.new(…) { … }`（docs/decisions/2026-12-24-builtin-blocks.md）。
  #
  # InitPass と同じく、ファイルのクラスの initialize を `__sr_init` に変え、`k.new` を、k がどのクラスかで分ける。
  #
  #   k.new(1) { |x| x }
  #   → (t = k; t == A || t == B ? (o = t.new; o.__sr_init(1) { |x| x }; o) : t == Array ? Array.new(1) { |x| x } : … : 対象外)
  class DynamicNewPass < InitPass
    include ClassTest

    # `new` にブロックを渡せる組み込みのクラスのうち、文面に出てくるもの
    BUILT = { Array: "Array.new", Hash: "Hash.new", Proc: "proc", String: "String.new" }.freeze

    # `self.new` は、クラスで分けるので隠れない
    REFUSED = Regexp.new(HIDDEN.source.sub('|\\bself\\.new\\b', ""), HIDDEN.options)

    private

    def plan
      built, own = @nodes.grep(Prism::ClassNode).partition { |c| CORE_NAMES.include?(c.name) }
      @classes = own.group_by(&:name)
      return if built.any? { |c| descendants(c).any? { |d| d.is_a?(Prism::DefNode) && d.name == :initialize } }

      news = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :new }
      dynamic = news.reject { |n| fixed?(n.receiver) }
      return unless dynamic.any? { |n| n.block.is_a?(Prism::BlockNode) }
      return if @src.include?("BasicObject") || dynamic.any? { |n| (n.receiver.nil? && !class_self?(n)) || n.safe_navigation? || heredocs_in?(n) || (n.block && !n.block.is_a?(Prism::BlockNode)) || nested?(n) }
      return if @nodes.any? { |n| n.is_a?(Prism::CallNode) && (n.name == :initialize || (n.name == :instance_eval && n.block.nil?)) } || method_names.include?(:new)
      return unless (@family = initialized) && (@inits.empty? || !code.match?(REFUSED)) && news.all? { |n| n.block.nil? || passable?(n.block) }

      @inits.each { |d| @edits[d] = -> { @src.byteslice(d.location.start_offset, d.name_loc.start_offset - d.location.start_offset) + "#{PREFIX}init".b + render(d.name_loc.end_offset, d.location.end_offset, d.compact_child_nodes) } }
      news.each do |n|
        if dynamic.include?(n) then @edits[n] = -> { dynamic_text(n) }
        elsif @family.include?(n.receiver.name) then @edits[n] = -> { new_text(n) }
        end
      end
    end

    # initialize を持つ（継承した）クラスの名前。InitPass と同じ条件で名前を変えられなければ nil
    def initialized
      cs = @classes.values.flatten
      @inits = cs.flat_map { |c| (c.body.is_a?(Prism::StatementsNode) ? c.body.body : []).select { |d| d.is_a?(Prism::DefNode) && d.name == :initialize } }
      return unless @inits.size == @nodes.count { |d| d.is_a?(Prism::DefNode) && d.name == :initialize }

      owners = @classes.select { |_, k| k.any? { |c| has_init?(c, @classes, @inits) } }.keys
      return unless owners.all? { |c| @classes[c].size == 1 && plain_parent?(@classes[c][0], @classes.keys) }
      return if @inits.any? { |d| supers(d).any? && !inherits_init?(owner_class(d), @classes, @inits) }

      owners
    end

    def fixed?(r) = r.is_a?(Prism::ConstantPathNode) || (r.is_a?(Prism::ConstantReadNode) && !renamed?(r.name))

    # `K = Array` のように、クラスを別の名前にした定数か
    def renamed?(name) = @nodes.any? { |w| w.is_a?(Prism::ConstantWriteNode) && w.name == name && w.value.is_a?(Prism::ConstantReadNode) }

    # クラスの関数の中の、レシーバのない `new`
    def class_self?(n)
      d = enclosing(n, Prism::DefNode)
      d && owner_class(d) && singleton_def?(d) && @classes.key?(owner_class(d).name)
    end

    # n の k になりうるクラス。n より後ろに書いたクラスは、対象外で止まる枝に任せる（ブロックのない new には、その枝がない）
    def known(names, n)
      own = own_class(n)
      names = names.select { |c| family_of(own).include?(c) } if own
      # 自分が initialize を持つクラスなら、クラスを比べない
      return names if own && @family.include?(own)
      raise GiveUp unless names.all? { |c| top_class?(@classes[c][0]) }

      if n.block.nil? && enclosing(n, Prism::DefNode, Prism::BlockNode, Prism::LambdaNode)
        # 後ろのクラスより先に、n が動かないときだけ
        late = names.map { |c| @classes[c][0] }.select { |c| c.location.start_offset > n.location.start_offset }.max_by { |c| c.location.start_offset }
        raise GiveUp unless late.nil? || defines_only?(late)

        return names
      end

      names.select { |c| @classes[c][0].location.start_offset < n.location.start_offset }
    end

    # クラスの関数の中の `new` と、メソッドの中の `self.class.new` なら、書いてあるクラスの名前（値は、そのクラスか、継承したクラス）
    def own_class(n)
      d = enclosing(n, Prism::DefNode)
      r = n.receiver
      return unless d && owner_class(d) && @classes.key?(owner_class(d).name)

      by_class = r.is_a?(Prism::CallNode) && r.name == :class && r.arguments.nil? && (r.receiver.nil? || r.receiver.is_a?(Prism::SelfNode))
      owner_class(d).name if by_class ? !singleton_def?(d) : singleton_def?(d) && (r.nil? || r.is_a?(Prism::SelfNode))
    end

    # name と、それを継承したクラス
    def family_of(name)
      [name] + @classes.select { |_, k| k[0].superclass.is_a?(Prism::ConstantReadNode) && k[0].superclass.name == name }.keys.flat_map { |c| family_of(c) }
    end

    # 継承をたどった先の、このファイルにないクラス（なければ nil）
    def root_of(name)
      name = @classes[name][0].superclass&.then { |u| u.is_a?(Prism::ConstantReadNode) ? u.name : :"" } while @classes.key?(name)
      name
    end

    # 引数の文面を2度書くので、中にもう1つあると長くなる
    def nested?(n) = descendants(n).any? { |x| !x.equal?(n) && x.is_a?(Prism::CallNode) && x.name == :new && !fixed?(x.receiver) }

    def dynamic_text(n)
      k = temp
      args = n.arguments ? "(#{text(n.arguments)})" : ""
      arms = []
      recv = n.receiver ? text(n.receiver) : "self"
      family = known(@family, n)
      # 自分のクラスの new なら、値はいつも、initialize を持つクラス
      own = @family.include?(own_class(n))
      unless family.empty? && !own
        o = temp
        made = n.block && breaks(n.block.body).any? ? broken_text(n, o, "#{k}.new") : "(#{o} = #{k}.new; #{o}.#{PREFIX}init#{args}#{" #{text(n.block)}" if n.block}; #{o})"
        return "(#{k} = (#{recv}); #{made})" if own

        arms << "#{family.map { |c| same(k, c) }.join(" || ")} ? #{one_line(made)} : "
      end
      # 引数を取る組み込みのクラスの new は、クラスの名前を書いた形だけを意味論が読む
      BUILT.each_key { |c| arms << "#{same(k, c)} ? #{c}.new#{args} : " if seen?(c) && c != :Proc } if n.block.nil? && n.arguments&.arguments&.size == 1 && !own_class(n)
      return "(#{k} = (#{recv}); #{arms.join}#{k}.new#{args})" unless n.block

      breaks(n.block.body).each { |x| @edits.delete(x) }
      block = block_line(n.block)

      BUILT.each { |c, make| arms << "#{same(k, c)} ? #{c == :Array && n.arguments.nil? ? "[]" : "#{make}#{args}#{" #{block}" unless c == :String}"} : " if seen?(c) && !own_class(n) && (c == :Array || c == :String || n.arguments.nil?) }
      # initialize のないクラスは、ブロックを使わない
      own = known(@classes.keys, n) - @family
      # Array と Hash を継承したクラスは、組み込みの initialize がブロックを使う
      own.select { |c| %i[Array Hash].include?(root_of(c)) }.each { |c| arms << "#{same(k, c)} ? #{c}.new#{args}#{" #{block}" unless root_of(c) == :Array && n.arguments.nil?} : " }
      plain = own.select { |c| ignores_block?(c) }
      arms << "#{plain.map { |c| same(k, c) }.join(" || ")} ? #{k}.new#{args} : " unless plain.empty?
      "(#{k} = (#{recv}); #{arms.join}#{PREFIX}out_of_model(\"new with a block on another class value\"))"
    end

    # `class A < Array` の new は、Array の initialize がブロックを使う
    def ignores_block?(name, seen = [])
      return false if seen.include?(name)

      @classes[name].filter_map(&:superclass).all? do |up|
        up.is_a?(Prism::ConstantReadNode) && (@classes.key?(up.name) ? ignores_block?(up.name, seen + [name]) : up.name == :Object || CORE_ERRORS.include?(up.name))
      end
    end

    # ブロックの文面を1行にする（ブロックだけでは読めないので、呼び出しにしてから）
    def block_line(b) = one_line("f #{text(b)}".b).delete_prefix("f ")

    def seen?(c) = @nodes.any? { |n| n.is_a?(Prism::ConstantReadNode) && n.name == c }
  end

  # 値にしたクラスの関数にブロックを渡す `k.f(…) { … }`。k がどのクラスかで、`C.f(…) { … }` に分ける
  class ClassValueCallPass < Pass
    include ClassTest

    private

    def plan
      defs = @nodes.select { |d| d.is_a?(Prism::DefNode) && singleton_def?(d) && owner_class(d) }.group_by(&:name)
      return if defs.empty? || code.match?(/\b(?:define_singleton_method|singleton_class|extend|Class\.new|method_missing|BasicObject)\b/n)

      @classes = @nodes.grep(Prism::ClassNode).group_by(&:name)
      others = @nodes.select { |d| d.is_a?(Prism::DefNode) && !(singleton_def?(d) && owner_class(d)) }.map(&:name)
      @nodes.each do |n|
        next unless n.is_a?(Prism::CallNode) && n.block.is_a?(Prism::BlockNode) && defs.key?(n.name) && !others.include?(n.name) && n.name != :new
        next if n.receiver.nil? || n.safe_navigation? || n.receiver.is_a?(Prism::SelfNode) || n.receiver.is_a?(Prism::ConstantReadNode) || n.receiver.is_a?(Prism::ConstantPathNode) || heredocs_in?(n)

        owners = @classes.keys.select { |c| responds?(c, defs[n.name].map { |d| owner_class(d).name }) }
        next unless owners.all? { |c| top_class?(@classes[c][0]) }

        # 後ろに書いたクラスは、まだないことがあるので、対象外で止まる枝に任せる
        owners = owners.select { |c| @classes[c][0].location.start_offset < n.location.start_offset }
        @edits[n] = -> { call_text(n, owners) } unless owners.empty? || owners.size > 6
      end
    end

    def responds?(name, owners)
      while name
        return true if owners.include?(name)

        up = @classes[name]&.filter_map(&:superclass)&.first
        name = up.is_a?(Prism::ConstantReadNode) ? up.name : nil
      end
      false
    end

    def call_text(n, owners)
      k = temp
      call = one_line("#{n.name}#{"(#{text(n.arguments)})" if n.arguments} #{text(n.block)}")
      "(#{k} = (#{text(n.receiver)}); #{owners.map { |c| "#{same(k, c)} ? #{c}.#{call} : " }.join}#{PREFIX}out_of_model(\"a class method with a block on another value\"))"
    end
  end
end
