# frozen_string_literal: true

require_relative "source_rewrite_method_table"

module SourceRewrite
  # クラスの本体の外でモジュールを混ぜる書き方と、どこにも混ぜないモジュール（docs/decisions/2026-12-29-short-forms.md）
  #
  #   module M; def f = 1; end; o = K.new
  #   o.extend(M); p o.is_a?(M)           def o.f = 1; def o.__sr_is_M = true; p (o.is_a?(M) || o.respond_to?(:__sr_is_M))
  #   include Units                       Scale = Units::Scale                    （Units の本体が定数だけのとき）
  #   module N; def g = super; end        module N; def g = __sr_out_of_model("…"); end   （N をどこでも使わないとき）
  class MixedObjectPass < Pass
    include MethodTable

    # 混ぜたことや、メソッドの置き場所の違いを見せるもの
    HIDDEN = /\b(?:clone|dup|Marshal|extended|include\?|instance_variable_get|instance_variable_set|instance_variables|remove_instance_variable|public_send|__send__|send|undef|alias|alias_method|class_eval|module_eval|prepend)(?!\w)/n

    private

    def plan
      return if @nodes.grep(Prism::ModuleNode).empty?

      %i[unused_modules constant_includes object_extends].each do |step|
        kept = @edits.dup
        send(step)
      rescue GiveUp
        @edits.replace(kept)
      end
    end

    def modules = spaces.select { |_, cs| cs.all?(Prism::ModuleNode) }

    # --- どこにも混ぜないモジュールの super ---

    def unused_modules
      modules.each do |name, cs|
        next if @nodes.any? { |n| n.respond_to?(:name) && n.name == name && n.class.name.match?(/Constant/) && cs.none? { |c| c.constant_path.equal?(n) } } || code.match?(/\b(?:const_get|constants|Module|ObjectSpace|eval)\b/n)
        next unless cs.all? { |c| body_of(c).any? && body_of(c).all? { |d| d.is_a?(Prism::DefNode) && d.receiver.nil? } }

        cs.flat_map { |c| descendants(c) }.each do |s|
          @edits[s] = -> { "#{PREFIX}out_of_model(\"super in a module that nothing mixes in\")" } if s.is_a?(Prism::SuperNode) || s.is_a?(Prism::ForwardingSuperNode)
        end
      end
    end

    # --- トップレベルの include。定数だけのモジュール ---

    def constant_includes
      @root.statements.body.each do |s|
        next unless s.is_a?(Prism::CallNode) && s.name == :include && s.receiver.nil? && s.block.nil? && arguments(s).size == 1

        path = arguments(s)[0]
        names = path.slice.b.match?(/\A[A-Z]\w*(?:::[A-Z]\w*)*\z/n) ? path.slice.split("::").map(&:to_sym) : next
        opened = @nodes.grep(Prism::ModuleNode).select { |m| path_of(m) == names }
        next unless opened.size == 1 && opened[0].location.end_offset < s.location.start_offset

        writes = body_of(opened[0])
        next unless writes.any? && writes.all? { |w| w.is_a?(Prism::ConstantWriteNode) } && !shown? && !code.match?(/\b(?:const_\w+|constants|included)(?!\w)/n) && !tested?(path)
        # 同じ名前の定数が、トップレベルかほかの include にあれば、どれが見つかるかが変わる
        next if writes.any? { |w| CORE_NAMES.include?(w.name) || top_constant?(w.name) } || included_twice?(s)
        # `Symbol::X` のように、ほかのクラスを通して読む形
        next if @nodes.any? { |n| n.is_a?(Prism::ConstantPathNode) && writes.any? { |w| w.name == n.name } && n.parent&.slice != path.slice && !own_constant?(n) }

        @edits[s] = -> { writes.map { |w| "#{w.name} = #{path.slice}::#{w.name}" }.join("; ") }
      end
    end

    # `K::X` の X を、K の本体で代入しているか
    def own_constant?(n)
      names = n.parent&.slice.to_s.split("::").map(&:to_sym)
      @nodes.of(Prism::ClassNode, Prism::ModuleNode).any? { |c| path_of(c) == names && body_of(c).any? { |w| w.is_a?(Prism::ConstantWriteNode) && w.name == n.name } }
    end

    # モジュールの値そのものを、include と `M::X` のほかで使うか
    def tested?(path)
      @nodes.any? { |n| n.class == path.class && n.name == path.name && !n.equal?(path) && !@parent[n].is_a?(Prism::ConstantPathNode) && !@parent[n].is_a?(Prism::ModuleNode) }
    end

    def path_of(c)
      up = enclosing(c, Prism::ClassNode, Prism::ModuleNode)
      (up ? path_of(up) : []) + c.constant_path.slice.split("::").map(&:to_sym)
    end

    def top_constant?(name)
      @nodes.any? { |n| (n.is_a?(Prism::ConstantWriteNode) || n.is_a?(Prism::ConstantTargetNode)) && n.name == name && enclosing(n, Prism::ClassNode, Prism::ModuleNode).nil? } || spaces.key?(name)
    end

    def included_twice?(s) = @root.statements.body.any? { |x| !x.equal?(s) && x.is_a?(Prism::CallNode) && x.name == :include && x.receiver.nil? }

    # --- トップレベルの変数のオブジェクトの extend ---

    def object_extends
      sites = @nodes.grep(Prism::CallNode).select { |c| c.name == :extend && !c.receiver.nil? && !c.receiver.is_a?(Prism::SelfNode) && !c.receiver.is_a?(Prism::ConstantReadNode) }
      return if sites.empty?
      raise GiveUp if shown? || code.match?(HIDDEN) || sites.any? { |c| !plain_site?(c) } || frozen? || sites.map { |c| [c.receiver.name, arguments(c)[0].name] }.uniq!
      raise GiveUp if @nodes.of(Prism::DefNode, Prism::SingletonClassNode).any? { |n| (n.is_a?(Prism::DefNode) ? n.receiver : n.expression).is_a?(Prism::LocalVariableReadNode) }

      mixed = sites.map { |c| arguments(c)[0].name }.uniq
      raise GiveUp if type_tests?(mixed) || %i[respond_to? is_a? kind_of? extend new].intersect?(method_names)

      sites.each do |c|
        m = arguments(c)[0].name
        # 上のメソッドは、置き換わる前の super や、クラスの可視性に関わらない
        texts = body_of(spaces[m][0]).map { |d| singleton(d, c.receiver.name) }
        @edits[c] = -> { "#{[*texts, "def #{c.receiver.name}.#{mark(m)} = true"].join("; ")}" }
      end
      @nodes.grep(Prism::CallNode).each do |n|
        next unless %i[is_a? kind_of?].include?(n.name) && mixed.include?(arguments(n)[0].then { |a| a.name if a.is_a?(Prism::ConstantReadNode) })

        r = n.receiver
        x = temp unless r.nil? || r.is_a?(Prism::LocalVariableReadNode) || r.is_a?(Prism::SelfNode)
        at = x || (r && r.slice)
        @edits[n] = -> { "(#{"#{x} = #{text(r)}; " if x}#{"#{at}." if at}is_a?(#{arguments(n)[0].name}) || #{at || "self"}.respond_to?(:#{mark(arguments(n)[0].name)}))" }
      end
    end

    # 凍結したオブジェクトの extend は例外になる
    def frozen? = @nodes.grep(Prism::CallNode).any? { |c| c.name == :freeze && !constant?(c.receiver) && !c.receiver.is_a?(Prism::StringNode) && !c.receiver.is_a?(Prism::ArrayNode) }

    def mark(name) = "#{PREFIX}is_#{name}"

    # `o.extend(M)` が、トップレベルの文で、o は一度だけこのファイルのクラスの new を入れる変数で、M は def だけのモジュールか
    def plain_site?(c)
      r = c.receiver
      return false unless r.is_a?(Prism::LocalVariableReadNode) && top?(c) && !@parent[c].body.last.equal?(c) && c.block.nil? && arguments(c).size == 1 && arguments(c)[0].is_a?(Prism::ConstantReadNode)

      writes = @nodes.select { |n| n.class.name.match?(/LocalVariable\w*(?:Write|Target)Node/) && n.name == r.name }
      return false unless writes.size == 1 && writes[0].is_a?(Prism::LocalVariableWriteNode) && top?(writes[0]) && object?(writes[0].value)

      cs = modules[arguments(c)[0].name]
      # もう上のクラスに混ぜてあるモジュールの extend は、何も変えない
      return false if ups(writes[0].value.receiver.name).include?(arguments(c)[0].name)

      cs&.size == 1 && cs[0].location.end_offset < c.location.start_offset && body_of(cs[0]).all? { |d| copied?(d) }
    end

    # このファイルのクラスを new した値か
    def object?(v)
      return false unless v.is_a?(Prism::CallNode) && v.name == :new && v.receiver.is_a?(Prism::ConstantReadNode) && (cs = spaces[v.receiver.name]) && cs.all?(Prism::ClassNode)

      sup = cs.filter_map(&:superclass)
      sup.empty? || sup.all? { |s| s.is_a?(Prism::ConstantReadNode) && spaces.key?(s.name) && !CORE_NAMES.include?(s.name) }
    end

    # def を、そのまま `def o.f` にしてよいか。モジュールの中の定数と、super は、置き場所で変わる
    def copied?(d)
      d.is_a?(Prism::DefNode) && d.receiver.nil? && !HOOK_DEFS.include?(d.name) && d.name != :respond_to_missing? && d.name != :method_missing && !heredocs_in?(d) &&
        descendants(d).none? { |n| [Prism::SuperNode, Prism::ForwardingSuperNode, Prism::DefNode, Prism::ClassVariableReadNode, Prism::ClassVariableWriteNode].include?(n.class) && !n.equal?(d) }
    end

    # `case o; when M`・`M === o` などで混ぜたモジュールを調べる形
    def type_tests?(mixed)
      @nodes.grep(Prism::ConstantReadNode).any? do |n|
        next false unless mixed.include?(n.name)

        up = @parent[n]
        up = @parent[up] if up.is_a?(Prism::ArgumentsNode)
        !(up.is_a?(Prism::ModuleNode) || up.is_a?(Prism::CallNode) && !up.receiver.equal?(n) && %i[is_a? kind_of? extend include].include?(up.name))
      end
    end

    def singleton(d, var)
      from = d.location.start_offset
      at = d.name_loc.start_offset - from
      one_line(d.slice.dup.insert(d.slice.byteslice(0, at).size, "#{var}."))
    end
  end
end
