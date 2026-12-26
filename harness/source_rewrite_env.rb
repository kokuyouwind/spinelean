# frozen_string_literal: true

require_relative "source_rewrite_core_bases"

module SourceRewrite
  # InputPass が Hash の呼び出しに直せない ENV の使い方（docs/decisions/2026-12-25-env-object.md）。
  #
  #   ENV.update("A" => "1")       class Env__sr; …; end; ENV__sr = Env__sr.new; ENV__sr.update("A" => "1")
  #   show(ENV)                    show(ENV__sr)
  #
  # 代わりのクラスは harness/library_sources/env.rb。
  class EnvPass < Pass
    include Prelude
    include LibraryClass

    REFUSED = { dup: "Cannot dup ENV, use ENV.to_h to get a copy of ENV as a hash", clone: "Cannot clone ENV, use ENV.to_h to get a copy of ENV as a hash", freeze: "cannot freeze ENV" }.freeze
    # 代わりのクラスにないが、ふつうのオブジェクトとして同じに動くもの
    PLAIN = %i[nil? is_a? kind_of? == != equal? ! then tap].freeze
    # ENV が入っているかもしれない値に呼ぶと、代わりのクラスだとわかるもの
    SEEN = %i[dup clone freeze frozen? hash object_id instance_of? singleton_class respond_to? method methods to_hash].freeze
    # クラスに定義できない名前と、freeze のあるファイルでブロックつきでは読めない名前
    RENAMED = { to_hash: :to_h, update: :__sr_update, merge!: :__sr_update }.freeze
    # 文面に名前がなくても、組み込みの操作が呼ぶもの
    IMPLICIT = %i[include __sr_library each inspect to_s to_h].freeze
    TO_HASH = %i[merge merge! update replace].freeze
    HIDDEN = /\b(?:ObjectSpace|instance_eval|instance_exec|Ractor|Thread|Fiber|binding|instance_variables|define_singleton_method|method_missing|ancestors|instance_methods?|prepend|refine|BasicObject|Env__sr)\b/n

    # ほかのプロセスは、書き換えた ENV を受け取らない
    PROCESSES = %i[system spawn exec fork popen popen2 popen2e popen3 capture2 capture2e capture3 pipeline `].freeze

    def self.defined = LibraryPass.source("env")[1].keys

    private

    def plan
      uses = @nodes.of(Prism::ConstantReadNode, Prism::ConstantPathNode).select { |n| (n.is_a?(Prism::ConstantReadNode) || n.is_a?(Prism::ConstantPathNode)) && n.name == :ENV }
      return if uses.empty?
      raise GiveUp if code.match?(HIDDEN) || @nodes.any? { |n| other_env?(n) || processes?(n) }

      direct, rest = uses.partition { |n| (c = @parent[n]).respond_to?(:receiver) && c.receiver.equal?(n) }
      copied, rest = rest.partition { |n| hash_wanted?(n) }
      raise GiveUp if rest.any? && escapes?

      direct.each { |n| call(n, @parent[n]) }
      if rest.any?
        classes
        hashes
        guard_messages(%w[Env__sr])
      end
      (uses - copied).each { |n| @edits[n] = -> { "ENV__sr" } }
      copied.each { |n| @edits[n] = -> { "ENV__sr.to_h" } }
      (@extra ||= []) << :to_h
      prepend_definitions { "#{library_class("env", IMPLICIT + @extra.to_a, { **unknown, **(rest.any? && code.match?(/\brescue\b/n) ? absent : {}) })}; ENV__sr = Env__sr.new;#{" def #{PREFIX}env_class(x) = x.is_a?(Env__sr) ? Object : x.class;" if @asked}#{" def #{PREFIX}env_hash(x) = x.is_a?(Env__sr) ? x.to_h : x;" if @wanted}" }
    end

    # to_hash で Hash に変換される所（`h.merge(ENV)`・`Hash(ENV)`・`f(**ENV)`）
    def hash_wanted?(n)
      up = @parent[n]
      return up.is_a?(Prism::AssocSplatNode) unless up.is_a?(Prism::ArgumentsNode)

      hash_call?(@parent[up])
    end

    def hash_call?(c)
      return false unless c.is_a?(Prism::CallNode)
      return c.name == :Hash if c.receiver.nil?
      return c.receiver.is_a?(Prism::ConstantReadNode) && c.receiver.name == :Hash if c.name == :[]

      TO_HASH.include?(c.name) && !env?(c.receiver)
    end

    def env?(n) = n.is_a?(Prism::ConstantReadNode) && n.name == :ENV

    # 値として渡した ENV が、代わりのクラスだとわかりうるか
    def escapes?
      @nodes.of(Prism::SymbolNode, Prism::CallNode).any? do |n|
        case n
        when Prism::SymbolNode then SEEN.include?(n.unescaped.b.to_sym) && code.match?(/send\b/n)
        when Prism::CallNode then seen?(n)
        end
      end
    end

    def seen?(n) = SEEN.include?(n.name) && !told?(n.receiver)

    # ENV にないメソッドの NoMethodError の文にはアドレスが出るので、ENV かもしれない値に呼ぶ名前は、呼べば対象外で止まるように定義する
    def absent
      names = @nodes.grep(Prism::CallNode).filter_map { |n| n.name if !told?(n.receiver) && !answers?(n.name) }.uniq
      names.to_h { |m| [m, "def #{m}(#{m.end_with?("=") && m.match?(/\w=\z/) ? "v" : "*"}) = #{PREFIX}out_of_model(\"a method that ENV does not have\")"] }
    end

    def answers?(name)
      EnvPass.defined.include?(name) || RENAMED.key?(name) || Enumerable.method_defined?(name) || Object.method_defined?(name)
    end

    # ENV かもしれない値の `x.class` は Object
    def classes
      @nodes.grep(Prism::CallNode).each do |n|
        next unless n.is_a?(Prism::CallNode) && n.name == :class && n.arguments.nil? && !n.safe_navigation? && !told?(n.receiver)

        @asked = true
        @edits[n] = -> { "#{PREFIX}env_class(#{text(n.receiver)})" }
      end
    end

    # ENV かもしれない値を、Hash に変換される所に渡す形
    def hashes
      @nodes.each do |n|
        next if told?(n) || env?(n) || n.is_a?(Prism::KeywordHashNode) || n.is_a?(Prism::SplatNode) || !hash_wanted?(n)

        @wanted = true
        edit = @edits[n]
        @edits[n] = -> { "#{PREFIX}env_hash(#{edit ? instance_exec(&edit) : inner(n)})" }
      end
    end

    # to_str も to_hash も定義していないファイルでは、String や Hash でないものは変換できない
    def unknown
      return {} if code.match?(/\bto_(?:str|hash)\b(?!\s*==)/n) && @nodes.of(Prism::DefNode, Prism::SymbolNode).any? { |n| (n.is_a?(Prism::DefNode) && %i[to_str to_hash].include?(n.name)) || (n.is_a?(Prism::SymbolNode) && %w[to_str to_hash].include?(n.unescaped)) }

      { "#{PREFIX}env_other": "def #{PREFIX}env_other(v) = nil", "#{PREFIX}env_unknown": "def #{PREFIX}env_unknown(x, name) = raise(TypeError, \"no implicit conversion of \#{x.class} into \#{name}\")" }
    end

    # `M::ENV` や、ENV への代入・定義
    def processes?(n) = n.is_a?(Prism::XStringNode) || n.is_a?(Prism::InterpolatedXStringNode) || (n.is_a?(Prism::CallNode) && PROCESSES.include?(n.name))

    def other_env?(n)
      case n
      when Prism::ConstantPathNode then n.name == :ENV && !n.parent.nil?
      when Prism::ConstantReadNode, Prism::DefNode then false
      else n.class.name.match?(/\APrism::Constant/) && n.respond_to?(:name) && n.name == :ENV
      end
    end

    # ENV でないとわかる受け手
    def told?(r)
      case r
      when nil, Prism::StringNode, Prism::InterpolatedStringNode, Prism::SymbolNode, Prism::ArrayNode, Prism::HashNode, Prism::SelfNode then true
      when Prism::ConstantReadNode then @nodes.none? { |n| n.class.name.match?(/\APrism::Constant\w*(?:Write|Target)Node/) }
      when Prism::LocalVariableReadNode then @nodes.grep(Prism::RescueNode).any? { |n| n.reference.respond_to?(:name) && n.reference.name == r.name } && @nodes.grep(Prism::LocalVariableWriteNode).none? { |n| n.name == r.name }
      when Prism::ParenthesesNode then r.body.is_a?(Prism::StatementsNode) && told?(r.body.body.last)
      when Prism::CallNode then (r.receiver.is_a?(Prism::ConstantReadNode) && r.receiver.name == :ENV) || (r.name.match?(/\A[-+]@\z/) && told?(r.receiver)) || ((r.name.end_with?("?") || %i[== ! inspect to_s keys values].include?(r.name)) && @nodes.grep(Prism::DefNode).none? { |n| n.name == r.name })
      else false
      end
    end

    def call(n, c)
      return unless c.is_a?(Prism::CallNode)

      name = c.name
      if REFUSED.key?(name) && c.arguments.nil? && c.block.nil? then @edits[c] = -> { "raise(TypeError, #{REFUSED[name].inspect})" }
      elsif name == :class && c.arguments.nil? then @edits[c] = -> { "Object" }
      elsif name == :frozen? && c.arguments.nil? then @edits[c] = -> { "false" }
      else
        raise GiveUp unless EnvPass.defined.include?(name) || RENAMED.key?(name) || PLAIN.include?(name) || Enumerable.method_defined?(name)

        hash = c.arguments&.arguments&.last
        @edits[hash] = -> { hash_text(hash.elements) } if hash.is_a?(Prism::KeywordHashNode) && %i[update merge! replace].include?(name)
        return unless RENAMED.key?(name)
        raise GiveUp if c.message_loc.nil?

        @edits[c] = -> { "ENV__sr.#{RENAMED[name]}#{render(c.message_loc.end_offset, c.location.end_offset, [c.arguments, c.block].compact)}" }
        (@extra ||= []) << RENAMED[name]
      end
    end
  end
end
