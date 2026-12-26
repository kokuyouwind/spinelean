# frozen_string_literal: true

require_relative "source_rewrite_modules"

module SourceRewrite
  # 例外クラスでないクラスの値も使うファイルの `raise k, msg`（docs/decisions/2026-12-25-module-values.md）。
  # ast.rb は `k.new(msg)` を先に呼ぶ形に読むので、k が例外クラスでないときの TypeError を、その前で出す。
  class RaisedValuePass < Pass
    include Prelude
    include ModuleForms

    RAISED = "#{PREFIX}raised"

    private

    def plan
      found = @nodes.grep(Prism::CallNode).select { |n| n.name == :raise && n.receiver.nil? && arguments(n).size == 2 && value?(arguments(n)[0]) }
      return if found.empty?

      # msg の計算は、CRuby では TypeError より前。計算に効果も例外もない形だけを読む
      found.each do |n|
        k, msg = arguments(n)
        raise GiveUp unless [Prism::StringNode, Prism::LocalVariableReadNode, Prism::NilNode].any? { |c| msg.is_a?(c) }

        @edits[k] = -> { "#{RAISED}(#{inner(k)})" }
      end
      plain = plain_classes
      prepend_definitions { "def #{RAISED}(k); raise(TypeError, \"exception class/object expected\") if k.class == Class && #{plain.inspect}.include?(k.name); k; end;" }
    end

    def value?(k) = [Prism::LocalVariableReadNode, Prism::InstanceVariableReadNode, Prism::CallNode].any? { |c| k.is_a?(c) } && !(k.is_a?(Prism::CallNode) && (k.name == RAISED.to_sym || k.name == :new))

    # このファイルに名前が出てくる、例外クラスでないクラス
    def plain_classes
      raise GiveUp if @nodes.grep(Prism::DefNode).any? { |d| (d.name == :raise || (d.receiver && %i[name exception].include?(d.name))) }

      # `class RuntimeError; …; end` は、もとのクラスの開き直し
      parents = @nodes.grep(Prism::ClassNode).select(&:superclass).to_h { |c| [c.name.to_s, c.superclass.slice.delete_prefix("::")] }
      records, made = @nodes.grep(Prism::ConstantWriteNode).partition { |w| makes_class?(w.value) }.map { |ws| ws.map { _1.name.to_s } }
      names = @nodes.grep(Prism::ConstantReadNode).map { _1.name.to_s.delete_suffix("#{PREFIX}v") }.uniq - made
      raise GiveUp if @nodes.grep(Prism::ClassNode).any? { |c| nested?(c.name.to_s) }
      raise GiveUp if @nodes.grep(Prism::CallNode).any? { |n| makes_class?(n) && !(@parent[n].is_a?(Prism::ConstantWriteNode) && n.receiver.name != :Class) }

      # 継承元が `E = RuntimeError` のような別名だと、例外かどうかがここではわからない
      raise GiveUp if parents.values.intersect?(made)

      names.reject { |c| exception?(c, parents) } | records
    end

    # `Struct.new(…)`・`Data.define(…)`・`Class.new`
    def makes_class?(n) = n.is_a?(Prism::CallNode) && n.receiver.is_a?(Prism::ConstantReadNode) && [%i[Struct new], %i[Data define], %i[Class new]].include?([n.receiver.name, n.name])

    def nested?(name) = @nodes.grep(Prism::ClassNode).any? { |c| c.name.to_s == name && !@parent[@parent[c]].is_a?(Prism::ProgramNode) }

    def exception?(name, parents)
      seen = Set.new
      while parents.key?(name)
        raise GiveUp if seen.include?(name)

        seen << name
        name = parents[name]
      end
      k = Object.const_get(name) if name.match?(/\A[A-Z]\w*\z/) && Object.const_defined?(name)
      k.is_a?(Class) && k <= Exception
    end
  end
end
