# frozen_string_literal: true

module SourceRewrite
  # 値を使う `require`・条件の中の `require`・ない名前の `require` を、結果と同じ式にする（docs/decisions/2026-12-25-require-date.md）。
  #
  #   p require("set")               p false                      （CRuby が起動のときに読み込んでいる）
  #   x = require("json")            x = ($f ? false : ($f = true)) （定義を使わないライブラリ。はじめの1回だけ true）
  #   require "no/such" rescue 1     __sr_no_file("no/such") rescue 1  （LoadError になる）
  #   def load(n) = require(n)       def load(n) = __sr_require(n) （文面にある名前だけ。ほかは意味論の対象外）
  #
  # 名前が使えるファイルかは、書き換えを動かす CRuby の $LOAD_PATH で調べる。
  # トップレベルにある、値を使わない `require` は LibraryPass が読む。
  class RequirePass < LibraryPass
    # CRuby 4.0.4 が、起動のときに読み込んでいるもの
    LOADED = %w[set monitor thread rational complex enumerator fiber rbconfig].freeze
    # 読み込むと、ほかに読み込まれるもの
    BRINGS = { "time" => %w[date], "tmpdir" => %w[etc fileutils], "tempfile" => %w[etc tmpdir delegate fileutils] }.freeze
    # 値を true と決めてよいもの。ここにないライブラリは、ほかの何を読み込むかを調べていない
    PLAIN = (%w[json stringio strscan ostruct date time socket timeout delegate forwardable securerandom uri optparse shellwords base64 benchmark digest] + BRINGS.keys + BRINGS.values.flatten).uniq.freeze
    FLAG = "$#{PREFIX}loaded_"

    private

    def plan
      requires = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :require && n.receiver.nil? && n.block.nil? && n.arguments&.arguments&.size == 1 }
      odd = requires.reject { |n| library(n) && (@root.statements.body.include?(n) || unused?(n) && ADDS.key?(library(n)) && inert?(library(n))) }
      return if odd.empty? || @nodes.any? { |n| n.is_a?(Prism::DefNode) && %i[require raise].include?(n.name) } || code.match?(/\$LOAD(?:ED_FEATURES|_PATH)|\$[:"]|\bautoload\b/n)

      odd.each { |n| library(n) ? named(n, library(n)) : computed(n) }
      return if @edits.empty?

      made = run_time_require if @computed
      # 値を見るライブラリは、ほかの `require` でも印を付ける
      (requires - odd).each do |n|
        flags = brought(library(n)) & (@flags || {}).keys
        @edits[n] = -> { "(#{flags.map { |l| "#{flag(l)} = true" }.join("; ")})" } if flags.any? && inert?(library(n))
        raise GiveUp if flags.any? && !inert?(library(n))
      end
      paths
      put_definitions(made.to_s)
    end

    def inert?(lib) = LOADED.include?(lib) || (ADDS.key?(lib) && (ADDS[lib].nil? || !without_requires.match?(ADDS[lib])))

    def brought(lib) = [lib, *BRINGS[lib]]

    def flag(lib) = "#{FLAG}#{lib}"

    # その名前のファイルがないか
    def missing?(lib)
      lib.match?(/\A\w[\w.\/-]*\z/) && !lib.include?("..") && $LOAD_PATH.resolve_feature_path(lib).nil? && Gem::Specification.none? { |s| s.contains_requirable_file?(lib) }
    rescue LoadError
      true
    end

    def named(n, lib)
      if LOADED.include?(lib) then @edits[n] = -> { "false" }
      elsif missing?(lib)
        @no_file = true
        @edits[n] = -> { "#{PREFIX}no_file(#{lib.dump})" }
      elsif inert?(lib) && PLAIN.include?(lib) then first_load(lib).then { |t| @edits[n] = -> { "(#{t})" } }
      elsif lib == "stringio" && (top = @root.statements.body.find { |s| s.is_a?(Prism::CallNode) && s.name == :require && library(s) == lib }) && value_unused?(n) && !@src.byteslice(0, top.location.start_offset).include?("StringIO")
        # 後でトップレベルで読み込む。それまでに StringIO は使われない
        @edits[n] = -> { "nil" }
      end
    end

    def value_unused?(n)
      up = @parent[n]
      while up.is_a?(Prism::StatementsNode) || up.is_a?(Prism::ElseNode) || ((up.is_a?(Prism::IfNode) || up.is_a?(Prism::UnlessNode)) && !up.predicate.equal?(n))
        n, up = up, @parent[up]
      end
      up.is_a?(Prism::ProgramNode)
    end

    # はじめの1回だけ true
    def first_load(lib)
      brought(lib).each { |l| (@flags ||= {})[l] = true }
      set = brought(lib).map { |l| "#{flag(l)} = true" }.join("; ")
      "#{flag(lib)} ? false : (#{set}; true)"
    end

    # `require(x)`
    def computed(n)
      x = n.arguments.arguments[0]
      return if [Prism::SplatNode, Prism::KeywordHashNode, Prism::ForwardingArgumentsNode].any? { |k| x.is_a?(k) } || heredocs_in?(n)

      @computed = true
      @edits[n] = -> { "#{PREFIX}require(#{text(x)})" }
    end

    # LoadError の path。`require` のほかに LoadError を作らないファイルだけ
    def paths
      asked = @nodes.select { |n| n.is_a?(Prism::CallNode) && n.name == :path && n.receiver.is_a?(Prism::LocalVariableReadNode) && n.arguments.nil? }
      return if asked.empty?
      # path を持たない LoadError を上げることになる
      raise GiveUp if code.match?(/\bdef path\b|:path\b/n) || @nodes.any? { |n| n.is_a?(Prism::ConstantReadNode) && n.name == :LoadError && !@parent[n].is_a?(Prism::RescueNode) } || @nodes.any? { |n| n.is_a?(Prism::CallNode) && n.name == :require_relative }

      asked.each do |n|
        r = enclosing(n, Prism::RescueNode)
        next unless r && r.exceptions.size == 1 && r.exceptions[0].slice == "LoadError" && r.reference.is_a?(Prism::LocalVariableTargetNode) && r.reference.name == n.receiver.name
        next if descendants(r.statements).any? { |w| w.respond_to?(:name) && w.name == n.receiver.name && w.class.name.match?(/LocalVariable\w*(?:Write|Target)/) }

        @edits[n] = -> { "#{text(n.receiver)}.message.delete_prefix(\"cannot load such file -- \")" }
      end
    end

    def put_definitions(made)
      made = made.dup
      made << "def #{PREFIX}no_file(n); raise(LoadError, \"cannot load such file -- \" + n); end; " if @no_file || @computed
      (@flags || {}).each_key { |l| made.prepend("#{flag(l)} = false; ") }
      return if made.empty?

      first = @root.statements.body.first
      was = @edits[first]
      @edits[first] = -> { made.b + (was ? instance_exec(&was) : inner(first)).b }
    end

    # 文面にある名前と、文面にあるフォルダの下の名前だけを決める
    def run_time_require
      texts = @nodes.grep(Prism::StringNode).map(&:unescaped).select { |s| s.valid_encoding? && s.ascii_only? }.uniq
      out = +"def #{PREFIX}require(n); #{PREFIX}out_of_model(\"require of a value other than a String\") unless n.is_a?(String); "
      (texts | LOADED).select { |s| LOADED.include?(s) }.each { |s| out << "return false if n == #{s.dump}; " }
      (texts & PLAIN).select { |s| inert?(s) }.each { |s| out << "return (#{first_load(s)}) if n == #{s.dump}; " }
      texts.select { |s| s.match?(/\w/) && missing?(s) }.each { |s| out << "#{PREFIX}no_file(n) if n == #{s.dump}; " }
      heads = texts.filter_map { |s| s[/\A[\w-]+\//] }.uniq.select { |d| $LOAD_PATH.none? { |p| File.exist?(File.join(p, d)) } && Gem::Specification.none? { |s| s.require_paths.any? { |r| File.exist?(File.join(s.gem_dir, r, d)) } } }
      heads.each { |d| out << "#{PREFIX}no_file(n) if n.start_with?(#{d.dump}) && !n.include?(\"..\"); " }
      out << "#{PREFIX}out_of_model(\"require of a name made at run time\"); end; "
    end
  end
end
