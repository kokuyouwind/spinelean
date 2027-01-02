# frozen_string_literal: true

require "prism"

# クラスの表を使う読み方（world_reader.rb）で、起動するときに外から渡す値（ENV と、`RUBY_ENGINE` などの定数）をどう読むかを決める
# （docs/decisions/2027-01-02-world-outside.md）。
#
# - 名前を文字列で書いた `ENV["X"]` などと、`RUBY_ENGINE == "ruby"` だけのファイルは、その場で値を読む式にする（simple）
# - ほかの使い方のあるファイルは、ENV のオブジェクトや定数を作る定義を先頭に足す
class WorldOutside
  # 動かす処理系を知らせる定数。並びは ProgramInput::RUBY
  RUBY = %i[RUBY_ENGINE RUBY_VERSION RUBY_PLATFORM RUBY_DESCRIPTION RUBY_ENGINE_VERSION RUBY_PATCHLEVEL RUBY_RELEASE_DATE RUBY_COPYRIGHT RUBY_REVISION].freeze
  ENCODED = /encod|\bEncoding\b|\bMarshal\b|\bpack\b|\.b\b/
  IDENTITY = /\bequal\?|object_id\b|__id__|compare_by_identity/
  # 値の中身だけを見る呼び出し
  LOOKS = %i[== != ! nil? to_i to_f empty? size length start_with? end_with?].freeze
  NAMES = { env: /\bENV\b/, ruby: /\bRUBY_[A-Z]/ }.freeze

  attr_reader :env, :ruby

  # env・ruby は、使わなければ nil、その場で読めば :simple、定義を足すなら :object
  def initialize(source)
    return unless NAMES.any? { |_, r| source.match?(r) }

    result = Prism.parse(source)
    return unless result.success?

    @parent = {}.compare_by_identity
    nodes = [result.value]
    nodes.each { |n| n.compact_child_nodes.each { |c| nodes << c if (@parent[c] = n) } }
    @nodes = nodes
    @code = without_comments(source, result)
    envs, rubies = [[:ENV], RUBY].map { |names| nodes.select { |n| constant?(n) && names.include?(n.name) } }
    # BasicObject のクラスの中では、修飾のない定数がトップレベルのものとは限らないので、いつも定数の探し方で読む
    @scoped = @code.match?(/\bBasicObject\b|\bconst_missing\b/)
    @env = (envs.any? || written?([:ENV])) && (simple_env?(envs) ? :simple : :object) || nil
    @ruby = (rubies.any? || written?(RUBY)) && (simple_ruby?(rubies) ? :simple : :object) || nil
    check(envs)
  end

  # 先頭に足す定義の名前
  def preludes = [("enumerable" if env == :object), ("env" if env == :object), ("ruby" if ruby == :object)].compact

  # トップレベルの定数を読む形か。`K::ENV` は K の定数なので、ここでは扱わない
  def constant?(n) = n.is_a?(Prism::ConstantReadNode) || (n.is_a?(Prism::ConstantPathNode) && (n.parent.nil? || n.parent.slice.match?(/\A(?:::)?Object\z/)))

  private

  def without_comments(source, result)
    bytes = source.b
    result.comments.each { |c| bytes[c.location.start_offset...c.location.end_offset] = " " * c.location.length }
    bytes.force_encoding("UTF-8")
  end

  # `Object.const_get(:ENV)` のように、文字列か Symbol に書いた名前
  def written?(names) = @nodes.any? { |n| (n.is_a?(Prism::SymbolNode) || n.is_a?(Prism::StringNode)) && names.any? { |x| x.to_s == n.unescaped } }

  def check(envs)
    bad = ->(why) { raise WorldReader::Unsupported, why }
    bad["the encoding of a value from outside"] if @code.match?(ENCODED) && (ruby == :object || (env && !looked?(envs)))
    # ENV の値は、読むたびに新しい String
    bad["the identity of a value of ENV"] if env && @code.match?(IDENTITY) && !looked?(envs)
    # 書き換えた TZ は、Time の時差に効く
    bad["ENV beside Time"] if env && @code.match?(/\bTime\b/)
  end

  def literal?(n) = n.is_a?(Prism::StringNode) && n.unescaped.valid_encoding? && !n.unescaped.match?(/[\0=]|\A\z/)

  def simple_env?(envs)
    !@scoped && !written?([:ENV]) && envs.all? do |n|
      c = @parent[n]
      next false unless c.is_a?(Prism::CallNode) && c.receiver.equal?(n) && c.block.nil? && !c.safe_navigation?

      as = c.arguments&.arguments || []
      next false unless as[0] && literal?(as[0])

      case c.name
      when :[], :key?, :has_key?, :include?, :member?, :delete then as.length == 1
      when :fetch then as.length == 2 && as.none? { |a| a.is_a?(Prism::SplatNode) || a.is_a?(Prism::KeywordHashNode) }
      when :[]= then as.length == 2 && as[1].is_a?(Prism::StringNode) && as[1].unescaped.valid_encoding? && !as[1].unescaped.include?("\0")
      end
    end
  end

  def simple_ruby?(rubies)
    return false if @scoped || written?(RUBY) || @nodes.any? { |n| n.is_a?(Prism::DefNode) && %i[== != ===].include?(n.name) && @code.match?(ENCODED) }

    rubies.all? do |n|
      c = @parent[n]
      next false unless n.name != :RUBY_PATCHLEVEL && c

      if c.is_a?(Prism::ArgumentsNode) then c.arguments.length == 1 && (d = @parent[c]).is_a?(Prism::CallNode) && %i[== !=].include?(d.name) && d.receiver.is_a?(Prism::StringNode)
      else c.is_a?(Prism::CallNode) && c.receiver.equal?(n) && %i[== !=].include?(c.name)
      end
    end
  end

  # どの ENV の値も、中身を見るだけで、ほかへ渡らないか
  def looked?(envs)
    envs.all? do |n|
      c = @parent[n]
      next false unless env == :simple
      next true unless %i[[] fetch delete].include?(c.name)

      up = @parent[c]
      c, up = up, @parent[up] while up.is_a?(Prism::ParenthesesNode) || (up.is_a?(Prism::StatementsNode) && @parent[up].is_a?(Prism::ParenthesesNode) && up.body.length == 1)
      case up
      when Prism::IfNode, Prism::UnlessNode, Prism::WhileNode, Prism::UntilNode then up.predicate.equal?(c)
      when Prism::CallNode then up.receiver.equal?(c) && LOOKS.include?(up.name)
      end
    end
  end
end
