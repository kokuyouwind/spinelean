# 条件の中の respond_to_missing? と initialize の読み方（docs/decisions/2026-12-28-definition-names.md）
class Reader
  if RUBY_VERSION >= "3"
    def initialize(name = :new) = @name = name

    def respond_to_missing?(name, all = false) = name == :zed
  else
    def initialize = @name = :old
  end

  def name = @name
end

p Reader.new.name, Reader.new(:given).name, Reader.new.respond_to?(:zed), Reader.new.respond_to?(:zee)
p(def later = 1)
