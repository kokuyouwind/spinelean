# `extend Enumerable` したクラスと、継承したクラスを覚える inherited。
class Color
  extend Enumerable

  NAMES = %w[red green blue]

  def self.each
    NAMES.each { |name| yield name }
  end

  def self.count = NAMES.size
end

class Plugin
  LOADED = []

  def self.inherited(child)
    super
    child.instance_variable_set(:@short, child.name.downcase)
    LOADED << child.name
  end

  def self.loaded = LOADED
  def self.short = @short
end

class Csv < Plugin; end
class Json < Plugin; end

p Color.sort, Color.map { |name| name.size }, Color.include?("red"), Color.count
p Plugin.loaded, Csv.short, Json.short
