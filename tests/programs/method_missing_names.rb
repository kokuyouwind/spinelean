# method_missing と respond_to_missing?（docs/decisions/2026-12-24-method-table.md）。書いていない名前の呼び出しが method_missing に行く。

class Settings
  def initialize = @table = { color: "red" }

  def method_missing(name, *args)
    text = name.to_s
    if text.end_with?("=")
      @table[text.delete_suffix("=").to_sym] = args.first
    elsif @table.key?(name)
      @table[name]
    else
      super
    end
  end

  def respond_to_missing?(name, include_private = false)
    text = name.to_s
    text.end_with?("=") || @table.key?(name) || super
  end

  def size = @table.size
end

s = Settings.new
puts s.color
s.width = 12
p s.width, s.size
p s.respond_to?(:color), s.respond_to?(:height), s.respond_to?(:height=), s.respond_to?(:size)
begin
  s.height
rescue NoMethodError => e
  puts e.message
end
