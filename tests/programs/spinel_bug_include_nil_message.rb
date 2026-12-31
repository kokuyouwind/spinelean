# spinel-bug: reports/2026-12-31-module-include-nil-message.md
# Module でない nil を渡した include? の例外の文（docs/decisions/2026-12-31-class-value-send.md）
class Base; end

[Base].each do |k|
  k.include?(nil)
rescue TypeError => e
  puts e.message
end
