# RUBY_ENGINE・RUBY_VERSION などの処理系を知らせる定数（docs/decisions/2026-12-27-core-calls.md）
module Shim
  def self.engine = RUBY_ENGINE
end

p RUBY_VERSION >= "3.0", RUBY_VERSION.split(".").size
p RUBY_ENGINE.class, RUBY_ENGINE.frozen?, RUBY_ENGINE == Shim.engine
p defined?(RUBY_PLATFORM), defined?(::RUBY_ENGINE)
p RUBY_ENGINE == "jruby" ? 1 : 2
p ::RUBY_PATCHLEVEL.is_a?(Integer), RUBY_COPYRIGHT.start_with?("ruby - ")
major, minor = RUBY_VERSION.split(".").map(&:to_i)
puts (major > 3 || (major == 3 && minor >= 1)) ? "Data can be used" : "Data is missing"
begin
  RUBY_VERSION << "x"
rescue FrozenError => e
  puts e.class
end
