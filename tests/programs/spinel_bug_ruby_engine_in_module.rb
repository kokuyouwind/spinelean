# spinel-bug: reports/2026-12-27-ruby-engine-in-module.md
# モジュールの中の同じ名前の定数は、トップレベルの RUBY_ENGINE を変えない（docs/decisions/2026-12-27-core-calls.md）
module Shim
  RUBY_ENGINE = "jruby"
end

p RUBY_ENGINE == Shim::RUBY_ENGINE
p Shim::RUBY_ENGINE
