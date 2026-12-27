# クラスの中に同じ名前の定数があっても、外の RUBY_ENGINE は処理系の名前（docs/decisions/2026-12-28-core-calls-review.md）
class Holder
  RUBY_ENGINE = "own"
end
p Holder::RUBY_ENGINE, RUBY_ENGINE.class
