# 処理系の名前で、仕事を分けるしくみを選ぶ。JRuby には fork がない（docs/decisions/2026-12-27-core-calls.md）
# input: {}
# input: {"ruby": ["jruby", "3.4.0"]}
def worker(engine) = engine == "jruby" ? "thread" : "fork"

puts worker(RUBY_ENGINE)
