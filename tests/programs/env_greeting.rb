# 環境変数で変わる挨拶。任意の環境変数について出力を証明する（docs/decisions/2026-12-23-stdin-env.md）
# input: {}
# input: {"env": {"GREET_NAME": "Ruby"}}
# input: {"env": {"GREET_LOUD": "1", "GREET_NAME": "ミク", "OTHER": "x"}}
# input: {"env": {"GREET_NAME": "", "GREET_LOUD": ""}}
def greeting(name, loud)
  loud ? "Hello, #{name}!!!" : "Hello, #{name}."
end

puts greeting(ENV.fetch("GREET_NAME", "world"), ENV.key?("GREET_LOUD"))
