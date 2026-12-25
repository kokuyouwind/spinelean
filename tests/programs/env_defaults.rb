# 既定値を ENV に足す。もうある名前の値は変えない（docs/decisions/2026-12-25-env-object.md）
def fill_env(env, defaults)
  defaults.each { |name, value| env[name] = value unless env.key?(name) }
  env
end

ENV["MODE"] = "fast"
fill_env(ENV, { "MODE" => "slow", "LEVEL" => "1" })
p ENV.to_h
