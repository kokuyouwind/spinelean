# ENV への代入・削除と、値として渡した ENV（docs/decisions/2026-12-25-env-object.md）
def show(env)
  env.each { |name, value| puts "#{name}=#{value}" }
end

def with_env(env, changes)
  saved = env.to_h
  env.update(changes)
  yield
ensure
  env.replace(saved)
end

ENV["MODE"] = "fast"
ENV["LEVEL"] = "1"
show(ENV)
with_env(ENV, "LEVEL" => "2", "MODE" => nil) { show(ENV) }
show({ "MODE" => "hash" })
p ENV.select { |_, value| value == "1" }
p ENV.map { |name, value| name.size + value.size }
p ENV.delete("LEVEL"), ENV.delete("LEVEL") { |name| name.downcase }
p ENV.class, ENV.to_s
begin
  ENV["LEVEL"] = 3
rescue TypeError => e
  p e.message
end
begin
  ENV.update("LEVEL" => "4", "MODE" => :slow)
rescue TypeError => e
  p e.message
end
p ENV.reject! { |name, _| name == "LEVEL" }.nil?
p ENV.keys, ENV.rassoc("fast"), ENV.values_at("MODE", "NONE")
