# クラスの関数の中の `defined?(@x)`（docs/decisions/2026-12-27-reflection-calls.md）
class Config
  def self.value
    return @value if defined?(@value)

    puts "loading"
    @value = nil
  end

  def self.loaded? = defined?(@value) ? true : false
end

p Config.loaded?
p Config.value, Config.value
p Config.loaded?
