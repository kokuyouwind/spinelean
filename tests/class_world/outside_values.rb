# 起動するときに外から来る値（ENV・RUBY_ENGINE）を、クラスの表の読み方で読む
# （docs/decisions/2027-01-02-world-outside.md）

def try
  p yield
rescue StandardError, ScriptError => e
  puts "#{e.class}: #{e.message}"
end

class Settings
  def initialize(env) = @env = env
  def name = @env.fetch("SPW_NAME") { |k| "no #{k}" }
  def method_missing(m, *args) = m.to_s.start_with?("has_") ? @env.key?(m.to_s.delete_prefix("has_")) : super
  def respond_to_missing?(m, all = false) = m.to_s.start_with?("has_") || super
end

s = Settings.new(ENV)
try { s.name }
ENV["SPW_NAME"] = "miku"
try { [s.name, s.has_SPW_NAME, s.has_SPW_NONE] }
try { ENV.fetch("SPW_NONE") }
try { ENV["SPW_NAME"] = 3 }
try { ENV.delete("SPW_NAME") }
try { ENV["SPW_NAME"] }
try { ENV.dup }
try { RUBY_ENGINE == "ruby" ? :cruby : :other }
