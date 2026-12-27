# 開いた組み込みのクラスの中と外での、ない名前の例外（docs/decisions/2026-12-28-core-calls-review.md）
def try
  p yield
rescue NameError => e
  puts "#{e.class}: #{e.message}"
end

class Object
  def lost = zork
  def lost_call = zork(1)
end

module Comparable
  def secret = :two
end

try { self.lost }
try { nil.lost }
try { true.lost }
try { String.lost }
try { 5.lost }
try { nil.lost_call }
try { Comparable.lost_call }
try { secret }
