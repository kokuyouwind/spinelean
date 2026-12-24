# 例外クラスの本体に書いた initialize・message・to_s・メソッドと cause（docs/decisions/2026-12-24-implicit-conversions.md）
module Tagged
  def tag = "[#{code}]"
end

class AppError < StandardError
  include Tagged
  attr_reader :code

  def initialize(message = "app failed", code = 1)
    super(message)
    @code = code
  end

  def self.wrap(text) = AppError.new("wrapped #{text}", 9)
  def retry? = code > 5
  def noted(text)
    @notes = (@notes || []) + [text]
    self
  end

  def notes = @notes
end

class NotFound < AppError
  def initialize(name)
    super("no #{name}", 404)
    @name = name
  end

  def message = "#{super} (#{@name.inspect})"
end

class Shown < ArgumentError
  def initialize(n) = @n = n
  def to_s = "shown #{@n}"
end

class Quota < StandardError
  attr_reader :limit

  def initialize(text, limit: 10)
    super(text)
    @limit = limit
  end
end

def try
  yield
rescue AppError => e
  p e.class, e.message, e.code, e.tag, e.retry?
rescue ArgumentError => e
  p e, e.message, "#{e}", e.respond_to?(:code)
end

try { raise AppError }
try { raise AppError, "text" }
try { raise AppError.new("m", 7) }
try { raise AppError.wrap(:x) }
try { raise NotFound.new("key") }
try { raise NotFound, :sym }
try { raise Shown.new(3) }
try { raise ArgumentError, "plain" }

begin
  raise Quota.new("over", limit: 3)
rescue Quota => e
  p e.message, e.limit, Quota.new("d").limit
end

e = NotFound.new("a").noted(1).noted(2)
p e.notes, e.is_a?(AppError), e.code, e
p [AppError.new("q"), NotFound.new("r")].map(&:message)

begin
  begin
    Integer("zz")
  rescue ArgumentError
    raise NotFound, "inner"
  end
rescue AppError => e
  p e.cause.class, e.cause.message, e.cause.cause
  begin
    raise AppError, "outer"
  rescue AppError => f
    p f.cause.code, f.cause.tag, f.cause.cause.class
  end
end

begin
  raise AppError.new("explicit", 2), cause: nil
rescue => e
  p e.cause, e.code
end
raise NotFound, "last"
