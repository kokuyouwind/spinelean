# クラスとメソッドの情報（メソッドの一覧・parameters・private_constant・クラスの freeze など）を、クラスの表の読み方で読む
# （docs/decisions/2027-01-02-world-reflection.md）

def try
  p yield
rescue NameError, FrozenError, ArgumentError => e
  puts "#{e.class}: #{e.message}"
end

module Greets
  def greet(name, *rest, tone: :soft, **opts, &block) = [name, tone]
end

class Singer
  include Greets
  KEY = :c4
  VOICE = [1, 2]
  private_constant :KEY
  attr_accessor :song
  def self.key = KEY
  def sing((a, b), times = 1) = [a, b, times]
  define_method(:hum) { |x, y| [x, y] }
  private def rest = nil
  protected def tune = nil
end

class Duo < Singer
  def respond_to_missing?(m, all) = m == :harmony || super
  def method_missing(m, *args) = m == :harmony ? [:harmony, args] : super
end

s = Singer.new
def s.solo = :solo
try { (s.methods - Object.instance_methods).sort }
try { s.public_methods(false).sort }
try { [s.private_methods(false), s.protected_methods(false), s.methods(false)] }
try { (Duo.instance_methods - Object.instance_methods).sort }
try { [s.private_methods.include?(:puts), s.private_methods.include?(:define_method)] }
try { %i[greet sing hum song=].map { |m| [s.method(m).arity, s.method(m).parameters] } }
try { [Singer.key, Singer.constants, defined?(Singer::KEY)] }
try { Singer::KEY }
try { Singer.private_constant :NONE }
try { [Singer.singleton_class, Singer.singleton_class.name, Singer.method(:key).owner] }
try { [Singer.instance_method(:to_s).owner, Duo.singleton_class.instance_method(:key).owner] }
m = Duo.new.method(:harmony)
try { [m.call(1, 2), m.arity, m.parameters, m.owner] }
try { Duo.new.method(:noise) }
Duo.freeze
try { [Duo.frozen?, Singer.frozen?, Duo.new.frozen?] }
try { class Duo; def more = 1; end }
try { Duo.const_set(:MORE, 1) }
try { Duo.define_method(:more) { 1 } }
try { class Singer; def more = 1; end; Duo.new.more }
