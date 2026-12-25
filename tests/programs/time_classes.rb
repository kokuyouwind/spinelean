# Time の継承・値として渡す Time・`class Time` の開き直し（docs/decisions/2026-12-25-time-classes.md）

class Time
  def quarter = (month - 1) / 3 + 1
  def self.epoch = at(0).utc
end

class Stamp < Time
  attr_accessor :tag

  def self.tagged(tag, seconds)
    t = at(seconds)
    t.tag = tag
    t
  end

  def next_day = self.class.at(to_i + 86_400)
  def to_s = "stamp #{super}"
  def strftime(format) = "<#{super}>"
end

class Event < Stamp
  def initialize(name, *parts)
    super(*parts)
    @name = name
  end
  attr_reader :name

  def inspect = "#<#{name}: #{super}>"
end

p Time.epoch.quarter
s = Stamp.tagged(:a, 951_782_400).utc
p s, s.tag, s.next_day.class, s.quarter
puts s, s.strftime("%F")
e = Event.new("launch", 2024, 5, 6, 7, 8, 9, "+09:00")
p e, e.utc_offset, e.hour, e.class
p (e + 1).class, e > s, e.is_a?(Time), Event < Time
kinds = [Time, Stamp]
p kinds, kinds.map { |k| k.at(5).to_i }, kinds.map(&:name)
p Stamp.at(0, in: "+01:00").hour
