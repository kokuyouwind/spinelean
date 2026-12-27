# モジュールのメソッドが受け手なしで呼ぶ名前を、入れたクラスの一部だけが持つ形（docs/decisions/2026-12-28-core-calls-review.md）
module Titled
  def heading = [1, title]
  def loud = title.to_s + "!"
end

class Book
  include Titled
  def title = "T"
end

class Note
  include Titled
  private
  def title = "N"
end

class Blank; include Titled; end

[-> { Book.new.heading }, -> { Note.new.loud }, -> { Blank.new.heading }].each do |f|
  p f.call
rescue NameError => e
  puts "#{e.class}: #{e.message}"
end
