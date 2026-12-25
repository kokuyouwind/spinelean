# 題と注記を持つ下書き。clone は、題だけを引き継いだ新しい下書きを返す。
# もとの下書きが凍結していても、`freeze: true` を渡さなければ、写しは書き換えられる
class Draft
  attr_reader :title
  attr_accessor :note

  def initialize(title, note)
    @title = title
    @note = note
  end

  def clone(freeze: nil)
    copy = Draft.new(@title, nil)
    copy.freeze if freeze
    copy
  end
end

def cloned_title(title, note) = Draft.new(title, note).clone.title
def cloned_note(title, note) = Draft.new(title, note).clone(freeze: true).note
def reopened?(title, note) = !Draft.new(title, note).freeze.clone.frozen?
def sealed?(title, note) = Draft.new(title, note).clone(freeze: true).frozen?

p cloned_title("plan", 3), cloned_note("plan", 3)
p reopened?("plan", 3), sealed?("plan", 3)
