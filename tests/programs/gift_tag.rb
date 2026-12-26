# 値札を付けるブロックを省ける mark。省いたときは tag に既定の Proc を入れるが、block_given? は渡されたかどうかのまま
# （docs/decisions/2026-12-27-block-forms.md）
def mark(price, &tag)
  tag ||= proc { |v| [v, "none"] }
  [tag.call(price), block_given?]
end

def gift(price) = mark(price) { |v| [v, "gift"] }

def plain(price) = mark(price)

p gift(300)
p plain(120)
