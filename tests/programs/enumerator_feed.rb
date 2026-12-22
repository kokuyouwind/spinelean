# Enumerator#feed（docs/decisions/2026-12-22-sort-enumerator-rest.md）
e = [1,2,3].each
p e.feed(1)
p e.next
begin; e.feed 2; rescue TypeError => x; p x.message; end
p e.next
p e.feed 2
p e.next
