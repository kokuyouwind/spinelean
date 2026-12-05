def count_words(text)
  counts = {}
  text.split(" ").each do |w|
    counts[w] = counts.fetch(w, 0) + 1
  end
  counts
end

c = count_words("the cat and the hat and the bat")
c.each { |k, v| puts "#{k}: #{v}" }
