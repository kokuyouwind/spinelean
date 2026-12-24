p 2.times.map { Thread.new { gets } }.map(&:value)
