# def の中から、後に書いた def を変数のような書き方で呼ぶ（docs/decisions/2026-12-29-short-forms.md）
def total = base + 1
def twice = [1, 2].map { |v| v * base }

class Bill
  def sum = base
  def self.make = base
end

def try
  p yield
rescue NameError => e
  puts "#{e.class}: #{e.message.split(" for ")[0]}"
end

try { total }
try { twice }
try { Bill.new.sum }
try { Bill.make }
def base = 5
try { total }
try { twice }
try { Bill.new.sum }
try { Bill.make }
