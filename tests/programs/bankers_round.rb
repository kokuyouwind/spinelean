# 銀行型の丸め: 1の位まで持つ金額を100単位にする。ちょうど半分のときは偶数の側に丸めるので、足し合わせても偏らない
def settle(amount)
  amount.round(-2, half: :even)
end

p settle(250), settle(350), settle(251), settle(-250), settle(-349)
