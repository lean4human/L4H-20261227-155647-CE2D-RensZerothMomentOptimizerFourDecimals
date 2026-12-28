import ScaleInterval
import Grid741Left147To147
import Grid741Left148To148
namespace RensLocation.Cover741LeftFrom147To148

lemma step147 : covers (72529287327000000000/100000000000000000000) (12053051293/10000000000) (12053299779/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12053051293) (b:=12053299779)
    (l:=72529286863795890719) (r:=72529286944495477570) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left147.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left148.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12053051293/10000000000) (12053299779/10000000000) :=
  step147
end RensLocation.Cover741LeftFrom147To148
