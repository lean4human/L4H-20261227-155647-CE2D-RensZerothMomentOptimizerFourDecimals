import ScaleInterval
import Grid741Left148To148
import Grid741Left149To149
namespace RensLocation.Cover741LeftFrom148To149

lemma step148 : covers (72529287327000000000/100000000000000000000) (12053299779/10000000000) (12053525588/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12053299779) (b:=12053525588)
    (l:=72529286944495477570) (r:=72529287011136610703) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left148.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left149.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12053299779/10000000000) (12053525588/10000000000) :=
  step148
end RensLocation.Cover741LeftFrom148To149
