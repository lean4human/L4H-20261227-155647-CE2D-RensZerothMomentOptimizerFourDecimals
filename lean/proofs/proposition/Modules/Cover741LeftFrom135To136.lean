import ScaleInterval
import Grid741Left135To135
import Grid741Left136To136
namespace RensLocation.Cover741LeftFrom135To136

lemma step135 : covers (72529287327000000000/100000000000000000000) (12047190101/10000000000) (12047973259/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12047190101) (b:=12047973259)
    (l:=72529282722160399679) (r:=72529283524111940100) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left135.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left136.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12047190101/10000000000) (12047973259/10000000000) :=
  step135
end RensLocation.Cover741LeftFrom135To136
