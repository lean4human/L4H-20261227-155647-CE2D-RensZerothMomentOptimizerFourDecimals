import ScaleInterval
import Grid741Left136To136
import Grid741Left137To137
namespace RensLocation.Cover741LeftFrom136To137

lemma step136 : covers (72529287327000000000/100000000000000000000) (12047973259/10000000000) (12048685000/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12047973259) (b:=12048685000)
    (l:=72529283524111940100) (r:=72529284186433871022) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left136.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left137.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12047973259/10000000000) (12048685000/10000000000) :=
  step136
end RensLocation.Cover741LeftFrom136To137
