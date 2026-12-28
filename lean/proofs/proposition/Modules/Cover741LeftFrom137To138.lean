import ScaleInterval
import Grid741Left137To137
import Grid741Left138To138
namespace RensLocation.Cover741LeftFrom137To138

lemma step137 : covers (72529287327000000000/100000000000000000000) (12048685000/10000000000) (12049331830/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12048685000) (b:=12049331830)
    (l:=72529284186433871022) (r:=72529284733429056380) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left137.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left138.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12048685000/10000000000) (12049331830/10000000000) :=
  step137
end RensLocation.Cover741LeftFrom137To138
