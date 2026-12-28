import ScaleInterval
import Grid741Left134To134
import Grid741Left135To135
namespace RensLocation.Cover741LeftFrom134To135

lemma step134 : covers (72529287327000000000/100000000000000000000) (12046328370/10000000000) (12047190101/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12046328370) (b:=12047190101)
    (l:=72529281751159592977) (r:=72529282722160399679) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left134.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left135.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12046328370/10000000000) (12047190101/10000000000) :=
  step134
end RensLocation.Cover741LeftFrom134To135
