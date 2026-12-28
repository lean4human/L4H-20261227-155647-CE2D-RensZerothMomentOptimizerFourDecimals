import ScaleInterval
import Grid741Left150To150
import Grid741Left151To151
namespace RensLocation.Cover741LeftFrom150To151

lemma step150 : covers (72529287327000000000/100000000000000000000) (12053730789/10000000000) (12053917262/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12053730789) (b:=12053917262)
    (l:=72529287066168145911) (r:=72529287111612350249) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left150.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left151.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12053730789/10000000000) (12053917262/10000000000) :=
  step150
end RensLocation.Cover741LeftFrom150To151
