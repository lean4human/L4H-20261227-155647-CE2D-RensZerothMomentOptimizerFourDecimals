import ScaleInterval
import Grid741Right7To7
import Grid741Right8To8
namespace RensLocation.Cover741RightFrom7To8

lemma step7 : covers (72529287327000000000/100000000000000000000) (12057193355/10000000000) (12057336001/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12057193355) (b:=12057336001)
    (l:=72529287201028599300) (r:=72529287174442576604) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right7.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right8.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12057193355/10000000000) (12057336001/10000000000) :=
  step7
end RensLocation.Cover741RightFrom7To8
