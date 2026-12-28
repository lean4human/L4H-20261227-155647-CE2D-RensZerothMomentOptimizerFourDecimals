import ScaleInterval
import Grid741Right8To8
import Grid741Right9To9
namespace RensLocation.Cover741RightFrom8To9

lemma step8 : covers (72529287327000000000/100000000000000000000) (12057336001/10000000000) (12057492981/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12057336001) (b:=12057492981)
    (l:=72529287174442576604) (r:=72529287142245311439) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right8.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right9.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12057336001/10000000000) (12057492981/10000000000) :=
  step8
end RensLocation.Cover741RightFrom8To9
