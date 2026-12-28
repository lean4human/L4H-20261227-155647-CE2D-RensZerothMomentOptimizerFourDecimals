import ScaleInterval
import Grid741Right4To4
import Grid741Right5To5
namespace RensLocation.Cover741RightFrom4To5

lemma step4 : covers (72529287327000000000/100000000000000000000) (12056838919/10000000000) (12056945949/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12056838919) (b:=12056945949)
    (l:=72529287256076054460) (r:=72529287241108216671) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right4.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right5.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12056838919/10000000000) (12056945949/10000000000) :=
  step4
end RensLocation.Cover741RightFrom4To5
