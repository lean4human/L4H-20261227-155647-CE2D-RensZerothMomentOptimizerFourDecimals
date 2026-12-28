import ScaleInterval
import Grid741Right5To5
import Grid741Right6To6
namespace RensLocation.Cover741RightFrom5To6

lemma step5 : covers (72529287327000000000/100000000000000000000) (12056945949/10000000000) (12057063734/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12056945949) (b:=12057063734)
    (l:=72529287241108216671) (r:=72529287222981333380) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right5.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right6.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12056945949/10000000000) (12057063734/10000000000) :=
  step5
end RensLocation.Cover741RightFrom5To6
