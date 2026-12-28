import ScaleInterval
import Grid741Right10To10
import Grid741Right11To11
namespace RensLocation.Cover741RightFrom10To11

lemma step10 : covers (72529287327000000000/100000000000000000000) (12057665737/10000000000) (12057855854/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12057665737) (b:=12057855854)
    (l:=72529287103252079600) (r:=72529287056028478325) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right10.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right11.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12057665737/10000000000) (12057855854/10000000000) :=
  step10
end RensLocation.Cover741RightFrom10To11
