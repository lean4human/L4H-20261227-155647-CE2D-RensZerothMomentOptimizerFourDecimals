import ScaleInterval
import Grid741Right10To10
import Grid741Right9To9
namespace RensLocation.Cover741RightFrom9To10

lemma step9 : covers (72529287327000000000/100000000000000000000) (12057492981/10000000000) (12057665737/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12057492981) (b:=12057665737)
    (l:=72529287142245311439) (r:=72529287103252079600) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right9.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right10.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12057492981/10000000000) (12057665737/10000000000) :=
  step9
end RensLocation.Cover741RightFrom9To10
