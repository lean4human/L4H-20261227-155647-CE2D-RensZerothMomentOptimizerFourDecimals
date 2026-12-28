import ScaleInterval
import Grid741Right1To1
import Grid741Right2To2
namespace RensLocation.Cover741RightFrom1To2

lemma step1 : covers (72529287327000000000/100000000000000000000) (12056572976/10000000000) (12056653284/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12056572976) (b:=12056653284)
    (l:=72529287287068071015) (r:=72529287278641021305) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right1.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right2.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12056572976/10000000000) (12056653284/10000000000) :=
  step1
end RensLocation.Cover741RightFrom1To2
