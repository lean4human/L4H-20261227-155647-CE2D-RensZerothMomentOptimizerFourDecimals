import ScaleInterval
import Grid741Right0To0
import Grid741Right1To1
namespace RensLocation.Cover741RightFrom0To1

lemma step0 : covers (72529287327000000000/100000000000000000000) (12056500000/10000000000) (12056572976/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12056500000) (b:=12056572976)
    (l:=72529287294026615397) (r:=72529287287068071015) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right0.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right1.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12056500000/10000000000) (12056572976/10000000000) :=
  step0
end RensLocation.Cover741RightFrom0To1
