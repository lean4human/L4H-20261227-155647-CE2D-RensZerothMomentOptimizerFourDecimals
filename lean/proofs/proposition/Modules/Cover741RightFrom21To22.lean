import ScaleInterval
import Grid741Right21To21
import Grid741Right22To22
namespace RensLocation.Cover741RightFrom21To22

lemma step21 : covers (72529287327000000000/100000000000000000000) (12061198562/10000000000) (12061743819/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12061198562) (b:=12061743819)
    (l:=72529285487650358811) (r:=72529285099322855860) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right21.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right22.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12061198562/10000000000) (12061743819/10000000000) :=
  step21
end RensLocation.Cover741RightFrom21To22
