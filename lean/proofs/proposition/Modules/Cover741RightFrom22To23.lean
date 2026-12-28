import ScaleInterval
import Grid741Right22To22
import Grid741Right23To23
namespace RensLocation.Cover741RightFrom22To23

lemma step22 : covers (72529287327000000000/100000000000000000000) (12061743819/10000000000) (12062343907/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12061743819) (b:=12062343907)
    (l:=72529285099322855860) (r:=72529284628988433594) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right22.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right23.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12061743819/10000000000) (12062343907/10000000000) :=
  step22
end RensLocation.Cover741RightFrom22To23
