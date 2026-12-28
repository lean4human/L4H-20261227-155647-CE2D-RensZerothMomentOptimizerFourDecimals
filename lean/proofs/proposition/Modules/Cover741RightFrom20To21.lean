import ScaleInterval
import Grid741Right20To20
import Grid741Right21To21
namespace RensLocation.Cover741RightFrom20To21

lemma step20 : covers (72529287327000000000/100000000000000000000) (12060703122/10000000000) (12061198562/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12060703122) (b:=12061198562)
    (l:=72529285808273425861) (r:=72529285487650358811) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right20.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right21.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12060703122/10000000000) (12061198562/10000000000) :=
  step20
end RensLocation.Cover741RightFrom20To21
