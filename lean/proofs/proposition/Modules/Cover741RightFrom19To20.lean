import ScaleInterval
import Grid741Right19To19
import Grid741Right20To20
namespace RensLocation.Cover741RightFrom19To20

lemma step19 : covers (72529287327000000000/100000000000000000000) (12060252945/10000000000) (12060703122/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12060252945) (b:=12060703122)
    (l:=72529286072998688316) (r:=72529285808273425861) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right19.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right20.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12060252945/10000000000) (12060703122/10000000000) :=
  step19
end RensLocation.Cover741RightFrom19To20
