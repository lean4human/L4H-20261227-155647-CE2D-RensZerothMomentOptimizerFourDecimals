import ScaleInterval
import Grid741Right18To18
import Grid741Right19To19
namespace RensLocation.Cover741RightFrom18To19

lemma step18 : covers (72529287327000000000/100000000000000000000) (12059843892/10000000000) (12060252945/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12059843892) (b:=12060252945)
    (l:=72529286291574190299) (r:=72529286072998688316) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right18.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right19.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12059843892/10000000000) (12060252945/10000000000) :=
  step18
end RensLocation.Cover741RightFrom18To19
