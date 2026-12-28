import ScaleInterval
import Grid741Left163To163
import Grid741Left164To164
namespace RensLocation.Cover741LeftFrom163To164

lemma step163 : covers (72529287327000000000/100000000000000000000) (12055185083/10000000000) (12055238813/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055185083) (b:=12055238813)
    (l:=72529287305348790408) (r:=72529287309121368479) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left163.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left164.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055185083/10000000000) (12055238813/10000000000) :=
  step163
end RensLocation.Cover741LeftFrom163To164
