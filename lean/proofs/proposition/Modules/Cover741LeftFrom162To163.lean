import ScaleInterval
import Grid741Left162To162
import Grid741Left163To163
namespace RensLocation.Cover741LeftFrom162To163

lemma step162 : covers (72529287327000000000/100000000000000000000) (12055125955/10000000000) (12055185083/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055125955) (b:=12055185083)
    (l:=72529287300780132450) (r:=72529287305348790408) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left162.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left163.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055125955/10000000000) (12055185083/10000000000) :=
  step162
end RensLocation.Cover741LeftFrom162To163
