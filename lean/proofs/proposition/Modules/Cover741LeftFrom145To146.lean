import ScaleInterval
import Grid741Left145To145
import Grid741Left146To146
namespace RensLocation.Cover741LeftFrom145To146

lemma step145 : covers (72529287327000000000/100000000000000000000) (12052476957/10000000000) (12052777854/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12052476957) (b:=12052777854)
    (l:=72529286647735569375) (r:=72529286766072774075) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left145.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left146.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12052476957/10000000000) (12052777854/10000000000) :=
  step145
end RensLocation.Cover741LeftFrom145To146
