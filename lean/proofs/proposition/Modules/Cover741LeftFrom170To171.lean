import ScaleInterval
import Grid741Left170To170
import Grid741Left171To171
namespace RensLocation.Cover741LeftFrom170To171

lemma step170 : covers (72529287327000000000/100000000000000000000) (12055472508/10000000000) (12055500000/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055472508) (b:=12055500000)
    (l:=72529287321331829988) (r:=72529287322319490397) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left170.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left171.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055472508/10000000000) (12055500000/10000000000) :=
  step170
end RensLocation.Cover741LeftFrom170To171
