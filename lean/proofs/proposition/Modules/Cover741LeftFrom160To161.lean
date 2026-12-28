import ScaleInterval
import Grid741Left160To160
import Grid741Left161To161
namespace RensLocation.Cover741LeftFrom160To161

lemma step160 : covers (72529287327000000000/100000000000000000000) (12054989285/10000000000) (12055060888/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12054989285) (b:=12055060888)
    (l:=72529287288547535351) (r:=72529287295247522040) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left160.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left161.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12054989285/10000000000) (12055060888/10000000000) :=
  step160
end RensLocation.Cover741LeftFrom160To161
