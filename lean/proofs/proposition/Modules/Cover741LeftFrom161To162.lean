import ScaleInterval
import Grid741Left161To161
import Grid741Left162To162
namespace RensLocation.Cover741LeftFrom161To162

lemma step161 : covers (72529287327000000000/100000000000000000000) (12055060888/10000000000) (12055125955/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055060888) (b:=12055125955)
    (l:=72529287295247522040) (r:=72529287300780132450) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left161.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left162.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055060888/10000000000) (12055125955/10000000000) :=
  step161
end RensLocation.Cover741LeftFrom161To162
