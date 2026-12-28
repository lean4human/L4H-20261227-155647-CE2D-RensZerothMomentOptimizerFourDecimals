import ScaleInterval
import Grid741Left164To164
import Grid741Left165To165
namespace RensLocation.Cover741LeftFrom164To165

lemma step164 : covers (72529287327000000000/100000000000000000000) (12055238813/10000000000) (12055287638/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055238813) (b:=12055287638)
    (l:=72529287309121368479) (r:=72529287312236595728) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left164.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left165.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055238813/10000000000) (12055287638/10000000000) :=
  step164
end RensLocation.Cover741LeftFrom164To165
