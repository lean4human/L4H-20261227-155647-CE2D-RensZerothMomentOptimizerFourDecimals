import ScaleInterval
import Grid741Left153To153
import Grid741Left154To154
namespace RensLocation.Cover741LeftFrom153To154

lemma step153 : covers (72529287327000000000/100000000000000000000) (12054240704/10000000000) (12054380637/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12054240704) (b:=12054380637)
    (l:=72529287180128443737) (r:=72529287205718454975) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left153.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left154.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12054240704/10000000000) (12054380637/10000000000) :=
  step153
end RensLocation.Cover741LeftFrom153To154
