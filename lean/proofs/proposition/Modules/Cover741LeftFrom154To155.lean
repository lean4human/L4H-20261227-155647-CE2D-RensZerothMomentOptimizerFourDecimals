import ScaleInterval
import Grid741Left154To154
import Grid741Left155To155
namespace RensLocation.Cover741LeftFrom154To155

lemma step154 : covers (72529287327000000000/100000000000000000000) (12054380637/10000000000) (12054507797/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12054380637) (b:=12054507797)
    (l:=72529287205718454975) (r:=72529287226849903775) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left154.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left155.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12054380637/10000000000) (12054507797/10000000000) :=
  step154
end RensLocation.Cover741LeftFrom154To155
