import ScaleInterval
import Grid741Left155To155
import Grid741Left156To156
namespace RensLocation.Cover741LeftFrom155To156

lemma step155 : covers (72529287327000000000/100000000000000000000) (12054507797/10000000000) (12054623351/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12054507797) (b:=12054623351)
    (l:=72529287226849903775) (r:=72529287244299756648) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left155.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left156.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12054507797/10000000000) (12054623351/10000000000) :=
  step155
end RensLocation.Cover741LeftFrom155To156
