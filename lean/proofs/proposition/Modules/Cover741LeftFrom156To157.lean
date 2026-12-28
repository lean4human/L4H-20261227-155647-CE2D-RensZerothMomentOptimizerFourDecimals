import ScaleInterval
import Grid741Left156To156
import Grid741Left157To157
namespace RensLocation.Cover741LeftFrom156To157

lemma step156 : covers (72529287327000000000/100000000000000000000) (12054623351/10000000000) (12054728357/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12054623351) (b:=12054728357)
    (l:=72529287244299756648) (r:=72529287258709244375) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left156.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left157.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12054623351/10000000000) (12054728357/10000000000) :=
  step156
end RensLocation.Cover741LeftFrom156To157
