import ScaleInterval
import Grid741Left141To141
import Grid741Left142To142
namespace RensLocation.Cover741LeftFrom141To142

lemma step141 : covers (72529287327000000000/100000000000000000000) (12050939359/10000000000) (12051380550/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12050939359) (b:=12051380550)
    (l:=72529285866347677950) (r:=72529286120788180410) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left141.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left142.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12050939359/10000000000) (12051380550/10000000000) :=
  step141
end RensLocation.Cover741LeftFrom141To142
