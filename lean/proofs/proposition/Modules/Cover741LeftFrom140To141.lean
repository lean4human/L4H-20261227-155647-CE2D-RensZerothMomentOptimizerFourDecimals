import ScaleInterval
import Grid741Left140To140
import Grid741Left141To141
namespace RensLocation.Cover741LeftFrom140To141

lemma step140 : covers (72529287327000000000/100000000000000000000) (12050453878/10000000000) (12050939359/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12050453878) (b:=12050939359)
    (l:=72529285558246961948) (r:=72529285866347677950) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left140.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left141.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12050453878/10000000000) (12050939359/10000000000) :=
  step140
end RensLocation.Cover741LeftFrom140To141
