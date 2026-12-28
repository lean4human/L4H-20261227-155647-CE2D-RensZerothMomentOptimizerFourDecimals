import ScaleInterval
import Grid741Left165To165
import Grid741Left166To166
namespace RensLocation.Cover741LeftFrom165To166

lemma step165 : covers (72529287327000000000/100000000000000000000) (12055287638/10000000000) (12055332006/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055287638) (b:=12055332006)
    (l:=72529287312236595728) (r:=72529287314809024638) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left165.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left166.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055287638/10000000000) (12055332006/10000000000) :=
  step165
end RensLocation.Cover741LeftFrom165To166
