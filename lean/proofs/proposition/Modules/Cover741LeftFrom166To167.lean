import ScaleInterval
import Grid741Left166To166
import Grid741Left167To167
namespace RensLocation.Cover741LeftFrom166To167

lemma step166 : covers (72529287327000000000/100000000000000000000) (12055332006/10000000000) (12055372324/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055332006) (b:=12055372324)
    (l:=72529287314809024638) (r:=72529287316933238945) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left166.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left167.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055332006/10000000000) (12055372324/10000000000) :=
  step166
end RensLocation.Cover741LeftFrom166To167
