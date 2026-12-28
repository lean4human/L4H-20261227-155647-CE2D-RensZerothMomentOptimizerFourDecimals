import ScaleInterval
import Grid741Left167To167
import Grid741Left168To168
namespace RensLocation.Cover741LeftFrom167To168

lemma step167 : covers (72529287327000000000/100000000000000000000) (12055372324/10000000000) (12055408961/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055372324) (b:=12055408961)
    (l:=72529287316933238945) (r:=72529287318687301724) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left167.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left168.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055372324/10000000000) (12055408961/10000000000) :=
  step167
end RensLocation.Cover741LeftFrom167To168
