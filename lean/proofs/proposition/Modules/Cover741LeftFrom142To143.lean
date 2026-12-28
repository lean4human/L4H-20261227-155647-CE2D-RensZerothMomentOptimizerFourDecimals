import ScaleInterval
import Grid741Left142To142
import Grid741Left143To143
namespace RensLocation.Cover741LeftFrom142To143

lemma step142 : covers (72529287327000000000/100000000000000000000) (12051380550/10000000000) (12051781489/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12051380550) (b:=12051781489)
    (l:=72529286120788180410) (r:=72529286330912166236) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left142.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left143.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12051380550/10000000000) (12051781489/10000000000) :=
  step142
end RensLocation.Cover741LeftFrom142To143
