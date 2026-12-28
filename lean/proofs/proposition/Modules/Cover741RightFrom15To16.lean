import ScaleInterval
import Grid741Right15To15
import Grid741Right16To16
namespace RensLocation.Cover741RightFrom15To16

lemma step15 : covers (72529287327000000000/100000000000000000000) (12058827579/10000000000) (12059134468/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12058827579) (b:=12059134468)
    (l:=72529286744097526120) (r:=72529286621059338893) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right15.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right16.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12058827579/10000000000) (12059134468/10000000000) :=
  step15
end RensLocation.Cover741RightFrom15To16
