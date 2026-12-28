import ScaleInterval
import Grid741Right16To16
import Grid741Right17To17
namespace RensLocation.Cover741RightFrom16To17

lemma step16 : covers (72529287327000000000/100000000000000000000) (12059134468/10000000000) (12059472205/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12059134468) (b:=12059472205)
    (l:=72529286621059338893) (r:=72529286472046418231) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right16.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right17.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12059134468/10000000000) (12059472205/10000000000) :=
  step16
end RensLocation.Cover741RightFrom16To17
