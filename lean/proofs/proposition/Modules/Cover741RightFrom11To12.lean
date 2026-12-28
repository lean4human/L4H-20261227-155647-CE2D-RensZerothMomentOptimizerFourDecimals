import ScaleInterval
import Grid741Right11To11
import Grid741Right12To12
namespace RensLocation.Cover741RightFrom11To12

lemma step11 : covers (72529287327000000000/100000000000000000000) (12057855854/10000000000) (12058065077/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12057855854) (b:=12058065077)
    (l:=72529287056028478325) (r:=72529286998837148975) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right11.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right12.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12057855854/10000000000) (12058065077/10000000000) :=
  step11
end RensLocation.Cover741RightFrom11To12
