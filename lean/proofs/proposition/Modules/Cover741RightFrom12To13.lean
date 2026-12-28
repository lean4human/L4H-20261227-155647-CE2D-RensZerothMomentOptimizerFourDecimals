import ScaleInterval
import Grid741Right12To12
import Grid741Right13To13
namespace RensLocation.Cover741RightFrom12To13

lemma step12 : covers (72529287327000000000/100000000000000000000) (12058065077/10000000000) (12058295327/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12058065077) (b:=12058295327)
    (l:=72529286998837148975) (r:=72529286929573775694) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right12.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right13.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12058065077/10000000000) (12058295327/10000000000) :=
  step12
end RensLocation.Cover741RightFrom12To13
