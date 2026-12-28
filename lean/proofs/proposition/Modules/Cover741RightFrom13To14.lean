import ScaleInterval
import Grid741Right13To13
import Grid741Right14To14
namespace RensLocation.Cover741RightFrom13To14

lemma step13 : covers (72529287327000000000/100000000000000000000) (12058295327/10000000000) (12058548719/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12058295327) (b:=12058548719)
    (l:=72529286929573775694) (r:=72529286845689431010) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right13.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right14.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12058295327/10000000000) (12058548719/10000000000) :=
  step13
end RensLocation.Cover741RightFrom13To14
