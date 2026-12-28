import ScaleInterval
import Grid741Right14To14
import Grid741Right15To15
namespace RensLocation.Cover741RightFrom14To15

lemma step14 : covers (72529287327000000000/100000000000000000000) (12058548719/10000000000) (12058827579/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12058548719) (b:=12058827579)
    (l:=72529286845689431010) (r:=72529286744097526120) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right14.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right15.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12058548719/10000000000) (12058827579/10000000000) :=
  step14
end RensLocation.Cover741RightFrom14To15
