import ScaleInterval
import Grid741Right23To23
import Grid741Right24To24
namespace RensLocation.Cover741RightFrom23To24

lemma step23 : covers (72529287327000000000/100000000000000000000) (12062343907/10000000000) (12063004345/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12062343907) (b:=12063004345)
    (l:=72529284628988433594) (r:=72529284059321940416) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right23.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right24.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12062343907/10000000000) (12063004345/10000000000) :=
  step23
end RensLocation.Cover741RightFrom23To24
