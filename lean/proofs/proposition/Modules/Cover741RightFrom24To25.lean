import ScaleInterval
import Grid741Right24To24
import Grid741Right25To25
namespace RensLocation.Cover741RightFrom24To25

lemma step24 : covers (72529287327000000000/100000000000000000000) (12063004345/10000000000) (12063731210/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12063004345) (b:=12063731210)
    (l:=72529284059321940416) (r:=72529283369334390762) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right24.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right25.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12063004345/10000000000) (12063731210/10000000000) :=
  step24
end RensLocation.Cover741RightFrom24To25
