import ScaleInterval
import Grid741Right25To25
import Grid741Right26To26
namespace RensLocation.Cover741RightFrom25To26

lemma step25 : covers (72529287327000000000/100000000000000000000) (12063731210/10000000000) (12064531191/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12063731210) (b:=12064531191)
    (l:=72529283369334390762) (r:=72529282533599889928) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right25.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right26.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12063731210/10000000000) (12064531191/10000000000) :=
  step25
end RensLocation.Cover741RightFrom25To26
