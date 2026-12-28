import ScaleInterval
import Grid741Right34To36
import Grid741Right37To40
namespace RensLocation.Cover741RightFrom36To40

lemma step36 : covers (72529287327000000000/100000000000000000000) (12078608782/10000000000) (12080907253/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12078608782) (b:=12080907253)
    (l:=72529254736816639649) (r:=72529247845897006799) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right36.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right37.upper) (by decide)

lemma step37 : covers (72529287327000000000/100000000000000000000) (12080907253/10000000000) (12083437558/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12080907253) (b:=12083437558)
    (l:=72529247845897006799) (r:=72529239496286341388) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right37.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right38.upper) (by decide)

lemma step38 : covers (72529287327000000000/100000000000000000000) (12083437558/10000000000) (12086223183/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12083437558) (b:=12086223183)
    (l:=72529239496286341388) (r:=72529229378647898458) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right38.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right39.upper) (by decide)

lemma step39 : covers (72529287327000000000/100000000000000000000) (12086223183/10000000000) (12089290014/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12086223183) (b:=12089290014)
    (l:=72529229378647898458) (r:=72529217117863340535) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right39.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right40.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12078608782/10000000000) (12089290014/10000000000) :=
  (glue (glue step36 step37) (glue step38 step39))
end RensLocation.Cover741RightFrom36To40
