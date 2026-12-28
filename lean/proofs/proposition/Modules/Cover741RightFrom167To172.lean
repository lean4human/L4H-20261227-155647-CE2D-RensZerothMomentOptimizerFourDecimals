import ScaleInterval
import Grid741Right144To167
import Grid741Right168To172
namespace RensLocation.Cover741RightFrom167To172

lemma step167 : covers (72529287327000000000/100000000000000000000) (142506960159/10000000000) (146465486829/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=142506960159) (b:=146465486829)
    (l:=71834842882694444445) (r:=71834842882694444445) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right167.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right168.upper) (by decide)

lemma step168 : covers (72529287327000000000/100000000000000000000) (146465486829/10000000000) (150533972573/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=146465486829) (b:=150533972573)
    (l:=71834842882694444445) (r:=71834842882694444445) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right168.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right169.upper) (by decide)

lemma step169 : covers (72529287327000000000/100000000000000000000) (150533972573/10000000000) (154715471810/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=150533972573) (b:=154715471810)
    (l:=71834842882694444445) (r:=71834842882694444445) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right169.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right170.upper) (by decide)

lemma step170 : covers (72529287327000000000/100000000000000000000) (154715471810/10000000000) (159013123804/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=154715471810) (b:=159013123804)
    (l:=71834842882694444445) (r:=71834842882694444445) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right170.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right171.upper) (by decide)

lemma step171 : covers (72529287327000000000/100000000000000000000) (159013123804/10000000000) (160000000000/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=159013123804) (b:=160000000000)
    (l:=71834842882694444445) (r:=71834842882694444445) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right171.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right172.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (142506960159/10000000000) (160000000000/10000000000) :=
  (glue (glue step167 step168) (glue step169 (glue step170 step171)))
end RensLocation.Cover741RightFrom167To172
