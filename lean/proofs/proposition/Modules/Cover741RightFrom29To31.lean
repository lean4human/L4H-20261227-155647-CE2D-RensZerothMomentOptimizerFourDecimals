import ScaleInterval
import Grid741Right29To29
import Grid741Right30To31
namespace RensLocation.Cover741RightFrom29To31

lemma step29 : covers (72529287327000000000/100000000000000000000) (12067447278/10000000000) (12068621201/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12067447278) (b:=12068621201)
    (l:=72529278809910796773) (r:=72529277010788323004) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right29.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right30.upper) (by decide)

lemma step30 : covers (72529287327000000000/100000000000000000000) (12068621201/10000000000) (12069913302/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12068621201) (b:=12069913302)
    (l:=72529277010788323004) (r:=72529274831402454624) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right30.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right31.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12067447278/10000000000) (12069913302/10000000000) :=
  (glue step29 step30)
end RensLocation.Cover741RightFrom29To31
