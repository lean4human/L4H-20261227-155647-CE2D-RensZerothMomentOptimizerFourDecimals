import ScaleInterval
import Grid741Right28To28
import Grid741Right29To29
namespace RensLocation.Cover741RightFrom28To29

lemma step28 : covers (72529287327000000000/100000000000000000000) (12066380706/10000000000) (12067447278/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12066380706) (b:=12067447278)
    (l:=72529280295156969475) (r:=72529278809910796773) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right28.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right29.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12066380706/10000000000) (12067447278/10000000000) :=
  step28
end RensLocation.Cover741RightFrom28To29
