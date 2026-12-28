import ScaleInterval
import Grid741Right27To27
import Grid741Right28To28
namespace RensLocation.Cover741RightFrom27To28

lemma step27 : covers (72529287327000000000/100000000000000000000) (12065411653/10000000000) (12066380706/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12065411653) (b:=12066380706)
    (l:=72529281521314568999) (r:=72529280295156969475) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right27.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right28.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12065411653/10000000000) (12066380706/10000000000) :=
  step27
end RensLocation.Cover741RightFrom27To28
