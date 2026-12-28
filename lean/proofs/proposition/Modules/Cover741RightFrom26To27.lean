import ScaleInterval
import Grid741Right26To26
import Grid741Right27To27
namespace RensLocation.Cover741RightFrom26To27

lemma step26 : covers (72529287327000000000/100000000000000000000) (12064531191/10000000000) (12065411653/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12064531191) (b:=12065411653)
    (l:=72529282533599889928) (r:=72529281521314568999) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right26.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right27.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12064531191/10000000000) (12065411653/10000000000) :=
  step26
end RensLocation.Cover741RightFrom26To27
