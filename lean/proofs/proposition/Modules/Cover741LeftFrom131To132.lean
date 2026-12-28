import ScaleInterval
import Grid741Left130To131
import Grid741Left132To132
namespace RensLocation.Cover741LeftFrom131To132

lemma step131 : covers (72529287327000000000/100000000000000000000) (12043189020/10000000000) (12044336919/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12043189020) (b:=12044336919)
    (l:=72529277428681973640) (r:=72529279152063994960) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left131.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left132.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12043189020/10000000000) (12044336919/10000000000) :=
  step131
end RensLocation.Cover741LeftFrom131To132
