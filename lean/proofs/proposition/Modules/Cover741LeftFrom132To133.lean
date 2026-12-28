import ScaleInterval
import Grid741Left132To132
import Grid741Left133To133
namespace RensLocation.Cover741LeftFrom132To133

lemma step132 : covers (72529287327000000000/100000000000000000000) (12044336919/10000000000) (12045380195/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12044336919) (b:=12045380195)
    (l:=72529279152063994960) (r:=72529280575496728410) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left132.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left133.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12044336919/10000000000) (12045380195/10000000000) :=
  step132
end RensLocation.Cover741LeftFrom132To133
