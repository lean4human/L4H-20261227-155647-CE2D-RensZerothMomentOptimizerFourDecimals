import ScaleInterval
import Grid741Left128To129
import Grid741Left130To131
namespace RensLocation.Cover741LeftFrom129To131

lemma step129 : covers (72529287327000000000/100000000000000000000) (12040536426/10000000000) (12041926027/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12040536426) (b:=12041926027)
    (l:=72529272816174465790) (r:=72529275342196461444) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left129.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left130.upper) (by decide)

lemma step130 : covers (72529287327000000000/100000000000000000000) (12041926027/10000000000) (12043189020/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12041926027) (b:=12043189020)
    (l:=72529275342196461444) (r:=72529277428681973640) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left130.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left131.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12040536426/10000000000) (12043189020/10000000000) :=
  (glue step129 step130)
end RensLocation.Cover741LeftFrom129To131
