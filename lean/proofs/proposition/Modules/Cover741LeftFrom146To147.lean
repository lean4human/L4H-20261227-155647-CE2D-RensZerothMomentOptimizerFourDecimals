import ScaleInterval
import Grid741Left146To146
import Grid741Left147To147
namespace RensLocation.Cover741LeftFrom146To147

lemma step146 : covers (72529287327000000000/100000000000000000000) (12052777854/10000000000) (12053051293/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12052777854) (b:=12053051293)
    (l:=72529286766072774075) (r:=72529286863795890719) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left146.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left147.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12052777854/10000000000) (12053051293/10000000000) :=
  step146
end RensLocation.Cover741LeftFrom146To147
