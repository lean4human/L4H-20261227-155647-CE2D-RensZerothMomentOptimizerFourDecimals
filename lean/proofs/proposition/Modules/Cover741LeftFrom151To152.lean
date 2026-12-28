import ScaleInterval
import Grid741Left151To151
import Grid741Left152To152
namespace RensLocation.Cover741LeftFrom151To152

lemma step151 : covers (72529287327000000000/100000000000000000000) (12053917262/10000000000) (12054086716/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12053917262) (b:=12054086716)
    (l:=72529287111612350249) (r:=72529287149139378908) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left151.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left152.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12053917262/10000000000) (12054086716/10000000000) :=
  step151
end RensLocation.Cover741LeftFrom151To152
