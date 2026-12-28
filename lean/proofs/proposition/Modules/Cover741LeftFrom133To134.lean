import ScaleInterval
import Grid741Left133To133
import Grid741Left134To134
namespace RensLocation.Cover741LeftFrom133To134

lemma step133 : covers (72529287327000000000/100000000000000000000) (12045380195/10000000000) (12046328370/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12045380195) (b:=12046328370)
    (l:=72529280575496728410) (r:=72529281751159592977) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left133.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left134.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12045380195/10000000000) (12046328370/10000000000) :=
  step133
end RensLocation.Cover741LeftFrom133To134
