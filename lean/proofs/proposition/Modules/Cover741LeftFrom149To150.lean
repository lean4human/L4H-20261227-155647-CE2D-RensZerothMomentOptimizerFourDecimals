import ScaleInterval
import Grid741Left149To149
import Grid741Left150To150
namespace RensLocation.Cover741LeftFrom149To150

lemma step149 : covers (72529287327000000000/100000000000000000000) (12053525588/10000000000) (12053730789/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12053525588) (b:=12053730789)
    (l:=72529287011136610703) (r:=72529287066168145911) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left149.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left150.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12053525588/10000000000) (12053730789/10000000000) :=
  step149
end RensLocation.Cover741LeftFrom149To150
