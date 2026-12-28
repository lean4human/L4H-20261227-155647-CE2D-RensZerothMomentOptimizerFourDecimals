import ScaleInterval
import Grid741Left157To157
import Grid741Left158To158
namespace RensLocation.Cover741LeftFrom157To158

lemma step157 : covers (72529287327000000000/100000000000000000000) (12054728357/10000000000) (12054823778/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12054728357) (b:=12054823778)
    (l:=72529287258709244375) (r:=72529287270608117835) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left157.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left158.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12054728357/10000000000) (12054823778/10000000000) :=
  step157
end RensLocation.Cover741LeftFrom157To158
