import ScaleInterval
import Grid741Left158To158
import Grid741Left159To159
namespace RensLocation.Cover741LeftFrom158To159

lemma step158 : covers (72529287327000000000/100000000000000000000) (12054823778/10000000000) (12054910489/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12054823778) (b:=12054910489)
    (l:=72529287270608117835) (r:=72529287280433812736) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left158.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left159.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12054823778/10000000000) (12054910489/10000000000) :=
  step158
end RensLocation.Cover741LeftFrom158To159
