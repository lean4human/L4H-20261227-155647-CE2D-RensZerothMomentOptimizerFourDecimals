import ScaleInterval
import Grid741Left159To159
import Grid741Left160To160
namespace RensLocation.Cover741LeftFrom159To160

lemma step159 : covers (72529287327000000000/100000000000000000000) (12054910489/10000000000) (12054989285/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12054910489) (b:=12054989285)
    (l:=72529287280433812736) (r:=72529287288547535351) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left159.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left160.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12054910489/10000000000) (12054989285/10000000000) :=
  step159
end RensLocation.Cover741LeftFrom159To160
