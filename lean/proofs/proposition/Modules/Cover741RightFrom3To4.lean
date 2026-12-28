import ScaleInterval
import Grid741Right3To3
import Grid741Right4To4
namespace RensLocation.Cover741RightFrom3To4

lemma step3 : covers (72529287327000000000/100000000000000000000) (12056741661/10000000000) (12056838919/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12056741661) (b:=12056838919)
    (l:=72529287268435515999) (r:=72529287256076054460) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right3.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right4.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12056741661/10000000000) (12056838919/10000000000) :=
  step3
end RensLocation.Cover741RightFrom3To4
