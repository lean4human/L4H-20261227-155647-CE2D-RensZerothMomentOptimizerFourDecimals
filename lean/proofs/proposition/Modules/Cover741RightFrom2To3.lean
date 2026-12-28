import ScaleInterval
import Grid741Right2To2
import Grid741Right3To3
namespace RensLocation.Cover741RightFrom2To3

lemma step2 : covers (72529287327000000000/100000000000000000000) (12056653284/10000000000) (12056741661/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12056653284) (b:=12056741661)
    (l:=72529287278641021305) (r:=72529287268435515999) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right2.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right3.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12056653284/10000000000) (12056741661/10000000000) :=
  step2
end RensLocation.Cover741RightFrom2To3
