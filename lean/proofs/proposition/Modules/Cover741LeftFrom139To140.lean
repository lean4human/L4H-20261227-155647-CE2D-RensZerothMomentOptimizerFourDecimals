import ScaleInterval
import Grid741Left139To139
import Grid741Left140To140
namespace RensLocation.Cover741LeftFrom139To140

lemma step139 : covers (72529287327000000000/100000000000000000000) (12049919664/10000000000) (12050453878/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12049919664) (b:=12050453878)
    (l:=72529285185172872247) (r:=72529285558246961948) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left139.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left140.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12049919664/10000000000) (12050453878/10000000000) :=
  step139
end RensLocation.Cover741LeftFrom139To140
