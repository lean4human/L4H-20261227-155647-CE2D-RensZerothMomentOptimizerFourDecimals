import ScaleInterval
import Grid741Left138To138
import Grid741Left139To139
namespace RensLocation.Cover741LeftFrom138To139

lemma step138 : covers (72529287327000000000/100000000000000000000) (12049331830/10000000000) (12049919664/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12049331830) (b:=12049919664)
    (l:=72529284733429056380) (r:=72529285185172872247) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left138.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left139.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12049331830/10000000000) (12049919664/10000000000) :=
  step138
end RensLocation.Cover741LeftFrom138To139
