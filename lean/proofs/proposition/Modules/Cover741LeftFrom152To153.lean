import ScaleInterval
import Grid741Left152To152
import Grid741Left153To153
namespace RensLocation.Cover741LeftFrom152To153

lemma step152 : covers (72529287327000000000/100000000000000000000) (12054086716/10000000000) (12054240704/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12054086716) (b:=12054240704)
    (l:=72529287149139378908) (r:=72529287180128443737) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left152.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left153.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12054086716/10000000000) (12054240704/10000000000) :=
  step152
end RensLocation.Cover741LeftFrom152To153
