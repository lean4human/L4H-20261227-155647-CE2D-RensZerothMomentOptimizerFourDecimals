import ScaleInterval
import Grid741Left143To143
import Grid741Left144To144
namespace RensLocation.Cover741LeftFrom143To144

lemma step143 : covers (72529287327000000000/100000000000000000000) (12051781489/10000000000) (12052145846/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12051781489) (b:=12052145846)
    (l:=72529286330912166236) (r:=72529286504436709268) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left143.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left144.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12051781489/10000000000) (12052145846/10000000000) :=
  step143
end RensLocation.Cover741LeftFrom143To144
