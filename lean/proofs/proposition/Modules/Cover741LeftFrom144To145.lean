import ScaleInterval
import Grid741Left144To144
import Grid741Left145To145
namespace RensLocation.Cover741LeftFrom144To145

lemma step144 : covers (72529287327000000000/100000000000000000000) (12052145846/10000000000) (12052476957/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12052145846) (b:=12052476957)
    (l:=72529286504436709268) (r:=72529286647735569375) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left144.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left145.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12052145846/10000000000) (12052476957/10000000000) :=
  step144
end RensLocation.Cover741LeftFrom144To145
