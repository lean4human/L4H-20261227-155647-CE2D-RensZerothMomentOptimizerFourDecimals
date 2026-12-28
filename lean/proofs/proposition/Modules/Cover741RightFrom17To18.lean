import ScaleInterval
import Grid741Right17To17
import Grid741Right18To18
namespace RensLocation.Cover741RightFrom17To18

lemma step17 : covers (72529287327000000000/100000000000000000000) (12059472205/10000000000) (12059843892/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12059472205) (b:=12059843892)
    (l:=72529286472046418231) (r:=72529286291574190299) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right17.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right18.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12059472205/10000000000) (12059843892/10000000000) :=
  step17
end RensLocation.Cover741RightFrom17To18
