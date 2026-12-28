import ScaleInterval
import Grid741Left168To168
import Grid741Left169To169
namespace RensLocation.Cover741LeftFrom168To169

lemma step168 : covers (72529287327000000000/100000000000000000000) (12055408961/10000000000) (12055442254/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055408961) (b:=12055442254)
    (l:=72529287318687301724) (r:=72529287320135753225) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left168.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left169.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055408961/10000000000) (12055442254/10000000000) :=
  step168
end RensLocation.Cover741LeftFrom168To169
