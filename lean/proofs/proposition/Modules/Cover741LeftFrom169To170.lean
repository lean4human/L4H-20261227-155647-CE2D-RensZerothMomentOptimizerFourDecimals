import ScaleInterval
import Grid741Left169To169
import Grid741Left170To170
namespace RensLocation.Cover741LeftFrom169To170

lemma step169 : covers (72529287327000000000/100000000000000000000) (12055442254/10000000000) (12055472508/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12055442254) (b:=12055472508)
    (l:=72529287320135753225) (r:=72529287321331829988) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left169.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left170.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12055442254/10000000000) (12055472508/10000000000) :=
  step169
end RensLocation.Cover741LeftFrom169To170
