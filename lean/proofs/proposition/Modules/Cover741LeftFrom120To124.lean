import ScaleInterval
import Grid741Left115To120
import Grid741Left121To124
namespace RensLocation.Cover741LeftFrom120To124

lemma step120 : covers (72529287327000000000/100000000000000000000) (12019764751/10000000000) (12023044001/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12019764751) (b:=12023044001)
    (l:=72529206286918042698) (r:=72529220375101132604) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left120.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left121.upper) (by decide)

lemma step121 : covers (72529287327000000000/100000000000000000000) (12023044001/10000000000) (12026025289/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12023044001) (b:=12026025289)
    (l:=72529220375101132604) (r:=72529232016662583536) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left121.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left122.upper) (by decide)

lemma step122 : covers (72529287327000000000/100000000000000000000) (12026025289/10000000000) (12028735572/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12026025289) (b:=12028735572)
    (l:=72529232016662583536) (r:=72529241635872470799) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left122.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left123.upper) (by decide)

lemma step123 : covers (72529287327000000000/100000000000000000000) (12028735572/10000000000) (12031199388/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12028735572) (b:=12031199388)
    (l:=72529241635872470799) (r:=72529249583581444728) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left123.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left124.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12019764751/10000000000) (12031199388/10000000000) :=
  (glue (glue step120 step121) (glue step122 step123))
end RensLocation.Cover741LeftFrom120To124
