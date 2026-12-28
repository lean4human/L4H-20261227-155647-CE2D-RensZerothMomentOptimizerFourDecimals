import ScaleInterval
import Grid741Left125To127
import Grid741Left128To129
namespace RensLocation.Cover741LeftFrom127To129

lemma step127 : covers (72529287327000000000/100000000000000000000) (12037325496/10000000000) (12039007556/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12037325496) (b:=12039007556)
    (l:=72529266056084732380) (r:=72529269758116078613) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left127.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left128.upper) (by decide)

lemma step128 : covers (72529287327000000000/100000000000000000000) (12039007556/10000000000) (12040536426/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12039007556) (b:=12040536426)
    (l:=72529269758116078613) (r:=72529272816174465790) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left128.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left129.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12037325496/10000000000) (12040536426/10000000000) :=
  (glue step127 step128)
end RensLocation.Cover741LeftFrom127To129
