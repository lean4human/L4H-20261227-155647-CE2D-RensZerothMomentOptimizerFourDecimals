import ScaleInterval
import Grid741Left121To124
import Grid741Left125To127
namespace RensLocation.Cover741LeftFrom124To127

lemma step124 : covers (72529287327000000000/100000000000000000000) (12031199388/10000000000) (12033439070/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12031199388) (b:=12033439070)
    (l:=72529249583581444728) (r:=72529256149888971215) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left124.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left125.upper) (by decide)

lemma step125 : covers (72529287327000000000/100000000000000000000) (12033439070/10000000000) (12035474942/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12033439070) (b:=12035474942)
    (l:=72529256149888971215) (r:=72529261574635584299) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left125.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left126.upper) (by decide)

lemma step126 : covers (72529287327000000000/100000000000000000000) (12035474942/10000000000) (12037325496/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12035474942) (b:=12037325496)
    (l:=72529261574635584299) (r:=72529266056084732380) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left126.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Left127.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12031199388/10000000000) (12037325496/10000000000) :=
  (glue step124 (glue step125 step126))
end RensLocation.Cover741LeftFrom124To127
