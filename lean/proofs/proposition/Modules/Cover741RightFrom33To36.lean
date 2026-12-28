import ScaleInterval
import Grid741Right32To33
import Grid741Right34To36
namespace RensLocation.Cover741RightFrom33To36

lemma step33 : covers (72529287327000000000/100000000000000000000) (12072900939/10000000000) (12074624072/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12072900939) (b:=12074624072)
    (l:=72529268993013205780) (r:=72529265118365895486) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right33.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right34.upper) (by decide)

lemma step34 : covers (72529287327000000000/100000000000000000000) (12074624072/10000000000) (12076520835/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12074624072) (b:=12076520835)
    (l:=72529265118365895486) (r:=72529260424162814770) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right34.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right35.upper) (by decide)

lemma step35 : covers (72529287327000000000/100000000000000000000) (12076520835/10000000000) (12078608782/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12076520835) (b:=12078608782)
    (l:=72529260424162814770) (r:=72529254736816639649) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right35.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right36.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12072900939/10000000000) (12078608782/10000000000) :=
  (glue step33 (glue step34 step35))
end RensLocation.Cover741RightFrom33To36
