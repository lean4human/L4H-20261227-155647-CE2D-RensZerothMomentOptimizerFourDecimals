import ScaleInterval
import Grid741Right30To31
import Grid741Right32To33
namespace RensLocation.Cover741RightFrom31To33

lemma step31 : covers (72529287327000000000/100000000000000000000) (12069913302/10000000000) (12071335504/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12069913302) (b:=12071335504)
    (l:=72529274831402454624) (r:=72529272191307371787) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right31.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right32.upper) (by decide)

lemma step32 : covers (72529287327000000000/100000000000000000000) (12071335504/10000000000) (12072900939/10000000000) := by
  simpa only [Nat.cast_ofNat] using edge (S:=100000000000000000000) (T:=10000000000) (a:=12071335504) (b:=12072900939)
    (l:=72529272191307371787) (r:=72529268993013205780) (P:=72529287327000000000) (by decide) (by decide) (by decide) (by decide)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right32.upper)
    (by simpa only [pointBound,Nat.cast_ofNat] using Node741Right33.upper) (by decide)

theorem covered : covers (72529287327000000000/100000000000000000000) (12069913302/10000000000) (12072900939/10000000000) :=
  (glue step31 step32)
end RensLocation.Cover741RightFrom31To33
