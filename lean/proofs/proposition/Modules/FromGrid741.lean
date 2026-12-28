import Attainment
import NormalizeLow
import ScaleInterval
import Low741
namespace RensLocation

theorem fromGrid741
    (left : covers (72529287327000000000/100000000000000000000) (1/8) (120555/100000))
    (right : covers (72529287327000000000/100000000000000000000) (120565/100000) 16) :
    (∃ v : ℝ, 0 < v ∧ (120555 : ℝ) / 100000 ≤ v ∧ v < 120565 / 100000 ∧
    ∀ u : ℝ, 0 < u → rensEinsteinTop u / u ≤ rensEinsteinTop v / v) := by
  have e : scaled 100000000000000000000 Low741.lowY 0 ≠ 0 := by
    change (100000000000000000000 : ℕ) / (100000000000000000000 : ℝ) ≠ 0
    norm_num
  have low := lowScore (by decide) (by norm_num) e Low741.lowChecked
  refine locate (by norm_num [Set.mem_Icc]) (by norm_num) low ?_ ?_
  · intro v hv
    exact upperAt (by linarith [hv.1]) (left v hv.1 hv.2)
  · intro v hv
    exact upperAt (by linarith [hv.1]) (right v hv.1 hv.2)
end RensLocation
