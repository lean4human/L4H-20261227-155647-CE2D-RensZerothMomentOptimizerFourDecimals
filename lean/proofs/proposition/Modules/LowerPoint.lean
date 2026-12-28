import PointTest
namespace RensLocation
open Finset

theorem lowerPoint {S T t n : ℕ} (hs : 0 < S) (ht : 0 < T) (hp : 0 < t)
    {M L : ℝ} (hm : 0 ≤ M) (y : ℕ → ℝ)
    (bound : ∀ j, |y j| ≤ M) (hy : ∀ j, n ≤ j → y j = 0)
    (cert : errorBudget S n y M * (∑ i ∈ range n, |y i|) <
      ∑ i ∈ range n, y i * approxRow n (kernelTable S T t) L y i) :
    0 < form (range n) ((t:ℝ)/T) L y := by
  rw [formResidues]
  apply lt_of_lt_of_le (sub_pos.mpr cert)
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have h := mem_range.mp hi
  have b := mul_le_mul_of_nonneg_left
    (tableBound hs ht hp hm L y bound hy i (by omega)) (abs_nonneg (y i))
  rw [← abs_mul] at b
  linarith only [(abs_le.mp b).1]
end RensLocation
