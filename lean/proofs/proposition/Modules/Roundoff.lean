import FixedTest
namespace RensLocation
open Finset

lemma formResidues (s : Finset ℕ) (v L : ℝ) (y : ℕ → ℝ) :
    form s v L y = ∑ i ∈ s, y i * residue s v L y i := by
  unfold form residue
  simp_rw [mul_sub, mul_sum]
  rw [sum_sub_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => by ring

theorem approximateTest {v L δ : ℝ} {n : ℕ} (hv : 0 < v) (hL : 2/3 < L)
    (hn : 0 < n) (y r : ℕ → ℝ) (hy : ∀ j, n ≤ j → y j = 0) (h0 : y 0 = 1)
    (err : ∀ i < 2*n, |residue (range n) v L y i - r i| ≤ δ)
    (cert : (∑ i ∈ range n, y i * r i) + δ * (∑ i ∈ range n, |y i|) +
      ((∑ i ∈ (range (2*n)).erase 0, (|r i|+δ)^2 / w i) +
      25*v^2*(∑ j ∈ range n, |y j|)^2 / (8*((↑(2*n-1 : ℕ) : ℝ))^4)) /
      (L-2/3) ≤ 0) (N : ℕ) (x : ℕ → ℝ) : form (range N) v L x ≤ 0 := by
  refine fixedTest hv hL hn y hy h0 ?_ N x
  refine le_trans (add_le_add ?_ (div_le_div_of_nonneg_right
    (add_le_add ?_ le_rfl) (sub_nonneg.mpr hL.le))) cert
  · rw [formResidues,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have b := mul_le_mul_of_nonneg_left (err i (by omega)) (abs_nonneg (y i))
    rw [← abs_mul] at b
    linarith only [(abs_le.mp b).2]
  · refine sum_le_sum fun i hi => div_le_div_of_nonneg_right ?_ (by unfold w; positivity)
    have hi' := mem_range.mp (mem_erase.mp hi).2
    have b := abs_add_le (residue (range n) v L y i - r i) (r i)
    rw [sub_add_cancel] at b
    have t := b.trans (add_le_add (err i hi') le_rfl)
    rw [add_comm] at t
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) t 2
end RensLocation
