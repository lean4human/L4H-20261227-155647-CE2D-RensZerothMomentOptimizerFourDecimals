import Expansion

namespace RensLocation
open Finset

lemma fourthDiff {x : ℝ} (hx : 0 < x) :
    4 / (x+1)^5 ≤ 1/x^4 - 1/(x+1)^4 := by
  field_simp
  rw [← sub_nonneg]
  ring_nf
  positivity

lemma tailSeries (m n : ℕ) (hm : 0 < m) :
    (∑ i ∈ range n, 4 / ((m:ℝ)+i+1)^5) ≤ 1/(m:ℝ)^4 - 1/((m:ℝ)+n)^4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc (m:ℝ)]
    linarith only [ih, fourthDiff (show 0 < (m:ℝ) + n by positivity)]

lemma tailResidue {s : Finset ℕ} {v L : ℝ} {n i : ℕ}
    (hv : 0 < v) (hn : 0 < n) (hi : 2*n ≤ i)
    (y : ℕ → ℝ) (hy : ∀ j, n ≤ j → y j = 0) :
    |residue s v L y i| ≤ 5*v/(i:ℝ)^2 * ∑ j ∈ s, |y j| := by
  have hi0 : (0:ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  unfold residue
  rw [hy i (by omega), mul_zero, sub_zero, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  by_cases hj : n ≤ j
  · simp [hy j hj]
  have h : j < i := by omega
  have hj' : (2:ℝ)*j ≤ i := by exact_mod_cast (show 2*j ≤ i by omega)
  have a : k v (i-j : ℕ) ≤ 4*v/(i:ℝ)^2 := by
    unfold k
    rw [Nat.cast_sub h.le]
    field_simp
    have b := pow_le_pow_left₀ hi0.le (show (i:ℝ) ≤ 2*(i-j : ℝ) by linarith) 2
    nlinarith only [b, sq_nonneg v]
  have b : k v (i+j+1 : ℕ) ≤ v/(i:ℝ)^2 := by
    unfold k
    apply div_le_div_of_nonneg_left hv.le (by positivity)
    refine le_add_of_nonneg_of_le (sq_nonneg v) (pow_le_pow_left₀ hi0.le ?_ 2)
    exact_mod_cast (show i ≤ i+j+1 by omega)
  rw [abs_mul, abs_of_nonneg (entry_nonneg hv i j)]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold entry
  rw [ite_eq_right (ne_of_gt h),max_eq_left h.le,min_eq_right h.le]
  refine (add_le_add a b).trans_eq ?_
  ring
end RensLocation
