import IntegerRows
namespace RensLocation
open Finset

lemma scaledBound {S M : ℕ} {y : ℕ → ℕ} (h : ∀ j, y j ≤ M) (j : ℕ) :
    |scaled S y j| ≤ (M:ℝ)/S := by
  unfold scaled
  rw [abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h j) (by positivity)

lemma scaledSupport {S n : ℕ} {y : ℕ → ℕ} (h : ∀ j, n ≤ j → y j = 0)
    (j : ℕ) (hj : n ≤ j) : scaled S y j = 0 := by
  simp [scaled,h j hj]

theorem integerLower {S T t n M L : ℕ} (hs : 0 < S) (ht : 0 < T) (hp : 0 < t)
    (y : ℕ → ℕ) (bound : ∀ j, y j ≤ M) (hy : ∀ j, n ≤ j → y j = 0)
    (cert : (errN n M y : ℤ)*↑(∑ i ∈ range n, y i) < dotZ n y (rowZ S T t n L y)) :
    0 < form (range n) ((t:ℝ)/T) ((L:ℝ)/S) (scaled S y) := by
  refine lowerPoint hs ht hp (by positivity : 0 ≤ (M:ℝ)/S)
    (scaled S y) (scaledBound bound) (scaledSupport hy) ?_
  rw [scaledError,scaledSum,scaledDot,div_mul_div_comm,← pow_succ]
  exact (div_lt_div_iff_of_pos_right (by positivity : 0 < (S:ℝ)^3)).mpr
    (by exact_mod_cast cert)
end RensLocation
