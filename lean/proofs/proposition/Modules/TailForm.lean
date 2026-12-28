import TailRows

namespace RensLocation
open Finset

lemma weightedSchur (s : Finset ℕ) (K : ℕ → ℕ → ℝ) (u y M : ℕ → ℝ)
    (symm : ∀ i j, K i j = K j i) (nn : ∀ i j, 0 ≤ K i j)
    (pos : ∀ i, 0 < u i)
    (rows : ∀ i ∈ s, (∑ j ∈ s, K i j * u j) ≤ M i * u i) :
    (∑ i ∈ s, ∑ j ∈ s, K i j * y i * y j) ≤ ∑ i ∈ s, M i * (y i)^2 := by
  let F := fun i j => K i j * u j * ((y i)^2/u i)
  have each (i j : ℕ) : 2*(K i j*y i*y j) ≤ F i j + F j i := by
    unfold F
    rw [symm j i]
    have hi := pos i
    have hj := pos j
    field_simp
    nlinarith only [mul_nonneg (nn i j) (sq_nonneg (u j*y i-u i*y j))]
  have h : 2*(∑ i ∈ s, ∑ j ∈ s, K i j*y i*y j) ≤
      (∑ i ∈ s, ∑ j ∈ s, F i j) + ∑ i ∈ s, ∑ j ∈ s, F j i := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun j _ => each i j
  have rev : (∑ i ∈ s, ∑ j ∈ s, F j i) = ∑ i ∈ s, ∑ j ∈ s, F i j := sum_comm
  rw [rev] at h
  refine le_trans (show (∑ i ∈ s, ∑ j ∈ s, K i j*y i*y j) ≤
      ∑ i ∈ s, ∑ j ∈ s, F i j by linarith only [h]) ?_
  refine sum_le_sum fun i hi => ?_
  unfold F
  rw [← sum_mul]
  refine (mul_le_mul_of_nonneg_right (rows i hi)
    (div_nonneg (sq_nonneg (y i)) (pos i).le)).trans_eq ?_
  rw [mul_assoc, mul_div_cancel₀ _ (pos i).ne']

noncomputable def w (i : ℕ) : ℝ := 2*(i:ℝ)+1

lemma tailForm {v : ℝ} (hv : 0 < v) (s : Finset ℕ) (hs : ∀ i ∈ s, 0 < i)
    (y : ℕ → ℝ) (L : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, entry v i j*y i*y j) -
      (∑ i ∈ s, (penalty v i + L*w i)*(y i)^2) ≤
      ∑ i ∈ s, -((L-2/3)*w i)*(y i)^2 := by
  have h := weightedSchur s (entry v) z y (fun i => (2/3)*w i + penalty v i)
    (entry_symm v) (entry_nonneg hv) (by intro i; unfold z; split <;> norm_num)
    (fun i hi => weightedRow hv i (hs i hi) s)
  apply le_trans (sub_le_sub h (le_refl _))
  apply le_of_eq
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring
end RensLocation
