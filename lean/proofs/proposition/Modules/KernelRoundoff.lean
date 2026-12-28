import Roundoff
namespace RensLocation
open Finset

noncomputable def rounded (q : ℕ → ℝ) (i j : ℕ) :=
  q (max i j - min i j) + q (i+j+1)

noncomputable def approxRow (n : ℕ) (q : ℕ → ℝ) (L : ℝ) (y : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ range n, rounded q i j * y j) - (2*(∑ j ∈ Icc 1 i, q j) + L*w i)*y i

lemma residueError {v L ε M : ℝ} {n : ℕ} {y q : ℕ → ℝ}
    (he : 0 ≤ ε) (hm : 0 ≤ M) (bound : ∀ j, |y j| ≤ M)
    (hy : ∀ j, n ≤ j → y j = 0) (zero : q 0 = 0)
    (hq : ∀ j, 0 < j → j ≤ 3*n → |k v j - q j| ≤ ε)
    (i : ℕ) (hi : i < 2*n) :
    |residue (range n) v L y i - approxRow n q L y i| ≤
      2*ε*(∑ j ∈ range n, |y j|) + 2*(n:ℝ)*ε*M := by
  have point (j : ℕ) (hj : j < n) : |entry v i j - rounded q i j| ≤ 2*ε := by
    have h := hq (i+j+1) (by omega) (by omega)
    unfold entry rounded
    by_cases e : i = j
    · subst j
      simp only [ite_true,max_self,min_self,Nat.sub_self,zero,zero_add]
      linarith
    rw [ite_eq_right e, add_sub_add_comm, two_mul]
    exact (abs_add_le _ _).trans (add_le_add (hq _ (by omega) (by omega)) h)
  have rows : |(∑ j ∈ range n, entry v i j*y j) -
      (∑ j ∈ range n, rounded q i j*y j)| ≤ 2*ε*(∑ j ∈ range n, |y j|) := by
    rw [← sum_sub_distrib,mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    rw [← sub_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (point j (mem_range.mp hj)) (abs_nonneg _)
  have diag : |(penalty v i + L*w i)*y i -
      (2*(∑ j ∈ Icc 1 i, q j) + L*w i)*y i| ≤ 2*(n:ℝ)*ε*M := by
    by_cases h : n ≤ i
    · rw [hy i h,mul_zero,mul_zero,sub_zero,abs_zero]
      positivity
    have b : |∑ j ∈ Icc 1 i, (k v j - q j)| ≤ (n:ℝ)*ε := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ Icc 1 i, ε := sum_le_sum fun j hj => by
          obtain ⟨a,b⟩ := mem_Icc.mp hj
          exact hq j a (by omega)
        _ = (i:ℝ)*ε := by simp [Nat.card_Icc]
        _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show i ≤ n by omega)) he
    unfold penalty
    rw [← sub_mul, add_sub_add_right_eq_sub, ← mul_sub, ← sum_sub_distrib,
      abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2), mul_assoc 2 (n:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left b (by norm_num)) (bound i)
      (abs_nonneg _) (by positivity)
  unfold residue approxRow
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add rows diag)
end RensLocation
