import TailBound
namespace RensLocation
open Finset

theorem finiteTest {v L : ℝ} {n : ℕ} (hv : 0 < v) (hL : 2/3 < L)
    (hn : 0 < n) (y : ℕ → ℝ) (hy : ∀ j, n ≤ j → y j = 0) (h0 : y 0 = 1)
    (N : ℕ) (cert : form (range (2*n+N)) v L y +
      ((∑ i ∈ (range (2*n)).erase 0, residue (range (2*n+N)) v L y i ^ 2 / w i) +
      25*v^2*(∑ j ∈ range (2*n+N), |y j|)^2 / (8*((↑(2*n-1 : ℕ) : ℝ))^4)) /
      (L-2/3) ≤ 0) (x : ℕ → ℝ) : form (range (2*n+N)) v L x ≤ 0 := by
  let s := range (2*n+N)
  let f := fun i => residue s v L y i ^ 2 / w i
  have e : (∑ i ∈ s.erase 0, f i) =
      (∑ i ∈ (range (2*n)).erase 0, f i) + ∑ j ∈ range N, f (2*n+j) := by
    suffices h : (∑ i ∈ s.erase 0, f i) + f 0 = ((∑ i ∈ (range (2*n)).erase 0, f i) + ∑ j ∈ range N, f (2*n+j)) + f 0 from add_right_cancel h
    rw [sum_erase_add _ _ (show 0 ∈ s by unfold s; simp; omega),
      add_right_comm, sum_erase_add _ _ (show 0 ∈ range (2*n) by simp; omega)]
    exact sum_range_add f (2*n) N
  refine upperTest s hv hL y h0 ?_ x
  have d : ∀ i, residue s v L y i ^ 2 / ((L-2/3)*w i) = f i / (L-2/3) := by
    intro i
    unfold f
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  simp_rw [d]
  simp_rw [div_eq_mul_inv (f _) (L-2/3)]
  rw [← sum_mul, ← div_eq_mul_inv, e]
  exact le_trans (add_le_add le_rfl (div_le_div_of_nonneg_right
    (add_le_add le_rfl (tailBound (s:=s) (L:=L) hv hn y hy N))
    (sub_nonneg.mpr hL.le))) cert
end RensLocation
