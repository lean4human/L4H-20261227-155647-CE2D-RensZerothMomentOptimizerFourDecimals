import FiniteTest
namespace RensLocation
open Finset

lemma restrictSum {n m : ℕ} (hm : n ≤ m) (f : ℕ → ℝ)
    (h : ∀ i, n ≤ i → f i = 0) :
    (∑ i ∈ range m, f i) = ∑ i ∈ range n, f i := by
  symm
  apply sum_subset (range_mono hm)
  intro i _ hi
  exact h i (le_of_not_gt (mt mem_range.mpr hi))

lemma restrictForm {n m : ℕ} (hm : n ≤ m) (v L : ℝ)
    (y : ℕ → ℝ) (hy : ∀ j, n ≤ j → y j = 0) :
    form (range m) v L y = form (range n) v L y := by
  unfold form
  congr 1
  · rw [restrictSum hm _ (fun i hi => by simp [hy i hi])]
    exact sum_congr rfl fun i _ => restrictSum hm _ fun j hj => by simp [hy j hj]
  · exact restrictSum hm _ fun i hi => by simp [hy i hi]

theorem fixedTest {v L : ℝ} {n : ℕ} (hv : 0 < v) (hL : 2/3 < L)
    (hn : 0 < n) (y : ℕ → ℝ) (hy : ∀ j, n ≤ j → y j = 0) (h0 : y 0 = 1)
    (cert : form (range n) v L y +
      ((∑ i ∈ (range (2*n)).erase 0, residue (range n) v L y i ^ 2 / w i) +
      25*v^2*(∑ j ∈ range n, |y j|)^2 / (8*((↑(2*n-1 : ℕ) : ℝ))^4)) /
      (L-2/3) ≤ 0) (N : ℕ) (x : ℕ → ℝ) : form (range N) v L x ≤ 0 := by
  let z := fun i => if i < N then x i else 0
  have hz (i : ℕ) (hi : N ≤ i) : z i = 0 := ite_eq_right (not_lt.mpr hi)
  have eq : form (range N) v L z = form (range N) v L x := by
    unfold form
    congr 1
    · refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      simp [z,mem_range.mp hi,mem_range.mp hj]
    · exact sum_congr rfl fun i hi => by simp [z,mem_range.mp hi]
  rw [← eq, ← restrictForm (show N ≤ 2*n+N by omega) v L z hz]
  apply finiteTest hv hL hn y hy h0
  have hm : n ≤ 2*n+N := by omega
  have e (i : ℕ) : residue (range (2*n+N)) v L y i = residue (range n) v L y i := by
    unfold residue
    exact congrArg (fun a => a - (penalty v i + L*w i)*y i)
      (restrictSum hm (fun j => entry v i j*y j) fun j hj => by simp [hy j hj])
  simp_rw [restrictForm hm v L y hy, e,
    restrictSum hm (fun j => |y j|) (fun j hj => by simp [hy j hj])]
  exact cert
end RensLocation
