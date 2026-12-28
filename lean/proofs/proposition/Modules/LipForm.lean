import LipEntry
namespace RensLocation
open Finset

lemma lipForm {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y)
    (s : Finset ℕ) (z : ℕ → ℝ) :
    form s x 0 z - form s y 0 z ≤ |x-y|/a * (20/3) * (∑ i ∈ s, w i*(z i)^2) := by
  let c := |x-y|/a
  have nn : 0 ≤ c := by unfold c; positivity
  have yp := ha.trans_le hy
  let K := fun i j => c * entry y i j
  have rows (i : ℕ) (_ : i ∈ s) : (∑ j ∈ s, K i j * 1) ≤ c * (10/3) * 1 := by
    simp only [K,mul_one,← mul_sum]
    exact mul_le_mul_of_nonneg_left (rowSumBound yp i s) nn
  have schur := weightedSchur s K (fun _ => 1) (fun i => |z i|)
    (fun _ => c * (10/3)) (by intro i j; unfold K; rw [entry_symm y i j])
    (fun i j => mul_nonneg nn (entry_nonneg yp i j)) (fun _ => zero_lt_one) rows
  simp only [sq_abs] at schur
  have pair : (∑ i ∈ s, ∑ j ∈ s, entry x i j*z i*z j) -
      (∑ i ∈ s, ∑ j ∈ s, entry y i j*z i*z j) ≤
      ∑ i ∈ s, c*(10/3)*(z i)^2 := by
    refine le_trans ?_ schur
    rw [← sum_sub_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← sub_mul,← sub_mul]
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (lipEntry ha hx hy i j) (abs_nonneg _)) (abs_nonneg _)
  simp only [form,zero_mul,add_zero]
  rw [sub_sub_sub_comm]
  refine (sub_le_sub pair le_rfl).trans ?_
  rw [← sum_sub_distrib,← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [← sub_mul]
  have l := (abs_le.mp (lipPenalty ha hx hy i)).1
  have t : 1 ≤ w i := by unfold w; simp
  have p := mul_le_mul_of_nonneg_right l (sq_nonneg (z i))
  have q := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t nn) (sq_nonneg (z i))
  unfold c at q ⊢
  linarith only [p,q]
end RensLocation
