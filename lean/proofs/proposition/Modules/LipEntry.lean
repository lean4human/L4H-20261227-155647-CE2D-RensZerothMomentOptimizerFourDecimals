import ChordEntries
namespace RensLocation
open Finset

lemma lipK {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) (j : ℕ) :
    |k x j - k y j| ≤ |x-y|/a * k y j := by
  have xp := ha.trans_le hx
  have yp := ha.trans_le hy
  have iden : k x j - k y j =
      (x-y)*((j:ℝ)^2-x*y)/((x^2+(j:ℝ)^2)*(y^2+(j:ℝ)^2)) := by
    unfold k
    field_simp
    ring
  have h : |(j:ℝ)^2-x*y| *a ≤ y*(x^2+(j:ℝ)^2) := by
    have ab (v : ℝ) : |v| *a = |v*a| := by rw [abs_mul,abs_of_pos ha]
    rw [ab,abs_le]
    have c := mul_le_mul_of_nonneg_right hx (mul_pos xp yp).le
    have d := mul_le_mul_of_nonneg_right hy (sq_nonneg (j:ℝ))
    constructor
    · linarith only [c, mul_nonneg ha.le (sq_nonneg (j:ℝ)), mul_nonneg yp.le (sq_nonneg (j:ℝ))]
    · linarith only [d, mul_nonneg yp.le (sq_nonneg x), mul_nonneg ha.le (mul_pos xp yp).le]
  rw [iden,abs_div,abs_mul,abs_of_pos (by positivity : 0 < (x^2+(j:ℝ)^2)*(y^2+(j:ℝ)^2))]
  unfold k
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (abs_nonneg (x-y))]

lemma lipEntry {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) (i j : ℕ) :
    |entry x i j - entry y i j| ≤ |x-y|/a * entry y i j := by
  by_cases h : i = j
  · simp only [entry,h,ite_true,zero_add]
    exact lipK ha hx hy _
  simp only [entry,ite_eq_right h]
  rw [add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (lipK ha hx hy _) (lipK ha hx hy _))

lemma lipPenalty {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hy : a ≤ y) (i : ℕ) :
    |penalty x i - penalty y i| ≤ |x-y|/a * (10/3) := by
  unfold penalty
  rw [← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have t := partialSum (ha.trans_le hy) (Icc 1 i) (fun j hj => (mem_Icc.mp hj).1)
  have u := mul_le_mul_of_nonneg_left t (show 0 ≤ |x-y|/a by positivity)
  rw [mul_sum] at u
  have h := (abs_sum_le_sum_abs (fun j : ℕ => k x j - k y j) (Icc 1 i)).trans
    ((sum_le_sum fun j _ => lipK ha hx hy j).trans u)
  linarith only [h]
end RensLocation
