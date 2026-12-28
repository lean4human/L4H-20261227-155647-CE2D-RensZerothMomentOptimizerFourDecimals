import Expansion
namespace RensLocation
open Finset

noncomputable def diff (a x b : ℝ) (f : ℝ → ℝ) :=
  (b-a)*f x - ((b-x)*f a + (x-a)*f b)

noncomputable def factor (a x b : ℝ) := (b-a)*((x-a)*(b-x)) * (3/a^2)

lemma factor_nn {a x b : ℝ} (hx : a ≤ x) (hb : x ≤ b) :
    0 ≤ factor a x b := by
  unfold factor
  exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hx.trans hb))
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hb))) (by positivity)

lemma diffSum (a x b : ℝ) (s : Finset ℕ) (f : ℕ → ℝ → ℝ) :
    diff a x b (fun v => ∑ i ∈ s, f i v) = ∑ i ∈ s, diff a x b (f i) := by
  simp only [diff,mul_sum,sum_sub_distrib,sum_add_distrib]

lemma diffKernel {a x b : ℝ} (ha : 0 < a) (hx : a ≤ x) (hb : x ≤ b) (j : ℕ) :
    |diff a x b (fun v => k v j)| ≤ factor a x b * k x j := by
  unfold diff factor
  rw [mul_assoc _ (3/a^2)]
  exact kernelChord ha hx hb j

lemma diffEntry {a x b : ℝ} (ha : 0 < a) (hx : a ≤ x) (hb : x ≤ b) (i j : ℕ) :
    |diff a x b (fun v => entry v i j)| ≤ factor a x b * entry x i j := by
  by_cases h : i = j
  · simp only [entry,h,ite_true,zero_add]
    exact diffKernel ha hx hb _
  simp only [entry,ite_eq_right h]
  have e (f g : ℝ → ℝ) : diff a x b (fun v => f v + g v) =
      diff a x b f + diff a x b g := by unfold diff; ring
  rw [e (fun v => k v (max i j-min i j : ℕ)) (fun v => k v (i+j+1 : ℕ)),mul_add]
  exact (abs_add_le _ _).trans (add_le_add (diffKernel ha hx hb _) (diffKernel ha hx hb _))

lemma diffPenalty {a x b : ℝ} (ha : 0 < a) (hx : a ≤ x) (hb : x ≤ b) (i : ℕ) :
    |diff a x b (fun v => penalty v i)| ≤ factor a x b * (10/3) := by
  have eq : diff a x b (fun v => penalty v i) =
      2 * ∑ j ∈ Icc 1 i, diff a x b (fun v => k v j) := by
    rw [← diffSum a x b _ (fun j v => k v j)]
    unfold penalty diff
    ring
  rw [eq,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have t := partialSum (ha.trans_le hx) (Icc 1 i) (fun j hj => (mem_Icc.mp hj).1)
  have u := mul_le_mul_of_nonneg_left t (factor_nn hx hb)
  rw [mul_sum] at u
  have h := (abs_sum_le_sum_abs (fun j : ℕ => diff a x b (fun v => k v j)) (Icc 1 i)).trans
    ((sum_le_sum fun j _ => diffKernel ha hx hb j).trans u)
  linarith only [h]
end RensLocation
