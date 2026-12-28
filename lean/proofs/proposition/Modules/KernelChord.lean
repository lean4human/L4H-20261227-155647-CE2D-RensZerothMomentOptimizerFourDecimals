import Grid
import Mathlib.Tactic.Positivity

namespace RensLocation

noncomputable def k (x n : ℝ) := x / (x^2+n^2)

lemma coeffBound {a x b : ℝ} (ha : 0 < a) (hx : a ≤ x) (hb : x ≤ b) (n : ℝ) :
    |n^2*(a+x+b) - a*x*b| * a^2 ≤ 3*x*((a^2+n^2)*(b^2+n^2)) := by
  have eq (t : ℝ) : |t| * a^2 = |t*a^2| := by rw [abs_mul,abs_of_nonneg (sq_nonneg a)]
  rw [eq, abs_le]
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le hx
  obtain ⟨v,hv,rfl⟩ := exists_nonneg_add_of_le hb
  constructor
  · rw [← sub_nonneg]
    ring_nf
    positivity
  · rw [← sub_nonneg]
    ring_nf
    positivity

lemma kernelChord {a x b : ℝ} (ha : 0 < a) (hx : a ≤ x) (hb : x ≤ b) (n : ℝ) :
    |(b-a)*k x n - ((b-x)*k a n + (x-a)*k b n)| ≤
      (b-a)*((x-a)*(b-x)) * (3/a^2*k x n) := by
  have xp := ha.trans_le hx
  have bp := xp.trans_le hb
  have w := mul_nonneg (sub_nonneg.mpr (hx.trans hb))
    (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hb))
  have identity : (b-a)*k x n - ((b-x)*k a n + (x-a)*k b n) =
      (b-a)*((x-a)*(b-x)) *
        ((n^2*(a+x+b)-a*x*b)/((a^2+n^2)*(b^2+n^2)*(x^2+n^2))) := by
    unfold k
    field_simp
    ring
  rw [identity,abs_mul,abs_of_nonneg w,abs_div,abs_of_pos (by positivity :
      0 < (a^2+n^2)*(b^2+n^2)*(x^2+n^2))]
  apply mul_le_mul_of_nonneg_left _ w
  unfold k
  field_simp
  linarith only [coeffBound ha hx hb n]
end RensLocation
