import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace RensLocation

lemma chordBound {a b x h l r P : ℝ} (ha : 0 < a) (hab : a < b)
    (hx : a ≤ x) (hy : x ≤ b)
    (chord : (b-a)*h ≤ (b-x)*l + (x-a)*r +
        (b-a)*(20/a^2)*((x-a)*(b-x)))
    (test : 5*(b-a)^2 < (P-max l r)*a^2) : h < P := by
  have gap : 0 < b-a := sub_pos.mpr hab
  have err : 20/a^2*((x-a)*(b-x)) < P-max l r := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (sq_pos_of_pos ha)]
    nlinarith only [test, sq_nonneg (a+b-2*x)]
  have el := mul_le_mul_of_nonneg_left (le_max_left l r) (sub_nonneg.mpr hy)
  have er := mul_le_mul_of_nonneg_left (le_max_right l r) (sub_nonneg.mpr hx)
  apply lt_of_mul_lt_mul_left _ gap.le
  linarith only [chord,el,er,mul_lt_mul_of_pos_left err gap]

lemma chordFromConvex {a b x M : ℝ} {f : ℝ → ℝ}
    (conv : (b-a)*(f x + M*x^2) ≤
      (b-x)*(f a + M*a^2) + (x-a)*(f b + M*b^2)) :
    (b-a)*f x ≤ (b-x)*f a + (x-a)*f b + (b-a)*M*((x-a)*(b-x)) := by
  linarith only [conv]

end RensLocation
