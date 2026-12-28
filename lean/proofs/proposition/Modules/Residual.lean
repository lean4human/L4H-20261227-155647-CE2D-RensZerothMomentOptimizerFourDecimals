import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace RensLocation

lemma completeSquare (u z r d : ℝ) (hd : 0 < d) :
    2*u*r*z - d*z^2 ≤ u^2 * (r^2/d) := by
  rw [← mul_div_assoc, le_div_iff₀ hd]
  nlinarith only [sq_nonneg (d*z-u*r)]

theorem residualTest {ι : Type*} (s : Finset ι) (u q a : ℝ)
    (r d z : ι → ℝ) (hd : ∀ i ∈ s, 0 < d i)
    (expansion : q ≤ u^2*a + ∑ i ∈ s, (2*u*r i*z i - d i*(z i)^2))
    (certificate : a + ∑ i ∈ s, (r i)^2 / d i ≤ 0) : q ≤ 0 := by
  calc
    q ≤ _ := expansion
    _ ≤ u^2*a + ∑ i ∈ s, u^2*((r i)^2/d i) :=
      add_le_add_right (Finset.sum_le_sum fun i hi =>
        completeSquare u (z i) (r i) (d i) (hd i hi)) _
    _ = u^2*(a + ∑ i ∈ s, (r i)^2/d i) := by rw [mul_add, Finset.mul_sum]
    _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg u) certificate
end RensLocation
