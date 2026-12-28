import ChordForm
namespace RensLocation
open Finset

lemma shiftForm (s : Finset ℕ) (v L : ℝ) (y : ℕ → ℝ) :
    form s v L y = form s v 0 y - L*(∑ i ∈ s, w i*(y i)^2) := by
  simp only [form,zero_mul,add_zero,add_mul,sum_add_distrib,mul_sum,mul_assoc]
  ring

def pointBound (v L : ℝ) : Prop := ∀ N (y : ℕ → ℝ), form (range N) v L y ≤ 0

theorem intervalTest {a b l r P : ℝ} (ha : 0 < a) (hab : a < b)
    (left : pointBound a l) (right : pointBound b r)
    (test : 5*(b-a)^2 < (P-max l r)*a^2) :
    ∀ x, a ≤ x → x ≤ b → pointBound x P := by
  intro x hx hb N y
  let m := ∑ i ∈ range N, w i*(y i)^2
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (by unfold w; positivity) (sq_nonneg _)
  have u := left N y
  have v := right N y
  rw [shiftForm,sub_nonpos] at u v
  have l' := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr hb)
  have r' := mul_le_mul_of_nonneg_left v (sub_nonneg.mpr hx)
  have err := formError ha hx hb (range N) y
  unfold diff at err
  let z := ((b-x)*l+(x-a)*r+(b-a)*(20/a^2)*((x-a)*(b-x)))/(b-a)
  have gap := sub_pos.mpr hab
  have h : (b-a)*z = (b-x)*l+(x-a)*r+(b-a)*(20/a^2)*((x-a)*(b-x)) :=
    mul_div_cancel₀ _ gap.ne'
  have t := chordBound ha hab hx hb h.le test
  rw [shiftForm,sub_nonpos]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t.le hm)
  apply le_of_mul_le_mul_left _ gap
  rw [← mul_assoc,h]
  linarith only [err,l',r']
end RensLocation
