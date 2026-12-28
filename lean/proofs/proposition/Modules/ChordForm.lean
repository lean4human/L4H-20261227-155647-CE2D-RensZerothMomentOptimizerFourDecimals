import ChordEntries
namespace RensLocation
open Finset

lemma pairError {a x b : ℝ} (ha : 0 < a) (hx : a ≤ x) (hb : x ≤ b)
    (s : Finset ℕ) (y : ℕ → ℝ) :
    diff a x b (fun v => ∑ i ∈ s, ∑ j ∈ s, entry v i j * y i * y j) ≤
      ∑ i ∈ s, factor a x b * (10/3) * (y i)^2 := by
  let K := fun i j => factor a x b * entry x i j
  have nn := factor_nn hx hb
  have xp := ha.trans_le hx
  have rows (i : ℕ) (_ : i ∈ s) : (∑ j ∈ s, K i j * 1) ≤ factor a x b * (10/3) * 1 := by
    simp only [K,mul_one,← mul_sum]
    exact mul_le_mul_of_nonneg_left (rowSumBound xp i s) nn
  have schur := weightedSchur s K (fun _ => 1) (fun i => |y i|)
    (fun _ => factor a x b * (10/3)) (by intro i j; unfold K; rw [entry_symm x i j])
    (fun i j => mul_nonneg nn (entry_nonneg xp i j)) (fun _ => zero_lt_one) rows
  simp only [sq_abs] at schur
  refine le_trans ?_ schur
  rw [diffSum a x b s (fun i v => ∑ j ∈ s, entry v i j*y i*y j)]
  refine sum_le_sum fun i _ => ?_
  rw [diffSum a x b s (fun j v => entry v i j*y i*y j)]
  refine sum_le_sum fun j _ => ?_
  rw [show diff a x b (fun v => entry v i j*y i*y j) =
    diff a x b (fun v => entry v i j)*y i*y j by unfold diff; ring]
  refine (le_abs_self _).trans ?_
  rw [abs_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (diffEntry ha hx hb i j) (abs_nonneg _)) (abs_nonneg _)

lemma formError {a x b : ℝ} (ha : 0 < a) (hx : a ≤ x) (hb : x ≤ b)
    (s : Finset ℕ) (y : ℕ → ℝ) :
    diff a x b (fun v => form s v 0 y) ≤
      (b-a)*(20/a^2)*((x-a)*(b-x)) * (∑ i ∈ s, w i*(y i)^2) := by
  have e (f g : ℝ → ℝ) : diff a x b (fun v => f v - g v) =
      diff a x b f - diff a x b g := by unfold diff; ring
  simp only [form,zero_mul,add_zero]
  rw [e (fun v => ∑ i ∈ s, ∑ j ∈ s, entry v i j*y i*y j)
    (fun v => ∑ i ∈ s, penalty v i*(y i)^2)]
  refine le_trans (sub_le_sub (pairError ha hx hb s y) le_rfl) ?_
  rw [diffSum a x b s (fun i v => penalty v i*(y i)^2),← sum_sub_distrib,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [show diff a x b (fun v => penalty v i*(y i)^2) =
      diff a x b (fun v => penalty v i)*(y i)^2 by unfold diff; ring]
  have l := (abs_le.mp (diffPenalty ha hx hb i)).1
  have t : 1 ≤ w i := by unfold w; simp
  have h := mul_le_mul_of_nonneg_left t (factor_nn hx hb)
  have p := mul_le_mul_of_nonneg_right l (sq_nonneg (y i))
  have q := mul_le_mul_of_nonneg_right h (sq_nonneg (y i))
  rw [show (b-a)*(20/a^2)*((x-a)*(b-x)) = factor a x b * (20/3) by unfold factor; ring]
  linarith only [p,q]
end RensLocation
