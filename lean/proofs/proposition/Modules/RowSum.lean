import KernelChord
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue

namespace RensLocation
open Real Finset

lemma stepBound {v : ℝ} (hv : 0 < v) (j : ℕ) :
    k v (j+1) ≤ arctan (((j : ℝ)+1)/v) - arctan (j/v) := by
  have h : (j : ℝ)/v < (j+1)/v := (div_lt_div_iff_of_pos_right hv).mpr (by linarith)
  obtain ⟨c,hc,e⟩ := exists_hasDerivAt_eq_slope arctan (fun t => 1/(1+t^2))
    h continuous_arctan.continuousOn (fun t _ => hasDerivAt_arctan t)
  have hc0 : 0 ≤ c := le_trans (by positivity) hc.1.le
  have hs := pow_le_pow_left₀ hc0 hc.2.le 2
  have he := (eq_div_iff (sub_pos.mpr h).ne').mp e
  rw [← he]
  calc
    _ = 1/(1+(((j : ℝ)+1)/v)^2) * (((j : ℝ)+1)/v - j/v) := by
      unfold k
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by positivity) (by linarith)) (sub_nonneg.mpr h.le)

lemma finiteSum {v : ℝ} (hv : 0 < v) (n : ℕ) :
    (∑ j ∈ range n, k v (j+1)) ≤ arctan (n/v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.cast_succ]
    linarith only [ih, stepBound hv n]

lemma partialSum {v : ℝ} (hv : 0 < v) (s : Finset ℕ) (h : ∀ j ∈ s, 0 < j) :
    (∑ j ∈ s, k v j) ≤ 5/3 := by
  let t := s.image (fun j => j-1)
  have he : (∑ j ∈ t, k v (j+1)) = ∑ j ∈ s, k v j := by
    unfold t
    rw [sum_image (by
      intro x hx y hy e
      have a := h x hx
      have b := h y hy
      dsimp at e
      omega)]
    refine sum_congr rfl fun j hj => ?_
    rw [← Nat.cast_succ, show (j-1).succ = j by have := h j hj; omega]
  rw [← he]
  have ht : t ⊆ range (t.sup id + 1) := by
    intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hi))
  refine (sum_le_sum_of_subset_of_nonneg ht (fun i _ _ => by unfold k; positivity)).trans ?_
  refine (finiteSum hv _).trans ?_
  exact (arctan_lt_pi_div_two _).le.trans (by linarith [Real.pi_lt_d2])
end RensLocation
