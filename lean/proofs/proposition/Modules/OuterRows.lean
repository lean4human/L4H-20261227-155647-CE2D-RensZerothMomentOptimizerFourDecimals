import Expansion
namespace RensLocation
open Finset

lemma outsideKernel {v : ℝ} (hv : 0 < v) (outer : v ≤ 1/8 ∨ 16 ≤ v)
    (j : ℕ) (hj : 0 < j) : k v j ≤ 1/8 := by
  have t : (1:ℝ) ≤ j := by exact_mod_cast hj
  unfold k
  rw [div_le_iff₀ (by positivity)]
  rcases outer with h|h
  · nlinarith only [h, sq_nonneg v, t, sq_nonneg ((j:ℝ)-1)]
  · nlinarith only [h, sq_nonneg (v-16),sq_nonneg (j:ℝ)]

lemma outsideEntry {v : ℝ} (hv : 0 < v) (outer : v ≤ 1/8 ∨ 16 ≤ v)
    (i j : ℕ) : entry v i j ≤ 1/4 := by
  have a := outsideKernel hv outer (i+j+1) (by omega)
  unfold entry
  split
  · linarith only [a]
  · linarith only [a, outsideKernel hv outer (max i j-min i j) (by omega)]

lemma outsideRows {v : ℝ} (hv : 0 < v) (outer : v ≤ 1/8 ∨ 16 ≤ v)
    (i : ℕ) (s : Finset ℕ) : (∑ j ∈ s, entry v i j * (1/w j)) ≤ 72/100 := by
  let g (j : ℕ) := if j < 8 then (1:ℝ)/4 * (1/w j) else 0
  have small : (∑ j ∈ s, g j) ≤ 51/100 := by
    have e : (∑ j ∈ s, g j) = ∑ j ∈ s.filter (fun j => j < 8), (1:ℝ)/4 * (1/w j) := by
      rw [sum_filter]
    rw [e]
    have sub : s.filter (fun j => j < 8) ⊆ range 8 :=
      fun _ h => mem_range.mpr (mem_filter.mp h).2
    refine (sum_le_sum_of_subset_of_nonneg sub (fun j _ _ => by unfold w; positivity)).trans ?_
    norm_num [sum_range_succ,w]
  have each (j : ℕ) : entry v i j * (1/w j) ≤ g j + entry v i j * (1/17) := by
    have nn := entry_nonneg hv i j
    unfold g
    split
    · exact le_add_of_le_of_nonneg
        (mul_le_mul_of_nonneg_right (outsideEntry hv outer i j) (by unfold w; positivity))
        (by positivity)
    · rename_i hj
      have t : (8:ℝ) ≤ j := by exact_mod_cast (not_lt.mp hj)
      rw [zero_add]
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num)
        (by unfold w; linarith only [t])) nn
  refine (sum_le_sum fun j _ => each j).trans ?_
  rw [sum_add_distrib,← sum_mul]
  linarith only [small,rowSumBound hv i s]

theorem outsideForm {v L : ℝ} (hv : 0 < v) (outer : v ≤ 1/8 ∨ 16 ≤ v)
    (hL : 72/100 ≤ L) (s : Finset ℕ) (y : ℕ → ℝ) : form s v L y ≤ 0 := by
  unfold form
  rw [sub_nonpos]
  refine weightedSchur s (entry v) (fun i => 1/w i) y (fun i => penalty v i + L*w i)
    (entry_symm v) (entry_nonneg hv) (fun i => by unfold w; positivity) ?_
  intro i _
  have hw : 0 < w i := by unfold w; positivity
  have np : 0 ≤ penalty v i := by
    unfold penalty
    exact mul_nonneg (by norm_num) (sum_nonneg fun j _ => by unfold k; positivity)
  refine (outsideRows hv outer i s).trans (hL.trans ?_)
  rw [← div_eq_mul_one_div, le_div_iff₀ hw]
  exact le_add_of_nonneg_left np
end RensLocation
