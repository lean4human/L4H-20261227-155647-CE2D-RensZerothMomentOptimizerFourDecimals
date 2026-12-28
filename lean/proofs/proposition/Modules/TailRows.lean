import PairBound

namespace RensLocation
open Finset

noncomputable def z (i : ℕ) : ℝ := if i = 1 then 2 else 1
noncomputable def penalty (v : ℝ) (i : ℕ) := 2 * ∑ j ∈ Icc 1 i, k v j

lemma bonus {v : ℝ} (hv : 0 < v) (i : ℕ) (s : Finset ℕ) :
    (∑ j ∈ s, entry v i j * z j) ≤ 10/3 + entry v i 1 := by
  have eq (j : ℕ) : entry v i j * z j =
      entry v i j + (if j = 1 then entry v i 1 else 0) := by
    by_cases h : j = 1
    · subst j
      simp [z,mul_two]
    · simp [z,h]
  simp only [eq, sum_add_distrib, sum_ite_eq']
  apply add_le_add (rowSumBound hv i s)
  split
  · exact le_rfl
  · exact entry_nonneg hv _ _

lemma weightedRow {v : ℝ} (hv : 0 < v) (i : ℕ) (hi : 0 < i) (s : Finset ℕ) :
    (∑ j ∈ s, entry v i j * z j) ≤
      ((2/3)*(2*(i:ℝ)+1) + penalty v i) * z i := by
  refine (bonus hv i s).trans ?_
  have h1 : k v 1 ≤ ∑ j ∈ Icc 1 i, k v j := by
    have aux := single_le_sum (f := fun j : ℕ => k v j)
      (s := Icc 1 i) (fun j _ => by unfold k; positivity)
      (show 1 ∈ Icc 1 i from mem_Icc.mpr ⟨le_rfl,hi⟩)
    simpa using aux
  unfold penalty
  by_cases he : i = 1
  · subst i
    have h3 : k v 3 ≤ 1/6 := by
      unfold k
      field_simp
      nlinarith only [sq_nonneg (v-3)]
    have h0 : 0 ≤ k v 1 := by unfold k; positivity
    norm_num [entry,z] at *
    linarith
  · have e : entry v i 1 ≤ k v 1 + k v 1 := by
      have mono (n : ℕ) (hn : 1 ≤ n) : k v n ≤ k v 1 := by
        have h : (1:ℝ) ≤ n := by exact_mod_cast hn
        unfold k
        exact div_le_div_of_nonneg_left hv.le (by positivity)
          (by nlinarith)
      unfold entry
      rw [ite_eq_right he]
      exact add_le_add (mono _ (by omega)) (mono _ (by omega))
    have h : (2 : ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    rw [z,ite_eq_right he,mul_one]
    linarith only [e,h1,h]
end RensLocation
