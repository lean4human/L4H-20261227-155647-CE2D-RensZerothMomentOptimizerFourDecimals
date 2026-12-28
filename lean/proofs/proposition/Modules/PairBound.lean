import RowSum

namespace RensLocation
open Finset

noncomputable def entry (v : ℝ) (i j : ℕ) :=
  (if i = j then 0 else k v (max i j - min i j : ℕ)) + k v (i+j+1 : ℕ)

lemma entry_nonneg {v : ℝ} (hv : 0 < v) (i j : ℕ) : 0 ≤ entry v i j := by
  unfold entry k
  split <;> positivity

lemma entry_symm (v : ℝ) (i j : ℕ) : entry v i j = entry v j i := by
  by_cases h : i = j
  · subst j
    rfl
  · unfold entry
    rw [ite_eq_right h,ite_eq_right (Ne.symm h),max_comm,min_comm,Nat.add_comm i j]

lemma rowSumBound {v : ℝ} (hv : 0 < v) (i : ℕ) (s : Finset ℕ) :
    (∑ j ∈ s, entry v i j) ≤ 10/3 := by
  let L := s.filter fun j => j < i
  let R := s.filter fun j => i < j
  let A := L.image fun j => i-j
  let B := R.image fun j => j-i
  let C := s.image fun j => i+j+1
  have d : Disjoint A C := by
    rw [disjoint_left]
    intro j hj h
    obtain ⟨x,_,rfl⟩ := mem_image.mp hj
    obtain ⟨y,_,e⟩ := mem_image.mp h
    omega
  have left := partialSum hv (A ∪ C) (by
    intro j hj
    rcases mem_union.mp hj with u|u
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp u
      exact Nat.sub_pos_of_lt (mem_filter.mp hx).2
    · obtain ⟨x,_,rfl⟩ := mem_image.mp u
      exact Nat.succ_pos _)
  have right := partialSum hv B (by
    intro j hj
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hj
    exact Nat.sub_pos_of_lt (mem_filter.mp hx).2)
  rw [sum_union d] at left
  unfold A C at left
  unfold B at right
  rw [sum_image (by
    intro x hx y hy e
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    dsimp at e
    omega), sum_image (by intro x _ y _ e; dsimp at e; omega)] at left
  rw [sum_image (by
    intro x hx y hy e
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    dsimp at e
    omega)] at right
  unfold L at left
  unfold R at right
  rw [sum_filter] at left right
  have splitEntry (j : ℕ) : entry v i j =
      ((if j < i then k v (i-j : ℕ) else 0) + k v (i+j+1 : ℕ)) +
      (if i < j then k v (j-i : ℕ) else 0) := by
    rcases lt_trichotomy j i with h|h|h
    · simp [entry,h,ne_of_gt h,not_lt.mpr h.le,max_eq_left h.le,min_eq_right h.le]
    · subst j
      simp [entry]
    · simp [entry,h,ne_of_lt h,not_lt.mpr h.le,max_eq_right h.le,min_eq_left h.le,add_comm]
  simp only [splitEntry, sum_add_distrib]
  linarith only [left,right]
end RensLocation
