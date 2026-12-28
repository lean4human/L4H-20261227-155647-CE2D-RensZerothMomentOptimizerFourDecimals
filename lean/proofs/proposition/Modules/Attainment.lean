import Continuity
import OuterRows
namespace RensLocation

theorem locate {c P : ℝ} (hc : c ∈ Set.Icc (1/8:ℝ) 16) (hP : 72/100 ≤ P)
    (low : P < score c)
    (left : ∀ v ∈ Set.Icc (1/8:ℝ) (120555/100000), score v ≤ P)
    (right : ∀ v ∈ Set.Icc (120565/100000:ℝ) 16, score v ≤ P) :
    (∃ v : ℝ, 0 < v ∧ (120555 : ℝ) / 100000 ≤ v ∧ v < 120565 / 100000 ∧
    ∀ u : ℝ, 0 < u → rensEinsteinTop u / u ≤ rensEinsteinTop v / v) := by
  obtain ⟨v,hv,best⟩ := isCompact_Icc.exists_isMaxOn ⟨c,hc⟩ scoreContinuous
  have high := low.trans_le (best hc)
  have lo : (120555:ℝ)/100000 ≤ v := by
    by_contra! h
    exact high.not_ge (left v ⟨hv.1,h.le⟩)
  have hi : v < (120565:ℝ)/100000 := by
    by_contra! h
    exact high.not_ge (right v ⟨h,hv.2⟩)
  refine ⟨v,by linarith,lo,hi,?_⟩
  intro u hu
  by_cases inside : u ∈ Set.Icc (1/8:ℝ) 16
  · exact best inside
  have out : u ≤ 1/8 ∨ 16 ≤ u := by
    simp only [Set.mem_Icc] at inside
    by_cases a : u ≤ 1/8
    · exact Or.inl a
    exact Or.inr (le_of_not_ge fun b => inside ⟨le_of_not_ge a,b⟩)
  exact (upperAt hu (fun N y => outsideForm hu out hP (Finset.range N) y)).trans high.le
end RensLocation
