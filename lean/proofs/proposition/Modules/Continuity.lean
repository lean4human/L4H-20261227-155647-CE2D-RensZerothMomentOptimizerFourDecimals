import LipForm
import Bridge
namespace RensLocation
open Finset

def scores (v : ℝ) : Set ℝ := {r | ∃ (N : ℕ) (y : Fin N → ℝ),
    rensNormSquared y = 1 ∧ rensRayleighForm v y = r}

lemma normRange {N : ℕ} {y : Fin N → ℝ} {z : ℕ → ℝ}
    (hz : ∀ i : Fin N, z i.val = y i) :
    (∑ i ∈ range N, w i*(z i)^2) = rensNormSquared y := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [hz]
  rfl

lemma formScore {N : ℕ} {y : Fin N → ℝ} {z : ℕ → ℝ}
    (hz : ∀ i : Fin N, z i.val = y i) {v : ℝ} (hv : 0 < v) :
    form (range N) v 0 z = rensRayleighForm v y / v := by
  have b := bridge v 0 y z hz
  simp only [zero_mul,sub_zero] at b
  rw [b,mul_div_cancel_left₀ _ hv.ne']

lemma scoresBound {v : ℝ} (hv : 0 < v) : BddAbove (scores v) := by
  refine ⟨v*(10/3),?_⟩
  rintro _ ⟨N,y,hy,rfl⟩
  let z := fun i => if hi : i < N then y ⟨i,hi⟩ else 0
  have hz (i : Fin N) : z i.val = y i := by simp [z,i.isLt]
  have schur := weightedSchur (range N) (entry v) (fun _ => 1) z (fun _ => 10/3)
    (entry_symm v) (entry_nonneg hv) (fun _ => zero_lt_one)
    (fun i _ => by simpa only [mul_one] using rowSumBound hv i (range N))
  change rensRayleighForm v y ≤ _
  rw [mul_comm,← div_le_iff₀ hv,← formScore hz hv]
  calc
    _ ≤ ∑ i ∈ range N, (10/3)*(z i)^2 := by
      refine (sub_le_self _ ?_).trans schur
      apply sum_nonneg
      intro i _
      simp only [zero_mul,add_zero]
      unfold penalty
      exact mul_nonneg (mul_nonneg (by norm_num)
        (sum_nonneg fun j _ => by unfold k; positivity)) (sq_nonneg _)
    _ ≤ (10/3)*(∑ i ∈ range N, w i*(z i)^2) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (by norm_num)
      exact le_mul_of_one_le_left (sq_nonneg _) (by unfold w; simp)
    _ = _ := by rw [normRange hz,hy,mul_one]

noncomputable def score (v : ℝ) := rensEinsteinTop v / v

lemma oneSide {x y : ℝ} (hx : 1/8 ≤ x) (hy : 1/8 ≤ y) :
    score x - score y ≤ 54*|x-y| := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  rw [sub_le_iff_le_add]
  unfold score
  rw [div_le_iff₀ xp]
  apply csSup_le
  · refine ⟨_,1,(fun _ => 1),?_,rfl⟩
    simp [rensNormSquared]
  · rintro _ ⟨N,u,hu,rfl⟩
    let z := fun i => if hi : i < N then u ⟨i,hi⟩ else 0
    have hz (i : Fin N) : z i.val = u i := by simp [z,i.isLt]
    have b := lipForm (by norm_num) hx hy (range N) z
    rw [normRange hz,hu,formScore hz xp,formScore hz yp] at b
    have a : rensRayleighForm y u ≤ rensEinsteinTop y :=
      le_csSup (scoresBound yp) ⟨N,u,hu,rfl⟩
    rw [← div_le_iff₀ xp]
    linarith only [b,div_le_div_of_nonneg_right a yp.le,abs_nonneg (x-y)]

theorem scoreContinuous : ContinuousOn score (Set.Icc (1/8) 16) := by
  have h : LipschitzOnWith 54 score (Set.Icc (1/8) 16) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    intro x hx y hy
    rw [Real.dist_eq,Real.dist_eq]
    norm_num
    have e := oneSide hy.1 hx.1
    rw [abs_sub_comm y x] at e
    exact abs_le.mpr ⟨by linarith only [e],oneSide hx.1 hy.1⟩
  exact h.continuousOn
end RensLocation
