import FixedTest
import Target

namespace RensLocation
open Finset

lemma transfer_eq (v : ℝ) (i : ℕ) : rensTransfer v i = v*k v i := by
  unfold rensTransfer k
  rw [← mul_div_assoc, sq v]

lemma pairing_eq {N : ℕ} (v : ℝ) (i j : Fin N) :
    rensPairing v i j = v*entry v i.val j.val := by
  unfold rensPairing entry
  simp only [transfer_eq, mul_add, ← Fin.val_inj, mul_ite, mul_zero]

lemma bridge {N : ℕ} (v L : ℝ) (y : Fin N → ℝ) (x : ℕ → ℝ)
    (hx : ∀ i : Fin N, x i.val = y i) :
    rensRayleighForm v y - L*v*rensNormSquared y = v*form (range N) v L x := by
  have pen (i : Fin N) : 2 * (∑ j ∈ Icc 1 i.val, rensTransfer v j) =
      v * penalty v i.val := by
    unfold penalty
    simp_rw [transfer_eq]
    rw [← mul_sum]
    ring
  have row (i : Fin N) : (∑ j ∈ range N, entry v i.val j*x i.val*x j) =
      ∑ j : Fin N, entry v i.val j.val*y i*y j := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp_rw [hx]
  unfold form rensRayleighForm rensNormSquared
  rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range]
  simp_rw [row, hx, pairing_eq, pen]
  have regroup (a b c : ℝ) : a-b-c = a-(b+c) := by ring
  rw [mul_sub, mul_sum, mul_sum, mul_sum, regroup, ← sum_add_distrib]
  congr 1
  · refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by ring
  · exact sum_congr rfl fun i _ => by unfold w; ring

lemma upperAt {v L : ℝ} (hv : 0 < v)
    (h : ∀ N (x : ℕ → ℝ), form (range N) v L x ≤ 0) :
    rensEinsteinTop v / v ≤ L := by
  rw [div_le_iff₀ hv]
  apply csSup_le
  · refine ⟨_,1,(fun _ => 1),?_,rfl⟩
    simp [rensNormSquared]
  · rintro _ ⟨N,y,hy,rfl⟩
    let x := fun i => if hi : i < N then y ⟨i,hi⟩ else 0
    have e := bridge v L y x (fun i => by simp [x,i.isLt])
    rw [hy,mul_one] at e
    exact sub_nonpos.mp (e.le.trans (mul_nonpos_of_nonneg_of_nonpos hv.le (h N x)))
end RensLocation
