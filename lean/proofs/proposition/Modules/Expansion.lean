import TailForm
import Residual
namespace RensLocation
open Finset

noncomputable def form (s : Finset ℕ) (v L : ℝ) (x : ℕ → ℝ) :=
  (∑ i ∈ s, ∑ j ∈ s, entry v i j*x i*x j) -
    (∑ i ∈ s, (penalty v i + L*w i)*(x i)^2)

noncomputable def residue (s : Finset ℕ) (v L : ℝ) (y : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ s, entry v i j*y j) - (penalty v i + L*w i)*y i

lemma expandForm (s : Finset ℕ) (v L u : ℝ) (y t : ℕ → ℝ) :
    form s v L (fun i => u*y i + t i) =
      u^2 * form s v L y + form s v L t +
        ∑ i ∈ s, 2*u*residue s v L y i*t i := by
  let C := fun i j => u*entry v i j*y j*t i
  have rev : (∑ i ∈ s, ∑ j ∈ s, C j i) = ∑ i ∈ s, ∑ j ∈ s, C i j := sum_comm
  have pair (i j : ℕ) :
      entry v i j * (u*y i+t i) * (u*y j+t j) =
      u^2*(entry v i j*y i*y j) + entry v i j*t i*t j + C i j + C j i := by
    unfold C
    rw [entry_symm v j i]
    ring
  have sq (i : ℕ) : (penalty v i + L*w i)*(u*y i+t i)^2 =
      u^2*((penalty v i + L*w i)*(y i)^2) + (penalty v i + L*w i)*(t i)^2 +
      2*u*((penalty v i + L*w i)*y i)*t i := by ring
  have mix (i : ℕ) : 2*u*residue s v L y i*t i =
      2*(∑ j ∈ s, C i j) - 2*u*((penalty v i + L*w i)*y i)*t i := by
    unfold residue C
    rw [mul_sub,sub_mul,mul_sum,sum_mul,mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => by ring
  unfold form
  simp only [pair, sq, mix, sum_add_distrib, sum_sub_distrib, ← mul_sum, rev]
  ring

lemma omitZero (s : Finset ℕ) (f : ℕ → ℝ) (h : f 0 = 0) :
    (∑ i ∈ s.erase 0, f i) = ∑ i ∈ s, f i := by
  by_cases hs : 0 ∈ s
  · simpa only [h, add_zero] using sum_erase_add s f hs
  · rw [erase_eq_of_notMem hs]

lemma eraseZero (s : Finset ℕ) (v L : ℝ) (t : ℕ → ℝ) (ht : t 0 = 0) :
    form s v L t = form (s.erase 0) v L t := by
  unfold form
  have inner (i : ℕ) :
      (∑ j ∈ s.erase 0, entry v i j*t i*t j) = ∑ j ∈ s, entry v i j*t i*t j :=
    omitZero s (fun j => entry v i j*t i*t j) (by simp [ht])
  simp only [inner]
  rw [omitZero s (fun i => ∑ j ∈ s, entry v i j*t i*t j) (by simp [ht]),
    omitZero s (fun i => (penalty v i + L*w i)*(t i)^2) (by simp [ht])]

theorem upperTest (s : Finset ℕ) {v L : ℝ} (hv : 0 < v) (hL : 2/3 < L)
    (y : ℕ → ℝ) (hy : y 0 = 1)
    (cert : form s v L y + ∑ i ∈ s.erase 0,
      (residue s v L y i)^2 / ((L-2/3)*w i) ≤ 0) (x : ℕ → ℝ) :
    form s v L x ≤ 0 := by
  let t := fun i => x i - x 0*y i
  have ht : t 0 = 0 := by simp [t,hy]
  have e := expandForm s v L (x 0) y t
  rw [show (fun i => x 0*y i + t i) = x from funext fun i => by unfold t; ring,
      eraseZero s v L t ht,
      ← omitZero s (fun i => 2*x 0*residue s v L y i*t i) (by simp [ht])] at e
  refine residualTest (s.erase 0) (x 0) _ _ (residue s v L y)
    (fun i => (L-2/3)*w i) t (fun i _ => mul_pos (sub_pos.mpr hL)
      (by unfold w; positivity)) ?_ cert
  have bound := tailForm hv (s.erase 0)
    (fun i hi => Nat.pos_of_ne_zero (mem_erase.mp hi).1) t L
  rw [e, sum_sub_distrib]
  simp only [neg_mul, sum_neg_distrib] at bound
  unfold form
  linarith only [bound]
end RensLocation
